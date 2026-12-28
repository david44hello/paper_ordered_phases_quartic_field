-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeEnergy
public import Ordered.Proofs.LongitudeModes

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Deterministic covariance and image-variance estimates suffice

Here `δ = 2⁻ⁿ` for cutoff `16^n`. The weighted sum of squares below
uses a covariance tail of order `δ²` in L² and uniformly bounded L² and
L⁶ norms. Each estimate is for a single row and the common normalized
spacetime measure. No dimension factor enters the bound.
-/

open MeasureTheory

namespace GaussianSites

def rowCost (δ x y : ℝ) :=
  ((x-y) / δ)^2 + δ^2 * (1 + x^2 + y^2 + x^6 + y^6)

private theorem weighted_young {δ : ℝ} (hd : 0 < δ) (x y : ℝ) :
    2 * |x| * |y| ≤ (x / δ) ^ 2 + δ ^ 2 * y ^ 2 := by
  have h := sq_nonneg (|x| / δ - δ * |y|)
  rw [sub_sq, div_pow, sq_abs, mul_pow, sq_abs] at h
  field_simp at h ⊢
  linarith

private theorem contraction_cost {δ : ℝ} (hd : 0 < δ) (j : Bool) (x y : ℝ) :
    |contraction j x - contraction j y| ≤ 48 * rowCost δ x y := by
  apply (contraction_bound j x y).trans
  unfold rowCost
  cases j
  · simp only [degree, Bool.false_eq_true, ↓reduceIte, pow_one]
    linarith [weighted_young hd (x-y) x, weighted_young hd (x-y) y,
      show 0 ≤ δ^2 * x^2 by positivity, show 0 ≤ δ^2 * y^2 by positivity,
      show 0 ≤ δ^2 * x^6 by positivity, show 0 ≤ δ^2 * y^6 by positivity, sq_nonneg δ]
  · simp only [degree, ↓reduceIte]
    have hx := weighted_young hd (x-y) (x^3)
    have hy := weighted_young hd (x-y) (y^3)
    rw [abs_pow] at hx hy
    linarith [show 0 ≤ δ^2 * x^2 by positivity, show 0 ≤ δ^2 * y^2 by positivity,
      show 0 ≤ δ^2 * x^6 by positivity, show 0 ≤ δ^2 * y^6 by positivity, sq_nonneg δ]

variable {T : Type} [MeasurableSpace T] {X : Interaction} (F G : GaussianSites T X)
  {δ B : ℝ}

def loss (t s : T) := F.mixed F F.selfCov t s + G.mixed G G.selfCov t s -
  F.mixed G G.selfCov t s - G.mixed F G.selfCov t s

/-- Coefficients after changing to periodic Wick ordering. -/
structure ImageBounds (δ B : ℝ) : Prop where
  same : F.L = G.L
  leading : ∀ t, |F.L t| ≤ B
  quad : ∀ t, |F.correction t| ≤ B
  quad_diff : ∀ t, |F.correction t - G.correction t| ≤ B * δ
  zero_diff : ∀ t, |F.offset t - G.offset t| ≤ B * δ

private theorem loss_formula (hs : F.L = G.L) (t s : T) :
    F.loss G t s =
      F.L t * F.L s * (contraction true (F.selfCov t s) - contraction true (G.selfCov t s)) +
      F.correction t * F.correction s *
        (contraction false (F.selfCov t s) - contraction false (G.selfCov t s)) +
      (F.correction t - G.correction t) * (F.correction s - G.correction s) *
        (2 * (G.selfCov t s)^2) +
      (F.offset t - G.offset t) * (F.offset s - G.offset s) := by
  simp only [loss, mixed, hs, contraction, Bool.false_eq_true, ↓reduceIte]
  ring

private theorem abs_prod {a b A : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A) : |a*b| ≤ A^2 := by
  rw [abs_mul, sq]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem loss_bound (hd : 0 < δ) (h : F.ImageBounds G δ B) (t s : T) :
    |F.loss G t s| ≤ 100 * B^2 * rowCost δ (F.selfCov t s) (G.selfCov t s) := by
  rw [loss_formula F G h.same]
  have h₁ := abs_prod (h.leading t) (h.leading s)
  have h₂ := abs_prod (h.quad t) (h.quad s)
  have h₃ := abs_prod (h.quad_diff t) (h.quad_diff s)
  have h₄ := abs_prod (h.zero_diff t) (h.zero_diff s)
  let x := F.selfCov t s
  let y := G.selfCov t s
  refine (abs_add_le _ _).trans (le_trans
    (b := B^2 * (48 * rowCost δ x y) + B^2 * (48 * rowCost δ x y) +
      (B * δ)^2 * (2 * y^2) + (B * δ)^2) (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) h₄) ?_)
  · rw [abs_mul]
    exact mul_le_mul h₁ (contraction_cost hd true x y) (abs_nonneg _) (sq_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul h₂ (contraction_cost hd false x y) (abs_nonneg _) (sq_nonneg _)
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (G.selfCov t s)^2)]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  · change B^2 * (48 * rowCost δ x y) + B^2 * (48 * rowCost δ x y) +
      (B * δ)^2 * (2 * y^2) + (B * δ)^2 ≤ 100 * B^2 * rowCost δ x y
    have ht : δ^2 * (1 + y^2) ≤ rowCost δ x y := by
      unfold rowCost
      linarith [sq_nonneg ((x-y)/δ), show 0 ≤ δ^2 * x^2 by positivity,
        show 0 ≤ δ^2 * x^6 by positivity, show 0 ≤ δ^2 * y^6 by positivity]
    linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg B),
      show 0 ≤ B^2 * δ^2 by positivity, show 0 ≤ B^2 * δ^2 * y^2 by positivity]

theorem difference_product (h : F.Coupled G G.selfCov) (t s : T) :
    Mean X.μ (fun z => (F.density z t - G.density z t) * (F.density z s - G.density z s))
      (F.loss G t s) := by
  have h' : G.Coupled F G.selfCov := by
    intro u v
    rw [show G.selfCov u v = G.selfCov v u by unfold selfCov; rw [add_comm]]
    exact (h v u).symm
  exact ((((F.density_product F (C := F.selfCov) F.pair t s).add
    (G.density_product G (C := G.selfCov) G.pair t s)).sub (F.density_product G h t s)).sub
    (G.density_product F h' t s)).congr (fun _ => by ring) rfl

variable (ν : Measure T) [IsProbabilityMeasure ν]

private theorem density_integrable {A : ℝ} (hf : F.dataBound A) :
    ∀ᵐ z ∂X.μ, Integrable (F.density z) ν := by
  obtain ⟨_,h⟩ := uniform_second (T := T) A
  let P := F.process (h F hf)
  have hi := P.joint ν
  exact hi.prod_right_ae

theorem gap_eq_loss {A D : ℝ} (hf : F.dataBound A) (hg : G.dataBound D)
    (h : F.Coupled G G.selfCov) :
    F.gap G ν = ∫ t, ∫ s, F.loss G t s ∂ν ∂ν := by
  obtain ⟨C,hC⟩ := uniform_second (T := T) A
  obtain ⟨E,hE⟩ := uniform_second (T := T) D
  have hs (t : T) : Mean X.μ (fun z => (F.density z t - G.density z t)^2) (F.loss G t t) :=
    (F.difference_product G h t t).congr (fun z => (sq _).symm) rfl
  let P : Average.Process T X (2*C + 2*E) := {
    f := fun z t => F.density z t - G.density z t
    meas := F.site_meas.sub G.site_meas
    sq_int := fun t => (hs t).integrable
    sq_bound := fun t => by
      have h₁ := (F.process (hC F hf)).sq_int t
      have h₂ := (G.process (hE G hg)).sq_int t
      have ha := (F.process (hC F hf)).sq_bound t
      have hb := (G.process (hE G hg)).sq_bound t
      refine (integral_mono (hs t).integrable
        ((h₁.const_mul (2:ℝ)).add (h₂.const_mul (2:ℝ))) ?_).trans ?_
      · intro z
        change (F.density z t - G.density z t)^2 ≤ 2 * (F.density z t)^2 + 2 * (G.density z t)^2
        linarith [sq_nonneg (F.density z t + G.density z t)]
      · rw [integral_add' (h₁.const_mul _) (h₂.const_mul _), integral_const_mul, integral_const_mul]
        linarith }
  have he := P.avg_product ν P (F.difference_product G h)
  rw [← (F.action_gap G ν h hf hg).value, ← he.value]
  refine integral_congr_ae ?_
  filter_upwards [F.density_integrable ν hf, G.density_integrable ν hg] with z h₁ h₂
  have hp : P.avg ν z = F.action ν z - G.action ν z := integral_sub h₁ h₂
  rw [hp, sq_abs, sq]

/-- Standard estimates on covariance rows bundled into a single
nonnegative integral. For `δ = 2⁻ⁿ` this requires a squared L² tail
of order `δ⁴`, and bounded second and sixth powers of both kernels. -/
structure Rows (δ M : ℝ) : Prop where
  integrable : ∀ t, Integrable (fun s => rowCost δ (F.selfCov t s) (G.selfCov t s)) ν
  estimate : ∀ t, (∫ s, rowCost δ (F.selfCov t s) (G.selfCov t s) ∂ν) ≤ M * δ ^ 2

theorem gap_bound {A D M : ℝ} (hf : F.dataBound A) (hg : G.dataBound D)
    (h : F.Coupled G G.selfCov) (hd : 0 < δ) (hb : F.ImageBounds G δ B)
    (hr : F.Rows G ν δ M) : F.gap G ν ≤ 100 * B^2 * M * δ^2 := by
  rw [gap_eq_loss F G ν hf hg h]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  have ht (t : T) : ‖∫ s, F.loss G t s ∂ν‖ ≤ 100 * B^2 * M * δ^2 := by
    refine (norm_integral_le_of_norm_le ((hr.integrable t).const_mul (100 * B^2))
      (Eventually.of_forall fun s => F.loss_bound G hd hb t s)).trans ?_
    rw [integral_const_mul, mul_assoc _ M]
    exact mul_le_mul_of_nonneg_left (hr.estimate t) (by positivity)
  simpa using! norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall ht)

/-- Supply the row condition directly with the L² and L⁶ estimates
for the two covariances and the squared L² estimate for their difference. -/
theorem Rows.of_L2_L6 {H : ℝ} (hd : 0 < δ)
    (hx : ∀ t, Integrable (fun s => (F.selfCov t s)^2) ν ∧
      Integrable (fun s => (F.selfCov t s)^6) ν ∧
      (∫ s, (F.selfCov t s)^2 + (F.selfCov t s)^6 ∂ν) ≤ H)
    (hy : ∀ t, Integrable (fun s => (G.selfCov t s)^2) ν ∧
      Integrable (fun s => (G.selfCov t s)^6) ν ∧
      (∫ s, (G.selfCov t s)^2 + (G.selfCov t s)^6 ∂ν) ≤ H)
    (ht : ∀ t, Integrable (fun s => (F.selfCov t s - G.selfCov t s)^2) ν ∧
      (∫ s, (F.selfCov t s - G.selfCov t s)^2 ∂ν) ≤ H * δ^4) :
    F.Rows G ν δ (1 + 3*H) := by
  have he (t s : T) : rowCost δ (F.selfCov t s) (G.selfCov t s) =
      (F.selfCov t s - G.selfCov t s)^2 / δ^2 +
      δ^2 * (1 + ((F.selfCov t s)^2 + (F.selfCov t s)^6) +
        ((G.selfCov t s)^2 + (G.selfCov t s)^6)) := by
    unfold rowCost
    rw [div_pow]
    ring
  have hi (t : T) : Integrable (fun s => (F.selfCov t s)^2 + (F.selfCov t s)^6) ν :=
    (hx t).1.add (hx t).2.1
  have hj (t : T) : Integrable (fun s => (G.selfCov t s)^2 + (G.selfCov t s)^6) ν :=
    (hy t).1.add (hy t).2.1
  have hk (t : T) : Integrable (fun s => 1 + ((F.selfCov t s)^2 + (F.selfCov t s)^6)) ν :=
    (integrable_const _).add (hi t)
  have hl (t : T) : Integrable (fun s => 1 + ((F.selfCov t s)^2 + (F.selfCov t s)^6) +
      ((G.selfCov t s)^2 + (G.selfCov t s)^6)) ν := (hk t).add (hj t)
  constructor
  · intro t
    simp_rw [he]
    exact ((ht t).1.div_const _).add ((hl t).const_mul _)
  · intro t
    simp_rw [he]
    rw [integral_add ((ht t).1.div_const _) ((hl t).const_mul _), integral_div,
      integral_const_mul, integral_add (hk t) (hj t),
      integral_add (integrable_const _) (hi t), integral_const, probReal_univ, one_smul]
    have h₁ := div_le_div_of_nonneg_right (ht t).2 (sq_nonneg δ)
    rw [show H * δ^4 / δ^2 = H * δ^2 by field_simp] at h₁
    linarith [mul_le_mul_of_nonneg_left (hx t).2.2 (sq_nonneg δ),
      mul_le_mul_of_nonneg_left (hy t).2.2 (sq_nonneg δ)]

structure RowBounds (ν : Measure T) (A : ℕ → GaussianSites T X) (B M : ℝ) : Prop where
  cross : ∀ n : ℕ, 1 ≤ n → ∀ m, n ≤ m → (A m).Coupled (A n) (A n).selfCov
  images : ∀ n : ℕ, 1 ≤ n → ∀ m, n ≤ m → (A m).ImageBounds (A n) ((1/2:ℝ)^n) B
  rows : ∀ n : ℕ, 1 ≤ n → ∀ m, n ≤ m → (A m).Rows (A n) ν ((1/2:ℝ)^n) M

theorem RowBounds.nested {ν : Measure T} [IsProbabilityMeasure ν]
    {A : ℕ → GaussianSites T X} {M C : ℝ} (h : RowBounds ν A B M)
    (hb : ∀ n, ∃ a, (A n).dataBound a) (hc : 100 * B^2 * M ≤ C^2) : Nested ν A C := by
  refine ⟨h.cross, fun n hn m hmn => ?_⟩
  obtain ⟨_,hf⟩ := hb m
  obtain ⟨_,hg⟩ := hb n
  rw [mul_pow]
  exact ((A m).gap_bound (A n) ν hf hg (h.cross n hn m hmn) (by positivity)
    (h.images n hn m hmn) (h.rows n hn m hmn)).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

end GaussianSites

namespace Rings.Realizes

variable {T ι E : Type} [MeasurableSpace T] [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Rings T ι E} {M : Meridian E}
  {b R P : ℝ} {ν : Measure T} {U : ℕ → Interaction} {Y : Interaction} {g : ℕ → Grid b R}

/-- Sufficient estimates for a Gaussian realization. The deterministic
row and image bounds may depend on the fixed rings and the period.
The full interaction is identified with its cutoff prescription. -/
structure Estimates (W : G.Realizes M ν g P U Y) : Prop where
  rows : ∃ B H, (∀ i, GaussianSites.RowBounds ν (fun n => W.grid n i) B H) ∧
    GaussianSites.RowBounds ν W.limit B H
  grid_value : ∀ i, (U i).V =ᵐ[(U i).μ] (U i).cutoffValue
  limit_value : Y.V =ᵐ[Y.μ] Y.cutoffValue
  grid_chaos : ∀ i, (U i).Hypercontractive
  limit_chaos : Y.Hypercontractive

theorem Estimates.tails [IsProbabilityMeasure ν]
    {W : G.Realizes M ν g P U Y} (h : W.Estimates)
    (hm : Tendsto (fun i => (g i).m) atTop atTop) (hP : 0 < P) :
    ∃ C, 0 < C ∧ (∀ i, (U i).ChaosTail C) ∧ Y.ChaosTail C := by
  obtain ⟨B,H,hg,hl⟩ := h.rows
  let C := 1 + √|100 * B^2 * H|
  have hc : 0 < C := by unfold C; positivity
  have hk : 100 * B^2 * H ≤ C^2 := by
    unfold C
    nlinarith [sq_sqrt (abs_nonneg (100 * B^2 * H)), sqrt_nonneg |100 * B^2 * H|,
      le_abs_self (100 * B^2 * H)]
  have hb (n : ℕ) := (W.fixed hm hP n).bounded
  refine ⟨C,hc,fun i => ?_,?_⟩
  · have hi (n : ℕ) : ∃ a, (W.grid n i).dataBound a := by
      obtain ⟨a,ha,_⟩ := hb n
      exact ⟨a,ha i⟩
    exact (((hg i).nested hi hk).finiteTail hi (fun n => W.grid_action n i)).chaos
      hc (h.grid_value i) (h.grid_chaos i)
  · have hi (n : ℕ) : ∃ a, (W.limit n).dataBound a := by
      obtain ⟨a,_,ha⟩ := hb n
      exact ⟨a,ha⟩
    exact ((hl.nested hi hk).finiteTail hi W.limit_action).chaos
      hc h.limit_value h.limit_chaos

end Rings.Realizes

end Ordered.Longitude
