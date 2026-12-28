-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopCutoffModes
public import Ordered.Proofs.LongitudeChaosLimit
public import Mathlib.Topology.Connected.Separation

/-! Section 22. The slice fields on the half circle as Gaussian sites,
with uniform covariance rows for every even multiplier, and the nested
row bounds of the sharp cutoffs. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real ProbabilityTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity.Rings
open RingModes Longitude

/-- Coefficients of the Wick fourth power and twice the Wick square. -/
structure Vertex (n : ℕ) where
  L : Place n → ℝ
  d : Place n → ℝ
  ml : Measurable L
  md : Measurable d

abbrev system (V : OU.State → ℝ) (cut : ℕ → OU.State → ℝ) (hV : Measurable V)
    (hc : ∀ l, Measurable (cut l)) : Interaction where
  Ω := OU.State
  μ := OU.μ
  V := V
  cut := cut
  measurable := hV
  cut_measurable := hc

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

def value₀ (q : Symbol) (l : ℕ) (B : Vertex n) (s : OU.State) (x : Place n) : ℝ :=
  Longitude.site (B.L x) (variance P (q.mul q) l x.1) 0 (B.d x) (filtered P q l s x)

theorem value₀_meas (q : Symbol) (l : ℕ) (B : Vertex n) :
    Measurable (fun p : OU.State × Place n => value₀ P q l B p.1 p.2) := by
  have h1 : Measurable (fun p : OU.State × Place n => B.L p.2) := B.ml.comp measurable_snd
  have h2 : Measurable (fun p : OU.State × Place n => B.d p.2) := B.md.comp measurable_snd
  have h3 : Measurable (fun p : OU.State × Place n => variance P (q.mul q) l p.2.1) :=
    (measurable_of_countable (variance P (q.mul q) l)).comp (measurable_fst.comp measurable_snd)
  have h4 := filtered_meas P q l
  unfold value₀ Longitude.site quadratic wick₄ wick₂
  fun_prop

/-- The integrated Wick polynomial over the half circle. -/
def total (q : Symbol) (l : ℕ) (B : Vertex n) (s : OU.State) : ℝ :=
  ∫ x, value₀ P q l B s x ∂places n

theorem total_meas [NeZero n] (q : Symbol) (l : ℕ) (B : Vertex n) :
    Measurable (total P q l B) :=
  (value₀_meas P q l B).stronglyMeasurable.integral_prod_right.measurable

section
variable {V : OU.State → ℝ} {cut : ℕ → OU.State → ℝ} {hV : Measurable V}
  {hc : ∀ l, Measurable (cut l)}

def sites (q : Symbol) (l : ℕ) (B : Vertex n) : GaussianSites (Place n) (system V cut hV hc) where
  φ := filtered P q l
  L := B.L
  v x := variance P (q.mul q) l x.1
  J _ := 0
  d := B.d
  K := covar P (q.mul q) l
  field_meas := filtered_meas P q l
  site_meas := value₀_meas P q l B
  projections r t u := same_forms P r (fun _ => q) l t u

variable (q : Symbol) (l : ℕ) (B : Vertex n)

theorem self_cov (x y : Place n) :
    (sites P q l B : GaussianSites _ (system V cut hV hc)).selfCov x y =
      covar P (q.mul q) l x y := by
  change (covar P (q.mul q) l x y + covar P (q.mul q) l y x)/2 = _
  rw [covar_symm]
  ring

theorem offset_zero (x : Place n) :
    (sites P q l B : GaussianSites _ (system V cut hV hc)).offset x = 0 := by
  change 3 * B.L x * (covar P (q.mul q) l x x - variance P (q.mul q) l x.1)^2 +
    quadratic (B.L x) 0 (B.d x) * (covar P (q.mul q) l x x - variance P (q.mul q) l x.1) = 0
  rw [covar_diag]
  ring

theorem correction_eq (x : Place n) :
    (sites P q l B : GaussianSites _ (system V cut hV hc)).correction x = B.d x/2 := by
  change quadratic (B.L x) 0 (B.d x) +
    6 * B.L x * (covar P (q.mul q) l x x - variance P (q.mul q) l x.1) = _
  rw [covar_diag]
  unfold quadratic
  ring
end

/-! ### Uniform sizes -/

def reach : ℝ := ∑ r : Level n, (2*(P.M.band r).a)⁻¹
def size : ℝ := reach P * (Row.spatialSize P.data)^2
def rowSize : ℝ := fullSize (size P) 2 + fullSize (size P) 6 + shellSize (size P) 2 +
  2*π*(size P)^2

theorem reach_nonneg : 0 ≤ reach P :=
  Finset.sum_nonneg fun r _ => by have := (P.M.band r).ha; positivity

theorem size_nonneg : 0 ≤ size P := mul_nonneg (reach_nonneg P) (sq_nonneg _)

theorem lineCov_bound (i j : Fin n) (k : ℤ) : |lineCov P i j k| ≤ size P / Cube.width k := by
  have hw := Cube.width_pos k
  have h := P.M.entry_bound |(k:ℝ)| (fun r => profile ((P.M.band r).freq |(k:ℝ)|)
    (2*(P.M.band r).freq |(k:ℝ)|) 0) (P.data.x i) (P.data.x j)
    (B := fun r => (2*(P.M.band r).a)⁻¹ / Cube.width k) (fun r => by
      have ha := (P.M.band r).ha
      have hl := (P.M.band r).lower |(k:ℝ)| (abs_nonneg _)
      have hp : 0 < (P.M.band r).freq |(k:ℝ)| := (P.M.band r).freq_pos (abs_nonneg _)
      rw [profile,abs_zero,mul_zero,neg_zero,exp_zero,Real.norm_eq_abs,abs_of_pos (by positivity),
        inv_eq_one_div,div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      unfold Cube.width
      linarith)
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_div,size]
  change reach P / _ * _ * _ ≤ _
  have hi : ‖P.data.x i‖ ≤ Row.spatialSize P.data :=
    Finset.single_le_sum (f := fun r => ‖P.data.x r‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hj : ‖P.data.x j‖ ≤ Row.spatialSize P.data :=
    Finset.single_le_sum (f := fun r => ‖P.data.x r‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have hr := reach_nonneg P
  rw [mul_assoc,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hr) hw.le
  rw [sq]
  exact mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi)

theorem small (q : Symbol) (i j : Fin n) : Small (size P) (fun k => q k * lineCov P i j k) := by
  intro k
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (q.bound k)).trans (lineCov_bound P i j k)

theorem fullSize_nonneg {A : ℝ} (h : 0 ≤ A) (p : ℕ) : 0 ≤ fullSize A p := by
  unfold fullSize shellSize
  positivity

theorem shellSize_nonneg {A : ℝ} (h : 0 ≤ A) (p : ℕ) : 0 ≤ shellSize A p := by
  unfold shellSize
  positivity

theorem rowSize_nonneg : 0 ≤ rowSize P := by
  have h := size_nonneg P
  have h1 := fullSize_nonneg h 2
  have h2 := fullSize_nonneg h 6
  have h3 := shellSize_nonneg h 2
  unfold rowSize
  positivity

variable [NeZero n]

theorem row_power (q : Symbol) (l : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 6) (x : Place n) :
    Integrable (fun y => covar P q l x y^p) (places n) ∧
      (∫ y, covar P q l x y^p ∂places n) ≤ fullSize (size P) p := by
  have he : Even p := by rcases hp with rfl | rfl <;> decide
  exact row_bound (g := fun i j θ => cosine (fun k => q k * lineCov P i j k) l θ^p)
    (fun i j => (cosine_continuous _ _).pow p)
    (fun i j θ => by simp only [cosine_periodic _ l θ]) (fun i j θ => he.pow_nonneg _)
    (fun i j => by simpa only [he.pow_abs] using (small P q i j).full hp l) x

theorem row_distance (q : Symbol) {l m : ℕ} (h : l ≤ m) (x : Place n) :
    Integrable (fun y => (covar P q m x y - covar P q l x y)^2) (places n) ∧
      (∫ y, (covar P q m x y - covar P q l x y)^2 ∂places n) ≤ shellSize (size P) 2 / 16^l :=
  row_bound (g := fun i j θ => (cosine (fun k => q k * lineCov P i j k) m θ -
      cosine (fun k => q k * lineCov P i j k) l θ)^2)
    (fun i j => ((cosine_continuous _ _).sub (cosine_continuous _ _)).pow 2)
    (fun i j θ => by simp only [cosine_periodic _ _ θ]) (fun i j θ => sq_nonneg _)
    (fun i j => by simpa only [sq_abs] using (small P q i j).tail (Or.inl rfl) h) x

/-- Different multipliers at the same cutoff. -/
theorem row_symbol (q r : Symbol) (l : ℕ) (x : Place n) {τ : ℝ}
    (h : ∑ k ∈ low l, ((q k - r k) / Cube.width k)^2 ≤ τ) :
    Integrable (fun y => (covar P q l x y - covar P r l x y)^2) (places n) ∧
      (∫ y, (covar P q l x y - covar P r l x y)^2 ∂places n) ≤ 2*π*(size P)^2 * τ := by
  refine row_bound (g := fun i j θ => (cosine (fun k => q k * lineCov P i j k) l θ -
      cosine (fun k => r k * lineCov P i j k) l θ)^2)
    (fun i j => ((cosine_continuous _ _).sub (cosine_continuous _ _)).pow 2)
    (fun i j θ => by simp only [cosine_periodic _ _ θ]) (fun i j θ => sq_nonneg _)
    (fun i j => ?_) x
  refine (cosine_distance _ _ l).trans ?_
  rw [mul_assoc (2*π)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_sum (g := fun k => (size P)^2 * ((q k - r k)/Cube.width k)^2)
    fun k _ => ?_).trans ?_
  · rw [← sub_mul,mul_pow,div_pow,mul_div_assoc',mul_comm ((size P)^2),mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hb := pow_le_pow_left₀ (abs_nonneg _) (lineCov_bound P i j k) 2
    rwa [sq_abs,div_pow] at hb
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem row_sum (q : Symbol) (l : ℕ) (x : Place n) :
    (∫ y, covar P q l x y^2 + covar P q l x y^6 ∂places n) ≤ rowSize P := by
  have h2 := row_power P q l (Or.inl rfl) x
  have h6 := row_power P q l (Or.inr rfl) x
  have h3 := shellSize_nonneg (size_nonneg P) 2
  rw [integral_add h2.1 h6.1]
  unfold rowSize
  linarith [h2.2,h6.2,show 0 ≤ 2*π*(size P)^2 by positivity]

/-! ### Nested sharp cutoffs -/

section
variable {V : OU.State → ℝ} {cut : ℕ → OU.State → ℝ} {hV : Measurable V}
  {hc : ∀ l, Measurable (cut l)} (B : Vertex n)

omit [NeZero n] in
def blocks : GaussianSites.Blocks (Channel n)
    (fun l => (sites P Symbol.one l B : GaussianSites _ (system V cut hV hc))) where
  modes c s x := loading P Symbol.one c x * noise P c s
  support := support n
  mono := support_mono n
  meas c := Measurable.of_eval fun x => (noise_meas P c).const_mul _
  independent := (noise_independent P).comp
    (fun c a x => loading P Symbol.one c x * a)
    (fun c => Measurable.of_eval fun x => measurable_id.const_mul _)
  sum _ _ := ae_of_all _ fun _ => rfl

omit [NeZero n] in
theorem joint : GaussianSites.Joint
    (fun l => (sites P Symbol.one l B : GaussianSites _ (system V cut hV hc))) :=
  fun r l t u => mixed_forms P r (fun _ => Symbol.one) l t u

def Vertex.Bounded (B : Vertex n) (A : ℝ) : Prop := ∀ x, |B.L x| ≤ A ∧ |B.d x| ≤ A

omit [NeZero n] in
theorem data_bound {A : ℝ} (h : B.Bounded A) (q : Symbol) (l : ℕ) :
    ∃ C, (sites P q l B : GaussianSites _ (system V cut hV hc)).dataBound C := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i => |variance P (q.mul q) l i|)).bddAbove
  have hm (i : Fin n) : |variance P (q.mul q) l i| ≤ max A C :=
    le_max_of_le_right (hC (Set.mem_range_self i))
  refine ⟨max A C,fun x => ⟨le_max_of_le_left (h x).1,hm _,?_,le_max_of_le_left (h x).2,?_⟩⟩
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]
    exact (abs_nonneg _).trans (hm x.1)
  · change |covar P (q.mul q) l x x| ≤ _
    rw [covar_diag]
    exact hm _

theorem row_bounds {A : ℝ} (h : B.Bounded A) :
    GaussianSites.RowBounds (places n)
      (fun l => (sites P Symbol.one l B : GaussianSites _ (system V cut hV hc)))
      A (1 + 3*rowSize P) := by
  have hA (x : Place n) : 0 ≤ A := (abs_nonneg _).trans (h x).1
  refine ⟨fun l _ m hm => (blocks P B).coupled hm,fun l _ m _ => ?_,fun l _ m hm => ?_⟩
  · refine ⟨rfl,fun x => (h x).1,fun x => ?_,fun x => ?_,fun x => ?_⟩
    · rw [correction_eq,abs_div,abs_two]
      linarith [(h x).2,abs_nonneg (B.d x)]
    · rw [correction_eq,correction_eq,sub_self,abs_zero]
      have := hA x
      positivity
    · rw [offset_zero,offset_zero,sub_self,abs_zero]
      have := hA x
      positivity
  · refine GaussianSites.Rows.of_L2_L6 _ _ _ (by positivity) (fun x => ?_) (fun x => ?_)
      (fun x => ?_)
    all_goals simp only [self_cov]
    · exact ⟨(row_power P _ m (Or.inl rfl) x).1,(row_power P _ m (Or.inr rfl) x).1,
        row_sum P _ m x⟩
    · exact ⟨(row_power P _ l (Or.inl rfl) x).1,(row_power P _ l (Or.inr rfl) x).1,
        row_sum P _ l x⟩
    · refine ⟨(row_distance P _ hm x).1,(row_distance P _ hm x).2.trans ?_⟩
      have he : ((1/2:ℝ)^l)^4 = 1/16^l := by
        rw [← pow_mul,Nat.mul_comm,pow_mul]
        norm_num [div_pow]
      rw [he,mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 := fullSize_nonneg (size_nonneg P) 2
      have h2 := fullSize_nonneg (size_nonneg P) 6
      unfold rowSize
      linarith [show 0 ≤ 2*π*(size P)^2 by positivity]
end

end Ordered.RingLoop
end
