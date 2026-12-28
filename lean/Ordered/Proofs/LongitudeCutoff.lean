-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeAverage
public import Ordered.Proofs.LongitudeGaussian
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Fixed cutoff convergence from Gaussian data

The parameter space can include time, longitude and the ring index.
Use the normalized volume as its probability measure and absorb the
total volume in `L,d`. A grid can be represented by cellwise constant
fields on the same space. Only joint measurability of the fields is used.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

/-- Data for one finite longitude cutoff. The covariance is periodic,
while `v` is the line variance used in Wick ordering. -/
structure GaussianSites (T : Type) [MeasurableSpace T] (X : Interaction) where
  φ : X.Ω → T → ℝ
  L : T → ℝ
  v : T → ℝ
  J : T → ℝ
  d : T → ℝ
  K : T → T → ℝ
  field_meas : Measurable (Function.uncurry φ)
  site_meas : Measurable (fun p : X.Ω × T =>
    site (L p.2) (v p.2) (J p.2) (d p.2) (φ p.1 p.2))
  projections : ∀ (n : ℕ) (t : Fin n → T) (u : Fin n → ℝ),
    ∃ q : ℝ≥0, (q : ℝ) = ∑ i, ∑ j, u i * u j * K (t i) (t j) ∧
      HasLaw (fun z => ∑ i, u i * φ z (t i)) (gaussianReal 0 q) X.μ

namespace GaussianSites

variable {T : Type} [MeasurableSpace T] {X : Interaction} (F : GaussianSites T X)
  {n : ℕ}

/-- The ordinary second moment of the site polynomial. -/
def second (L v J d a : ℝ) :=
  let b := (mass L v J d - 1) / 2
  let c := site L v J d 0
  L ^ 2 * (105 * a ^ 4) + 2 * L * b * (15 * a ^ 3) +
    (b ^ 2 + 2 * L * c) * (3 * a ^ 2) + 2 * b * c * a + c ^ 2

theorem site_second (t : T) :
    Mean X.μ (fun z => site (F.L t) (F.v t) (F.J t) (F.d t) (F.φ z t) ^ 2)
      (second (F.L t) (F.v t) (F.J t) (F.d t) (F.K t t)) := by
  obtain ⟨q,hq,hl⟩ := F.projections 1 (fun _ => t) (fun _ => 1)
  have h : HasLaw (fun z => F.φ z t) (gaussianReal 0 q) X.μ := by simpa using hl
  have hk : (q : ℝ) = F.K t t := by simpa using hq
  let b := (mass (F.L t) (F.v t) (F.J t) (F.d t) - 1) / 2
  let c := site (F.L t) (F.v t) (F.J t) (F.d t) 0
  refine (((((gaussian_moment h 8).scale (F.L t ^ 2)).add
    ((gaussian_moment h 6).scale (2 * F.L t * b))).add
    ((gaussian_moment h 4).scale (b^2 + 2 * F.L t * c))).add
    ((gaussian_moment h 2).scale (2 * b * c)) |>.add (Mean.const (c^2))).congr
    (fun z => ?_) ?_
  · rw [mass_match _ _ _ _ (F.φ z t)]
    unfold bare b c
    ring
  · unfold second b c
    norm_num [gaussMoment, hk]
    ring

def process {B : ℝ} (h : ∀ t, second (F.L t) (F.v t) (F.J t) (F.d t) (F.K t t) ≤ B) :
    Average.Process T X B where
  f z t := site (F.L t) (F.v t) (F.J t) (F.d t) (F.φ z t)
  meas := F.site_meas
  sq_int t := (F.site_second t).integrable
  sq_bound t := (F.site_second t).value.trans_le (h t)

/-- The four deterministic entries are included with the random field
in a single possibly degenerate Gaussian vector. -/
abbrev Samples (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ (Fin n × Fin 4))

def coefficients (t : T) : Fin 4 → ℝ := ![F.L t, F.v t, F.J t, F.d t]

def sample (t : Fin n → T) (z : X.Ω) : Samples n :=
  WithLp.toLp 2 (Sum.elim (fun i => F.φ z (t i)) (fun p => F.coefficients (t p.1) p.2))

theorem sample_meas (t : Fin n → T) : Measurable (F.sample t) := by
  unfold sample
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval ?_)
  rintro (i|i)
  · exact F.field_meas.comp (measurable_id.prodMk measurable_const)
  · exact measurable_const

def shift (t : Fin n → T) (u : Samples n) :=
  ∑ i : Fin n × Fin 4, u (Sum.inr i) * F.coefficients (t i.1) i.2

def variance (t : Fin n → T) (u : Samples n) :=
  ∑ i, ∑ j, u (Sum.inl i) * u (Sum.inl j) * F.K (t i) (t j)

theorem sample_law (t : Fin n → T) (u : Samples n) :
    ∃ q : ℝ≥0, (q : ℝ) = F.variance t u ∧
      HasLaw (fun z => ⟪F.sample t z, u⟫) (gaussianReal (F.shift t u) q) X.μ := by
  obtain ⟨q,hq,hl⟩ := F.projections n t (fun i => u (Sum.inl i))
  refine ⟨q,hq,?_⟩
  have he := gaussianReal_add_const hl (F.shift t u)
  rw [zero_add] at he
  simpa [sample, PiLp.inner_apply, Fintype.sum_sum_type, Real.inner_apply, shift]
    using he

theorem sample_char (t : Fin n → T) (u : Samples n) :
    charFun (X.μ.map (F.sample t)) u =
      Complex.exp (F.shift t u * Complex.I - (F.variance t u : ℂ) / 2) := by
  obtain ⟨q,hq,hl⟩ := F.sample_law t u
  rw [charFun_map_eq_charFun_map_inner_one (F.sample_meas t).aemeasurable u,
    hl.map_eq, charFun_gaussianReal]
  simp [hq]

variable {U : ℕ → Interaction} {Y : Interaction} {A : ∀ i, GaussianSites T (U i)}
  {D : GaussianSites T Y}

structure Converges (A : ∀ i, GaussianSites T (U i)) (D : GaussianSites T Y) : Prop where
  L : ∀ t, Tendsto (fun i => (A i).L t) atTop (𝓝 (D.L t))
  v : ∀ t, Tendsto (fun i => (A i).v t) atTop (𝓝 (D.v t))
  J : ∀ t, Tendsto (fun i => (A i).J t) atTop (𝓝 (D.J t))
  d : ∀ t, Tendsto (fun i => (A i).d t) atTop (𝓝 (D.d t))
  K : ∀ t s, Tendsto (fun i => (A i).K t s) atTop (𝓝 (D.K t s))

theorem Converges.sample_limit (h : Converges A D) (t : Fin n → T) :
    TendstoInDistribution (fun i => (A i).sample t) atTop (D.sample t)
      (fun i => (U i).μ) Y.μ := by
  apply TendstoInDistribution.of_tendsto_charFun
    (fun i => ((A i).sample_meas t).aemeasurable) (D.sample_meas t).aemeasurable
  intro u
  have hc (s : T) (j : Fin 4) :
      Tendsto (fun i => (A i).coefficients s j) atTop (𝓝 (D.coefficients s j)) := by
    fin_cases j
    · exact h.L s
    · exact h.v s
    · exact h.J s
    · exact h.d s
  have h₁ : Tendsto (fun i => (A i).shift t u) atTop (𝓝 (D.shift t u)) :=
    tendsto_finsetSum _ fun j _ => (hc _ _).const_mul _
  have h₂ : Tendsto (fun i => (A i).variance t u) atTop (𝓝 (D.variance t u)) :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => (h.K _ _).const_mul _
  simp_rw [sample_char]
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (((Complex.continuous_ofReal.tendsto _ |>.comp h₁).mul_const _).sub
      ((Complex.continuous_ofReal.tendsto _ |>.comp h₂).div_const _))

def sampleTest (b : ℝ) (u : Samples n) :=
  ∏ i, Average.clamp b (site (u (Sum.inr (i,0))) (u (Sum.inr (i,1)))
    (u (Sum.inr (i,2))) (u (Sum.inr (i,3))) (u (Sum.inl i)))

theorem sampleTest_continuous (b : ℝ) : Continuous (sampleTest (n := n) b) := by
  unfold sampleTest Average.clamp site wick₄ wick₂ quadratic
  fun_prop

theorem sampleTest_bound {b : ℝ} (hb : 0 < b) (u : Samples n) : ‖sampleTest b u‖ ≤ b ^ n := by
  unfold sampleTest
  rw [norm_prod]
  simpa using Finset.prod_le_prod₀ (s := univ) (f := fun i : Fin n =>
    ‖Average.clamp b (site (u (Sum.inr (i,0))) (u (Sum.inr (i,1)))
      (u (Sum.inr (i,2))) (u (Sum.inr (i,3))) (u (Sum.inl i)))‖)
    (g := fun _ => b) (fun _ _ => norm_nonneg _) (fun _ _ => Average.clamp_bound hb _)

def secondBound (B : ℝ) := ∀ t, second (F.L t) (F.v t) (F.J t) (F.d t) (F.K t t) ≤ B

theorem test_eq {B b : ℝ} (h : F.secondBound B) (hb : 0 < b)
    (l : List T) (z : X.Ω) :
    ((F.process h).trunc hb).obs l z = sampleTest b (F.sample l.get z) := by
  unfold Average.Bounded.obs
  rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
  rfl

theorem Converges.lists (h : Converges A D) {B b : ℝ}
    (hA : ∀ i, (A i).secondBound B) (hD : D.secondBound B) (hb : 0 < b) :
    Average.Bounded.Lists (fun i => ((A i).process (hA i)).trunc hb)
      ((D.process hD).trunc hb) := by
  intro l
  have hl := h.sample_limit l.get
  let f : BoundedContinuousFunction (Samples l.length) ℝ :=
    ⟨⟨sampleTest b, sampleTest_continuous b⟩, 2 * b ^ l.length, fun u v => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [sampleTest_bound hb u, sampleTest_bound hb v])⟩
  have ht := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hl.forall_aemeasurable hl.aemeasurable_limit).mp hl f
  simp_rw [test_eq]
  exact ht

/-- It is enough to bound ordinary coefficients and variances at fixed cutoff. -/
def dataBound (C : ℝ) := ∀ t, |F.L t| ≤ C ∧ |F.v t| ≤ C ∧ |F.J t| ≤ C ∧
    |F.d t| ≤ C ∧ |F.K t t| ≤ C

theorem uniform_second (C : ℝ) :
    ∃ B, ∀ {X : Interaction} (F : GaussianSites T X), F.dataBound C → F.secondBound B := by
  let P (u : Fin 5 → ℝ) := second (u 0) (u 1) (u 2) (u 3) (u 4)
  have hp : Continuous P := by
    unfold P second site mass quadratic wick₄ wick₂
    fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := fun _ : Fin 5 => -C) (b := fun _ => C)
    ).exists_bound_of_continuousOn hp.continuousOn
  refine ⟨B, fun {X} G h t => ?_⟩
  let u : Fin 5 → ℝ := ![G.L t, G.v t, G.J t, G.d t, G.K t t]
  have hu (i : Fin 5) : |u i| ≤ C := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h t
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
  exact (le_abs_self (P u)).trans (hB u ⟨fun i => (abs_le.mp (hu i)).1,
    fun i => (abs_le.mp (hu i)).2⟩)

def action (ν : Measure T) (z : X.Ω) :=
  ∫ t, site (F.L t) (F.v t) (F.J t) (F.d t) (F.φ z t) ∂ν

theorem Converges.action_limit (h : Converges A D) (ν : Measure T) [IsProbabilityMeasure ν]
    {C : ℝ} (hA : ∀ i, (A i).dataBound C) (hD : D.dataBound C)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∃ B, ∀ x, |f x| ≤ B) :
    Tendsto (fun i => ∫ z, f ((A i).action ν z) ∂(U i).μ) atTop
      (𝓝 (∫ z, f (D.action ν z) ∂Y.μ)) := by
  obtain ⟨B,hB⟩ := uniform_second (T := T) C
  exact Average.Process.tendsto_avg_test ν
    (fun _ hb' => h.lists (B := B) (fun i => hB _ (hA i)) (hB _ hD) hb') hf hb

/-- One common parameter space and probability measure, for example the
product of normalized time, angle and ring weights. Only the deterministic
bounds for this cutoff need be uniform over meshes. -/
structure Fixed (ν : Measure T) (U : ℕ → Interaction) (Y : Interaction) (n : ℕ) where
  grid : ∀ i, GaussianSites T (U i)
  limit : GaussianSites T Y
  conv : Converges grid limit
  bounded : ∃ C, (∀ i, (grid i).dataBound C) ∧ limit.dataBound C
  grid_action : ∀ i, (U i).cut n =ᵐ[(U i).μ] (grid i).action ν
  limit_action : Y.cut n =ᵐ[Y.μ] limit.action ν

theorem cutoffLimit {ν : Measure T} [IsProbabilityMeasure ν]
    (h : ∀ n : ℕ, 1 ≤ n → Nonempty (Fixed ν U Y n)) : Interaction.CutoffLimit U Y := by
  intro n hn f hf hb
  obtain ⟨W⟩ := h n hn
  obtain ⟨C,hA,hD⟩ := W.bounded
  have he (i : ℕ) : (∫ z, f ((U i).cut n z) ∂(U i).μ) =
      ∫ z, f ((W.grid i).action ν z) ∂(U i).μ :=
    integral_congr_ae ((W.grid_action i).fun_comp f)
  have hl : (∫ z, f (Y.cut n z) ∂Y.μ) = ∫ z, f (W.limit.action ν z) ∂Y.μ :=
    integral_congr_ae (W.limit_action.fun_comp f)
  simp_rw [he, hl]
  exact W.conv.action_limit ν hA hD hf hb

/-! ## Uniform lower bounds and hypercontractivity -/

/-- For the cutoff `16^n`, a variance bound linear in `n` is enough.
The constant controls the negative part of the integrated potential. -/
def LowerData (n : ℕ) (C : ℝ) : Prop :=
  ∃ a A B K : ℝ, 0 < a ∧ 10 * A * K ^ 2 + B ^ 2 / (2 * a) ≤ C ∧
    ∀ t, F.L t ∈ Set.Icc a A ∧ |F.v t| ≤ K * (n : ℝ) ∧
      |quadratic (F.L t) (F.J t) (F.d t)| ≤ B

theorem lower {ν : Measure T} [IsProbabilityMeasure ν] {n : ℕ} {C M : ℝ}
    (hn : 1 ≤ n) (hc : F.LowerData n C) (hm : F.dataBound M)
    (haction : X.cut n =ᵐ[X.μ] F.action ν) :
    ∀ᵐ z ∂X.μ, -C * (n : ℝ)^2 ≤ X.cut n z := by
  obtain ⟨a,A,B,K,ha,hC,h⟩ := hc
  obtain ⟨D,hD⟩ := uniform_second (T := T) M
  let P := F.process (hD F hm)
  have hi := P.joint ν
  filter_upwards [hi.prod_right_ae, haction] with z hz he
  rw [he]
  have hlow (t : T) : -C * (n : ℝ)^2 ≤ P.f z t := by
    obtain ⟨h₁,h₂,h₃⟩ := h t
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hC) (sq_nonneg _)).trans
      (site_lower_uniform ha h₁.1 h₁.2 h₂ h₃ (by exact_mod_cast hn) _)
  simpa only [integral_const, probReal_univ, one_smul] using!
    integral_mono (integrable_const (-C * (n:ℝ)^2)) hz hlow

end GaussianSites

namespace Interaction

/-- The external Gaussian hypercontractivity input only. -/
def Hypercontractive (X : Interaction) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, 2 ≤ p →
    Integrable (fun z => |X.V z - X.cut n z| ^ p) X.μ ∧
    (∫ z, |X.V z - X.cut n z| ^ p ∂X.μ) ≤
      ((p:ℝ) ^ 2 * √(∫ z, |X.V z - X.cut n z| ^ 2 ∂X.μ))^p

/-- The only moment inequalities required below. The first is an L²
estimate at cutoff `16^n`. The second is the external hypercontractive
estimate for chaoses of degree at most four. -/
structure ChaosTail (X : Interaction) (C : ℝ) : Prop where
  variance : ∀ n : ℕ, 1 ≤ n →
    (∫ z, |X.V z - X.cut n z| ^ 2 ∂X.μ) ≤ (C * (1/2 : ℝ)^n)^2
  hypercontractive : X.Hypercontractive

theorem ChaosTail.control {X : Interaction} {C : ℝ} (h : X.ChaosTail C) (hc : 0 < C)
    (hl : ∀ n : ℕ, 1 ≤ n → ∀ᵐ z ∂X.μ, -C * (n:ℝ)^2 ≤ X.cut n z) :
    X.Control C := by
  refine ⟨hc,hl,fun n hn p hp => ?_⟩
  obtain ⟨hi,he⟩ := h.hypercontractive n hn p hp
  refine ⟨hi, he.trans (pow_le_pow_left₀ (by positivity) ?_ _)⟩
  have hx := Real.sqrt_le_sqrt (h.variance n hn)
  rw [Real.sqrt_sq (by positivity)] at hx
  unfold errorSize
  linarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (p:ℝ))]

end Interaction

end Ordered.Longitude
