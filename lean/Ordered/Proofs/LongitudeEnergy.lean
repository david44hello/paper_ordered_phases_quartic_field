-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeModes
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Ordered.Proofs.LongitudeCutoff

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Reduction of the L² cutoff estimate to deterministic covariance integrals

In addition to the law at each cutoff, nested cutoffs need their joint
law in the same process. We take their mixed covariance to be the
smaller periodic covariance. Variances and expectations use the actual
line Wick ordering, so the lower-degree correction terms are included.
-/

open MeasureTheory

namespace Average.Process

variable {T : Type} [MeasurableSpace T] {X : Interaction} {B D : ℝ}
  (F : Average.Process T X B) (ν : Measure T) [IsProbabilityMeasure ν]

private theorem avg_sq : Integrable (fun z => F.avg ν z ^ 2) X.μ := by
  have hi := F.joint_sq ν
  refine hi.integral_prod_left.mono' ((F.avg_measurable ν).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hi.prod_right_ae] with z hz
  change ‖F.avg ν z ^ 2‖ ≤ ∫ t, F.f z t ^ 2 ∂ν
  have hm : Measurable (F.f z) := F.meas.comp (measurable_const.prodMk measurable_id)
  have hf : Integrable (F.f z) ν := (hz.add (integrable_const 1)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun t => by
      change ‖F.f z t‖ ≤ F.f z t ^ 2 + 1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (F.f z t - 1), sq_nonneg (F.f z t + 1)])
  have ht : 0 ≤ ∫ t, F.f z t ^ 2 - 2 * F.avg ν z * F.f z t + F.avg ν z ^ 2 ∂ν :=
    integral_nonneg fun t => by
      change (0:ℝ) ≤ _
      nlinarith [sq_nonneg (F.f z t - F.avg ν z)]
  have hs : Integrable (fun t => F.f z t ^ 2) ν := hz
  have hu : Integrable (fun t => F.f z t ^ 2 - 2 * F.avg ν z * F.f z t) ν :=
    hs.sub (hf.const_mul _)
  rw [integral_add hu (integrable_const _),
    integral_sub hs (hf.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  unfold avg at *
  linarith

theorem avg_mul {Z : X.Ω → ℝ} (hm : Measurable Z)
    (hi : Integrable (fun z => Z z ^ 2) X.μ) {a : T → ℝ}
    (h : ∀ t, Mean X.μ (fun z => Z z * F.f z t) (a t)) :
    Mean X.μ (fun z => Z z * F.avg ν z) (∫ t, a t ∂ν) := by
  have hp : Integrable (fun p => Z p.1 * F.f p.1 p.2) (X.μ.prod ν) := by
    refine ((hi.comp_fst ν).add (F.joint_sq ν)).mono'
      (((hm.comp measurable_fst).mul F.meas).aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    change ‖Z p.1 * F.f p.1 p.2‖ ≤ Z p.1 ^ 2 + F.f p.1 p.2 ^ 2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (Z p.1 - F.f p.1 p.2),
      sq_nonneg (Z p.1 + F.f p.1 p.2)]
  constructor
  · simpa only [avg, integral_const_mul] using! hp.integral_prod_left
  · simp_rw [avg, ← integral_const_mul]
    rw [integral_integral_swap (f := fun z t => Z z * F.f z t) hp]
    exact integral_congr_ae (Eventually.of_forall fun t => (h t).value)

theorem avg_product (G : Average.Process T X D) {a : T → T → ℝ}
    (h : ∀ t s, Mean X.μ (fun z => F.f z t * G.f z s) (a t s)) :
    Mean X.μ (fun z => F.avg ν z * G.avg ν z) (∫ t, ∫ s, a t s ∂ν ∂ν) := by
  refine (F.avg_mul ν (G.avg_measurable ν) (G.avg_sq ν)
    (a := fun t => ∫ s, a t s ∂ν) (fun t => ?_)).congr (fun z => mul_comm _ _) rfl
  exact (G.avg_mul ν (F.meas.comp (measurable_id.prodMk measurable_const)) (F.sq_int t)
    (h t)).congr (fun z => mul_comm _ _) rfl

end Average.Process

namespace GaussianSites

variable {T : Type} [MeasurableSpace T] {X : Interaction} (F G : GaussianSites T X)

/-- Centering constant, lower-chaos coefficient, and mixed raw moment. -/
def offset (t : T) :=
  3 * F.L t * (F.K t t - F.v t)^2 + quadratic (F.L t) (F.J t) (F.d t) * (F.K t t - F.v t)

def correction (t : T) :=
  quadratic (F.L t) (F.J t) (F.d t) + 6 * F.L t * (F.K t t - F.v t)

def mixed (C : T → T → ℝ) (t s : T) :=
  24 * F.L t * G.L s * C t s ^ 4 +
    2 * F.correction t * G.correction s * C t s ^ 2 + F.offset t * G.offset s

def density (z : X.Ω) (t : T) := site (F.L t) (F.v t) (F.J t) (F.d t) (F.φ z t)

theorem pair (t s : T) : GaussianPair X.μ (fun z => F.φ z t) (fun z => F.φ z s)
    (F.K t t) (F.K s s) ((F.K t s + F.K s t) / 2) := by
  intro r u
  obtain ⟨q,hq,hl⟩ := F.projections 2 ![t,s] ![r,u]
  refine ⟨q, ?_, ?_⟩
  · simp [Fin.sum_univ_two] at hq
    rw [hq]
    ring
  · simpa [Fin.sum_univ_two] using hl

theorem density_mean (t : T) :
    Mean X.μ (fun z => F.density z t) (F.offset t) := by
  have hh := F.pair t t
  refine (((hh.mean₄.scale (F.L t)).add (hh.mean₂.scale (F.correction t))).add
    (Mean.const (F.offset t))).congr (fun z => ?_) (by ring)
  rw [density, site_change _ _ _ _ (F.K t t - F.v t), add_sub_cancel]
  rfl

def Coupled (C : T → T → ℝ) : Prop := ∀ t s,
  GaussianPair X.μ (fun z => F.φ z t) (fun z => G.φ z s) (F.K t t) (G.K s s) (C t s)

theorem density_product {C : T → T → ℝ} (h : F.Coupled G C) (t s : T) :
    Mean X.μ (fun z => F.density z t * G.density z s) (F.mixed G C t s) := by
  have hc := (h t s).site_covariance (F.L t) (F.v t) (F.J t) (F.d t)
    (G.L s) (G.v s) (G.J s) (G.d s)
  refine (((hc.add ((F.density_mean t).scale (G.offset s))).add
    ((G.density_mean s).scale (F.offset t))).sub
    (Mean.const (F.offset t * G.offset s))).congr (fun z => ?_) ?_
  · unfold density offset
    ring
  · unfold mixed correction
    ring

variable (ν : Measure T) [IsProbabilityMeasure ν]

def energy (C : T → T → ℝ) := ∫ t, ∫ s, F.mixed G C t s ∂ν ∂ν

theorem action_product {C : T → T → ℝ} (h : F.Coupled G C) {A B : ℝ}
    (hf : F.dataBound A) (hg : G.dataBound B) :
    Mean X.μ (fun z => F.action ν z * G.action ν z) (F.energy G ν C) := by
  obtain ⟨_,h₁⟩ := uniform_second (T := T) A
  obtain ⟨_,h₂⟩ := uniform_second (T := T) B
  exact (F.process (h₁ F hf)).avg_product ν (G.process (h₂ G hg)) (F.density_product G h)

def selfCov (t s : T) := (F.K t s + F.K s t) / 2

/-- All entries of the error are deterministic polynomials in the
periodic covariance, image variances, and site coefficients. -/
def gap := F.energy F ν F.selfCov + G.energy G ν G.selfCov - 2 * F.energy G ν G.selfCov

theorem action_gap (h : F.Coupled G G.selfCov) {A B : ℝ}
    (hf : F.dataBound A) (hg : G.dataBound B) :
    Mean X.μ (fun z => |F.action ν z - G.action ν z|^2) (F.gap G ν) := by
  exact (((F.action_product F ν (C := F.selfCov) F.pair hf hf).add
    (G.action_product G ν (C := G.selfCov) G.pair hg hg)).sub
    ((F.action_product G ν h hf hg).scale 2)).congr
      (fun z => by rw [sq_abs]; ring) rfl

end GaussianSites

namespace Interaction

open scoped ENNReal

variable {X : Interaction} {C : ℝ}

/-- The random variable specified by the cutoff prescription. -/
def cutoffValue (X : Interaction) (z : X.Ω) := limUnder atTop (fun n => X.cut n z)

/-- Purely finite L² Cauchy estimate with an explicit rate. -/
def FiniteTail (X : Interaction) (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, n ≤ m →
    Integrable (fun z => |X.cut m z - X.cut n z| ^ 2) X.μ ∧
    (∫ z, |X.cut m z - X.cut n z| ^ 2 ∂X.μ) ≤ (C * (1/2 : ℝ)^n)^2

theorem FiniteTail.tendsto_ae (h : X.FiniteTail C) (hc : 0 < C) :
    ∀ᵐ z ∂X.μ, Tendsto (fun n => X.cut n z) atTop (𝓝 (X.cutoffValue z)) := by
  let D (n : ℕ) (z : X.Ω) := dist (X.cut (n+1) z) (X.cut (n+2) z)
  let a (n : ℕ) := C * (1/2 : ℝ) ^ (n+1)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hd (n : ℕ) : Measurable (D n) :=
    (X.cut_measurable (n+1)).dist (X.cut_measurable (n+2))
  have hi (n : ℕ) : Integrable (D n) X.μ ∧ (∫ z, D n z ∂X.μ) ≤ a n := by
    obtain ⟨hi,hb⟩ := h (n+1) (by omega) (n+2) (by omega)
    let B (z : X.Ω) := (|X.cut (n+2) z - X.cut (n+1) z| ^ 2 + (a n)^2) / (2 * a n)
    have hB : Integrable B X.μ := (hi.add (integrable_const _)).div_const _
    have he (z : X.Ω) : D n z ≤ B z := by
      unfold B D
      rw [dist_comm, Real.dist_eq, le_div_iff₀ (mul_pos two_pos (ha n))]
      linarith [sq_nonneg (|X.cut (n+2) z - X.cut (n+1) z| - a n)]
    have hD : Integrable (D n) X.μ := hB.mono' (hd n).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (show 0 ≤ D n z from dist_nonneg)]
        exact he z)
    refine ⟨hD,(integral_mono hD hB he).trans ?_⟩
    unfold B
    rw [integral_div, integral_add hi (integrable_const _), integral_const, probReal_univ,
      one_smul, div_le_iff₀ (mul_pos two_pos (ha n))]
    change _ ≤ a n ^ 2 at hb
    linarith
  have hs : Summable a :=
    ((summable_nat_add_iff 1).mpr summable_geometric_two).mul_left C
  have hlim : (∫⁻ z, ∑' n, ENNReal.ofReal (D n z) ∂X.μ) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hd n).ennreal_ofReal.aemeasurable)]
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n).1 (Eventually.of_forall
      fun _ => dist_nonneg)]
    exact ENNReal.ofReal_le_ofReal (hi n).2
  filter_upwards [ae_lt_top' (AEMeasurable.tsum
    (fun n => (hd n).ennreal_ofReal.aemeasurable)) hlim]
    with z hz
  apply CauchySeq.tendsto_limUnder
  apply cauchySeq_of_summable_dist
  rw [← summable_nat_add_iff 1]
  have hu := ENNReal.summable_toReal hz.ne
  simpa only [D, ENNReal.toReal_ofReal dist_nonneg] using! hu

theorem FiniteTail.variance (h : X.FiniteTail C) (hc : 0 < C)
    (hv : X.V =ᵐ[X.μ] X.cutoffValue) {n : ℕ} (hn : 1 ≤ n)
    (hi : Integrable (fun z => |X.V z - X.cut n z| ^ 2) X.μ) :
    (∫ z, |X.V z - X.cut n z| ^ 2 ∂X.μ) ≤ (C * (1/2 : ℝ)^n)^2 := by
  let D (m : ℕ) (z : X.Ω) := ENNReal.ofReal (|X.cut m z - X.cut n z|^2)
  have hm (m : ℕ) : Measurable (D m) :=
    (((X.cut_measurable m).sub (X.cut_measurable n)).abs.pow_const 2).ennreal_ofReal
  have he : (fun z => ENNReal.ofReal (|X.V z - X.cut n z|^2)) =ᵐ[X.μ]
      (fun z => liminf (fun m => D m z) atTop) := by
    filter_upwards [hv, h.tendsto_ae hc] with z hz ht
    rw [hz]
    exact (ENNReal.tendsto_ofReal
      ((ht.sub (tendsto_const_nhds (x := X.cut n z))).abs.pow 2)).liminf_eq.symm
  have ht : (∫⁻ z, ENNReal.ofReal (|X.V z - X.cut n z|^2) ∂X.μ) ≤
      ENNReal.ofReal ((C * (1/2 : ℝ)^n)^2) := by
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le' ?_)
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop n] with m hmn
    obtain ⟨hi',hb⟩ := h n hn m hmn
    unfold D
    rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)] at ht
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp ht

theorem FiniteTail.chaos (h : X.FiniteTail C) (hc : 0 < C)
    (hv : X.V =ᵐ[X.μ] X.cutoffValue) (hh : X.Hypercontractive) : X.ChaosTail C :=
  ⟨fun n hn => h.variance hc hv hn (hh n hn 2 le_rfl).1,hh⟩

end Interaction

namespace GaussianSites

variable {T : Type} [MeasurableSpace T] {X : Interaction}
  {ν : Measure T} [IsProbabilityMeasure ν] {C : ℝ}

/-- Joint projections of nested cutoffs and a deterministic estimate.
`gap` is defined above using only coefficients and covariance entries. -/
structure Nested (ν : Measure T) (F : ℕ → GaussianSites T X) (C : ℝ) : Prop where
  cross : ∀ n : ℕ, 1 ≤ n → ∀ m, n ≤ m → (F m).Coupled (F n) (F n).selfCov
  bound : ∀ n : ℕ, 1 ≤ n → ∀ m, n ≤ m → (F m).gap (F n) ν ≤ (C * (1/2:ℝ)^n)^2

theorem Nested.finiteTail {F : ℕ → GaussianSites T X}
    (h : Nested ν F C) (hb : ∀ n, ∃ A, (F n).dataBound A)
    (ha : ∀ n, X.cut n =ᵐ[X.μ] (F n).action ν) : X.FiniteTail C := by
  intro n hn m hmn
  obtain ⟨_,hm⟩ := hb m
  obtain ⟨_,hn'⟩ := hb n
  have hgap := (F m).action_gap (F n) ν (h.cross n hn m hmn) hm hn'
  have he : (fun z => |X.cut m z - X.cut n z| ^ 2) =ᵐ[X.μ]
      (fun z => |(F m).action ν z - (F n).action ν z| ^ 2) := by
    filter_upwards [ha m, ha n] with z h₁ h₂
    rw [h₁,h₂]
  exact ⟨hgap.integrable.congr he.symm,
    (integral_congr_ae he).trans_le (hgap.value.trans_le (h.bound n hn m hmn))⟩

end GaussianSites

end Ordered.Longitude
