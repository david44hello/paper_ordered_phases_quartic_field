-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Std.Tactic.BVDecide.Normalize.Prop
public import QuarticField.Boundary
public import Aesop.Main
public import QuarticField.Fields

/-! Adapted from QuarticField.{Split, Conditioning, GibbsKernel, RestrictedKernel,
Reindex, MixIntegral} in 287. Copyright (C) Dave Goel 2026--now. Apache-2.0.
The namespaces and imports are local to this development. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Surface

section
namespace Split
open LatticeGibbs.Quartic

variable {I : Type}
abbrev In (A : I → Prop) := Subtype A
abbrev Out (A : I → Prop) := {i // ¬ A i}

def split (A : I → Prop) [DecidablePred A] :
    (I → ℝ) ≃ᵐ (In A → ℝ) × (Out A → ℝ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) A

variable (A : I → Prop) [DecidablePred A]

def left (φ : I → ℝ) (i : In A) := φ i.val
def right (φ : I → ℝ) (i : Out A) := φ i.val
def join (x : In A → ℝ) (y : Out A → ℝ) := (split A).symm (x,y)

theorem projections (x : In A → ℝ) (y : Out A → ℝ) :
    left A (join A x y) = x ∧ right A (join A x y) = y :=
  Prod.mk.inj ((split A).apply_symm_apply (x,y))

theorem join_left (x : In A → ℝ) (y : Out A → ℝ) (i : In A) :
    join A x y i.val = x i := congrFun (projections A x y).1 i

theorem join_right (x : In A → ℝ) (y : Out A → ℝ) (i : Out A) :
    join A x y i.val = y i := congrFun (projections A x y).2 i

theorem reassemble (φ : I → ℝ) : join A (left A φ) (right A φ) = φ :=
  (split A).symm_apply_apply φ

variable [Fintype I]
variable (J : I → I → ℝ) (h r l : I → ℝ)

def Jl (i j : In A) := J i.val j.val
def Jr (i j : Out A) := J i.val j.val

def source (y : Out A → ℝ) (i : In A) :=
  h i.val + ∑ j : Out A, J i.val j.val * y j

def inside (y : Out A → ℝ) := weight (Jl A J) (source A J h y) (left A r) (left A l)
def outside := weight (Jr A J) (right A h) (right A r) (right A l)

theorem split_pair (sym : ∀ i j, J i j = J j i) (φ : I → ℝ) :
    (∑ i, ∑ j, J i j * φ i * φ j) =
    (∑ i : In A, ∑ j : In A, J i.val j.val * φ i.val * φ j.val) +
    (∑ i : Out A, ∑ j : Out A, J i.val j.val * φ i.val * φ j.val) +
      2 * ∑ i : In A, (∑ j : Out A, J i.val j.val * φ j.val) * φ i.val := by
  have eq (i) : (∑ j, J i j * φ i * φ j) =
      (∑ j : In A, J i j.val * φ i * φ j.val) +
      (∑ j : Out A, J i j.val * φ i * φ j.val) :=
    (Fintype.sum_subtype_add_sum_subtype A _).symm
  rw [← Fintype.sum_subtype_add_sum_subtype A (fun i => ∑ j, J i j * φ i * φ j)]
  simp only [eq, Finset.sum_add_distrib, Finset.sum_mul]
  have h1 : (∑ i : Out A, ∑ j : In A, J i.val j.val * φ i.val * φ j.val) =
      (∑ i : In A, ∑ j : Out A, J i.val j.val * φ j.val * φ i.val) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym j.val i.val]
  have h2 : (∑ i : In A, ∑ j : Out A, J i.val j.val * φ i.val * φ j.val) =
      (∑ i : In A, ∑ j : Out A, J i.val j.val * φ j.val * φ i.val) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1,h2]
  ring

theorem factor (sym : ∀ i j, J i j = J j i) (φ : I → ℝ) :
    weight J h r l φ =
      inside A J h r l (right A φ) (left A φ) * outside A J h r l (right A φ) := by
  unfold inside outside weight
  rw [← Real.exp_add]
  congr 1
  have eq (i : In A) :
      source A J h (right A φ) i * φ i.val - r i.val / 2 * φ i.val ^ 2 - l i.val * φ i.val ^ 4 =
        (h i.val * φ i.val - r i.val / 2 * φ i.val ^ 2 - l i.val * φ i.val ^ 4) +
          (∑ j : Out A, J i.val j.val * φ j.val) * φ i.val := by
    unfold source right; ring
  unfold logWeight
  rw [split_pair A J sym, ← Fintype.sum_subtype_add_sum_subtype A
    (fun i => h i * φ i - r i / 2 * φ i ^ 2 - l i * φ i ^ 4)]
  simp only [left, Jl, Jr, eq, Finset.sum_add_distrib]
  unfold right
  ring

theorem factor_join (sym : ∀ i j, J i j = J j i) (x : In A → ℝ) (y : Out A → ℝ) :
    weight J h r l (join A x y) = inside A J h r l y x * outside A J h r l y := by
  rw [factor A J h r l sym, (projections A x y).1, (projections A x y).2]

theorem preserving :
    MeasurePreserving (split A).symm (volume.prod volume) volume :=
  MeasurePreserving.symm (split A)
    (volume_preserving_piEquivPiSubtypeProd (fun _ => ℝ) A)

theorem fubini (f : (I → ℝ) → ℝ) (hf : Integrable f) :
    (∫ φ, f φ) = ∫ y, ∫ x, f (join A x y) := by
  rw [← (preserving A).integral_comp' f]
  exact integral_prod_symm _ ((preserving A).integrable_comp_of_integrable hf)

end Split
end

section
namespace Split
open LatticeGibbs.Quartic

variable {I : Type} [Fintype I] (A : I → Prop) [DecidablePred A]
variable (J : I → I → ℝ) (h r l : I → ℝ)

def law (y : Out A → ℝ) :=
  gibbsMeasure (Jl A J) (source A J h y) (left A r) (left A l)

def kernel (F : (I → ℝ) → ℝ) (y : Out A → ℝ) :=
  ∫ x, F (join A x y) ∂law A J h r l y

def marginal (y : Out A → ℝ) :=
  (∫ x, inside A J h r l y x) * outside A J h r l y / partitionFn J h r l

theorem marginal_pos (hl : ∀ i, 0 < l i) (y : Out A → ℝ) :
    0 < marginal A J h r l y :=
  div_pos (mul_pos (partitionFn_pos (Jl A J) (source A J h y) (left A r) (left A l)
    (fun i => hl i.val)) (weight_pos _ _ _ _ _)) (partitionFn_pos J h r l hl)

theorem integration (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i)
    (F : (I → ℝ) → ℝ) (hi : Integrable (fun φ => weight J h r l φ * F φ)) :
    (∫ φ, F φ ∂gibbsMeasure J h r l) =
      ∫ y, marginal A J h r l y * kernel A J h r l F y := by
  rw [integral_gibbsMeasure J h r l hl, gibbsMean, fubini A _ hi, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hp := partitionFn_pos (Jl A J) (source A J h y) (left A r) (left A l)
    (fun i => hl i.val)
  have he (x : In A → ℝ) : weight J h r l (join A x y) * F (join A x y) =
      outside A J h r l y * (inside A J h r l y x * F (join A x y)) := by
    rw [factor_join A J h r l sym]; ring
  simp_rw [he]
  rw [integral_const_mul, marginal, kernel, law,
    integral_gibbsMeasure _ _ _ (left A l) (fun i => hl i.val), gibbsMean]
  let Z := partitionFn (Jl A J) (source A J h y) (left A r) (left A l)
  let V := ∫ x, inside A J h r l y x * F (join A x y)
  change (outside A J h r l y * V) / _ = Z * outside A J h r l y / _ * (V / Z)
  have hz : 0 < Z := hp
  rw [show Z * outside A J h r l y / partitionFn J h r l * (V / Z) =
    (Z * (V / Z)) * outside A J h r l y / partitionFn J h r l by ring,
    mul_div_cancel₀ _ hz.ne', mul_comm V]

theorem bounded_weight (hl : ∀ i, 0 < l i) {F : (I → ℝ) → ℝ}
    (hf : Measurable F) {M : ℝ} (hb : ∀ φ, |F φ| ≤ M) :
    Integrable (fun φ => weight J h r l φ * F φ) := by
  have h' := (integrable_weight J h r l hl).bdd_mul hf.aestronglyMeasurable
    (c := M) (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)
  simpa only [mul_comm] using h'

theorem disintegrate (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i)
    {F : (I → ℝ) → ℝ} {H : (Out A → ℝ) → ℝ}
    (hf : Measurable F) (hh : Measurable H) {M B : ℝ}
    (hb : ∀ φ, |F φ| ≤ M) (hu : ∀ y, |H y| ≤ B) :
    (∫ φ, F φ * H (right A φ) ∂gibbsMeasure J h r l) =
      ∫ y, marginal A J h r l y * (kernel A J h r l F y * H y) := by
  have hmr : Measurable (right A) := Measurable.of_eval fun i => measurable_pi_apply i.val
  rw [integration A J h r l sym hl (fun φ => F φ * H (right A φ)) (bounded_weight _ _ _ _ hl
    (F := fun φ => F φ * H (right A φ)) (hf.mul (hh.comp hmr))
    (M := M*B) (fun φ => by
      rw [abs_mul]
      exact mul_le_mul (hb _) (hu _) (abs_nonneg _) ((abs_nonneg _).trans (hb φ))))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  unfold kernel
  simp_rw [(projections A _ y).2]
  rw [integral_mul_const]

theorem total_mass (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i) :
    (∫ y, marginal A J h r l y) = 1 := by
  have hP := isProbabilityMeasure_gibbsMeasure J h r l hl
  have h1 (y) : kernel A J h r l (fun _ => 1) y = 1 := by
    have hp : IsProbabilityMeasure (law A J h r l y) :=
      isProbabilityMeasure_gibbsMeasure _ _ _ _ (fun i => hl i.val)
    simp [kernel]
  have ht := integration A J h r l sym hl (fun _ => 1)
    (by simpa only [mul_one] using integrable_weight J h r l hl)
  simpa only [h1, mul_one, integral_const, probReal_univ, one_smul] using ht.symm

end Split
end

section
open LatticeGibbs.Quartic
namespace Split
variable {I : Type} [Fintype I] (A : I → Prop) [DecidablePred A]
variable (J : I → I → ℝ) (h r l : I → ℝ)

omit [Fintype I] [DecidablePred A] in
theorem left_measurable : Measurable (left A) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

omit [Fintype I] [DecidablePred A] in
theorem right_measurable : Measurable (right A) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

theorem kernel_measurable (hl : ∀ i, 0 < l i) {F : (I → ℝ) → ℝ} (hf : Measurable F) :
    Measurable (kernel A J h r l F) := by
  have hw : Continuous (Function.uncurry (inside A J h r l)) := by
    unfold Function.uncurry inside weight logWeight source
    fun_prop
  have hn : Measurable (fun y => ∫ x, inside A J h r l y x * F (join A x y)) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    exact hw.measurable.mul (hf.comp ((split A).symm.measurable.comp measurable_swap))
  have hd : Measurable (fun y => ∫ x, inside A J h r l y x) :=
    hw.stronglyMeasurable.integral_prod_right.measurable
  have eq (y) : kernel A J h r l F y =
      (∫ x, inside A J h r l y x * F (join A x y)) / ∫ x, inside A J h r l y x := by
    rw [kernel, law, integral_gibbsMeasure _ _ _ (left A l) (fun i => hl i.val)]
    rfl
  simp_rw [funext eq]
  exact hn.div hd

theorem law_prob (hl : ∀ i, 0 < l i) (y : Out A → ℝ) :
    IsProbabilityMeasure (law A J h r l y) :=
  isProbabilityMeasure_gibbsMeasure _ _ _ _ (fun i => hl i.val)

theorem kernel_bound (hl : ∀ i, 0 < l i) {F : (I → ℝ) → ℝ}
    {M : ℝ} (hb : ∀ φ, |F φ| ≤ M) (y : Out A → ℝ) :
    |kernel A J h r l F y| ≤ M := by
  have := law_prob A J h r l hl y
  simpa only [kernel, Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := law A J h r l y)
      (f := fun x => F (join A x y)) (C := M) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hb _))

theorem kernel_right (hl : ∀ i, 0 < l i) (H : (Out A → ℝ) → ℝ) (y : Out A → ℝ) :
    kernel A J h r l (H ∘ right A) y = H y := by
  have := law_prob A J h r l hl y
  simp only [kernel, Function.comp_apply, (projections A _ y).2, integral_const,
    probReal_univ, one_smul]

/-- Resampling an arbitrary block preserves the full law; no
restriction to cylinder events of positive exterior probability. -/
theorem resample (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i)
    {F : (I → ℝ) → ℝ} (hf : Measurable F) {M : ℝ} (hb : ∀ φ, |F φ| ≤ M) :
    (∫ φ, F φ ∂gibbsMeasure J h r l) =
      ∫ φ, kernel A J h r l F (right A φ) ∂gibbsMeasure J h r l := by
  let H := kernel A J h r l F
  have hh := kernel_measurable A J h r l hl hf
  have hu := kernel_bound A J h r l hl hb
  change _ = ∫ φ, (H ∘ right A) φ ∂gibbsMeasure J h r l
  rw [integration A J h r l sym hl F (bounded_weight _ _ _ _ hl hf hb),
    integration A J h r l sym hl (H ∘ right A)
      (bounded_weight _ _ _ _ hl (hh.comp (right_measurable A)) (M := M) (fun _ => hu _))]
  exact integral_congr_ae (ae_of_all _ fun y =>
    congrArg (marginal A J h r l y * ·) (kernel_right A J h r l hl H y).symm)

theorem block_conditional (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i)
    {F : (I → ℝ) → ℝ} (hf : Measurable F) {M : ℝ} (hb : ∀ φ, |F φ| ≤ M)
    {H : (Out A → ℝ) → ℝ} (hh : Measurable H) {B : ℝ} (hu : ∀ y, |H y| ≤ B) :
    (∫ φ, F φ * H (right A φ) ∂gibbsMeasure J h r l) =
      ∫ φ, kernel A J h r l F (right A φ) * H (right A φ) ∂gibbsMeasure J h r l := by
  have hm : Measurable (fun φ => F φ * H (right A φ)) :=
    hf.mul (hh.comp (right_measurable A))
  have hx (φ) : |F φ * H (right A φ)| ≤ M*B := by
    rw [abs_mul]
    exact mul_le_mul (hb _) (hu _) (abs_nonneg _) ((abs_nonneg _).trans (hb φ))
  rw [resample A J h r l sym hl hm hx]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  unfold kernel
  simp_rw [(projections A _ _).2]
  rw [integral_mul_const]

end Split
end

section
namespace Split
open LatticeGibbs.Quartic
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω]

def normalized (μ : Measure Ω) (S : Set Ω) := (μ S)⁻¹ • μ.restrict S

theorem normalized_prob (μ : Measure Ω) [IsFiniteMeasure μ] {S : Set Ω}
    (h : 0 < μ S) : IsProbabilityMeasure (normalized μ S) := by
  constructor
  rw [normalized, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel h.ne' (measure_ne_top _ _)

theorem normalized_integral (μ : Measure Ω) (S : Set Ω) (f : Ω → ℝ) :
    (∫ x, f x ∂normalized μ S) = (∫ x in S, f x ∂μ) / μ.real S := by
  rw [normalized, integral_smul_measure, measureReal_def, ENNReal.toReal_inv,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

variable {I : Type} [Fintype I] (A : I → Prop) [DecidablePred A]
variable (J : I → I → ℝ) (h r l : I → ℝ)
variable {S : Set (In A → ℝ)} {T : Set (Out A → ℝ)}

def joint (S : Set (In A → ℝ)) (T : Set (Out A → ℝ)) :=
  {φ | left A φ ∈ S ∧ right A φ ∈ T}

omit [Fintype I] [DecidablePred A] in
theorem joint_measurable (hs : MeasurableSet S) (ht : MeasurableSet T) :
    MeasurableSet (joint A S T) :=
  ((left_measurable A) hs).inter ((right_measurable A) ht)

def conditional (S : Set (In A → ℝ)) (F : (I → ℝ) → ℝ) (y : Out A → ℝ) :=
  ∫ x, F (join A x y) ∂normalized (law A J h r l y) S

theorem conditional_measurable (hl : ∀ i, 0 < l i) (hs : MeasurableSet S)
    {F : (I → ℝ) → ℝ} (hf : Measurable F) :
    Measurable (conditional A J h r l S F) := by
  let E := left A ⁻¹' S
  have he : MeasurableSet E := left_measurable A hs
  have eq : conditional A J h r l S F =
      kernel A J h r l (E.indicator F) / kernel A J h r l (E.indicator (fun _ => 1)) := by
    ext y
    have hx (G : (I → ℝ) → ℝ) : kernel A J h r l (E.indicator G) y =
        ∫ x in S, G (join A x y) ∂law A J h r l y := by
      rw [kernel, ← integral_indicator hs]
      exact integral_congr_ae (ae_of_all _ fun x => by
        by_cases h : x ∈ S <;> simp [E, Set.indicator, (projections A x y).1, h])
    rw [conditional, normalized_integral, Pi.div_apply, hx, hx, setIntegral_const, smul_eq_mul, mul_one]
  rw [eq]
  exact (kernel_measurable A J h r l hl (hf.indicator he)).div
    (kernel_measurable A J h r l hl (measurable_const.indicator he))

theorem conditional_bound (hl : ∀ i, 0 < l i)
    (hp : ∀ y, 0 < law A J h r l y S) {F : (I → ℝ) → ℝ}
    {M : ℝ} (hb : ∀ φ, |F φ| ≤ M) (y : Out A → ℝ) :
    |conditional A J h r l S F y| ≤ M := by
  have := law_prob A J h r l hl y
  have := normalized_prob _ (hp y)
  simpa only [conditional, Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := normalized (law A J h r l y) S)
      (f := fun x => F (join A x y)) (C := M) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hb _))

/-- A product restriction does not introduce an extra interaction across
the interface. The inner normalizer depends on the exterior value only. -/
theorem factor_restricted (hl : ∀ i, 0 < l i) (hs : MeasurableSet S)
    (hp : ∀ y, 0 < law A J h r l y S)
    (F : (I → ℝ) → ℝ) (y : Out A → ℝ) :
    kernel A J h r l ((joint A S T).indicator F) y =
    kernel A J h r l ((joint A S T).indicator
      (conditional A J h r l S F ∘ right A)) y := by
  have := law_prob A J h r l hl y
  by_cases hy : y ∈ T
  · have he (G : (I → ℝ) → ℝ) : kernel A J h r l ((joint A S T).indicator G) y =
        ∫ x in S, G (join A x y) ∂law A J h r l y := by
      rw [kernel, ← integral_indicator hs]
      exact integral_congr_ae (ae_of_all _ fun x => by
        by_cases h : x ∈ S <;>
          simp [Set.indicator, joint, (projections A x y).1, (projections A x y).2, h, hy])
    rw [he, he]
    simp_rw [Function.comp_apply, (projections A _ y).2]
    rw [setIntegral_const, smul_eq_mul, conditional, normalized_integral, mul_div_cancel₀]
    exact (ENNReal.toReal_pos (hp y).ne' (measure_ne_top _ _)).ne'
  · simp [kernel, Set.indicator, joint, (projections A _ y).2, hy]

theorem cut_resample (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i)
    (hs : MeasurableSet S) (ht : MeasurableSet T) (hp : ∀ y, 0 < law A J h r l y S)
    {F : (I → ℝ) → ℝ} (hf : Measurable F) {M : ℝ} (hb : ∀ φ, |F φ| ≤ M) :
    let ν := normalized (gibbsMeasure J h r l) (joint A S T)
    (∫ φ, F φ ∂ν) = ∫ φ, conditional A J h r l S F (right A φ) ∂ν := by
  let G := conditional A J h r l S F ∘ right A
  have hg : Measurable G := (conditional_measurable A J h r l hl hs hf).comp (right_measurable A)
  let E := joint A S T
  have he := joint_measurable A hs ht
  have hM := (abs_nonneg _).trans (hb 0)
  have aux (u : (I → ℝ) → ℝ) (hu : ∀ x, |u x| ≤ M) (x) : |E.indicator u x| ≤ M := by
    by_cases hx : x ∈ E
    · simpa [hx] using hu x
    · simpa [hx] using hM
  dsimp only
  rw [normalized_integral, normalized_integral, ← integral_indicator he, ← integral_indicator he]
  congr 1
  conv_rhs => change ∫ φ, (joint A S T).indicator G φ ∂gibbsMeasure J h r l
  rw [resample A J h r l sym hl (hf.indicator he) (aux F hb),
    resample A J h r l sym hl (hg.indicator he)
      (aux G (fun x => conditional_bound A J h r l hl hp hb _))]
  exact integral_congr_ae (ae_of_all _ fun φ => factor_restricted A J h r l hl hs hp F (right A φ))

end Split
end

section
namespace Reindex
open LatticeGibbs.Quartic
variable {I V : Type} [Fintype I] [Fintype V]

/-- An equivalence on sites transports the product volume and every
Gibbs expectation, including for different site types. -/
theorem integral (e : I ≃ V) {J : I → I → ℝ} {K : V → V → ℝ}
    {h r l : I → ℝ} {g s m : V → ℝ}
    (hb : ∀ i j, K (e i) (e j) = J i j) (hh : ∀ i, g (e i) = h i)
    (hr : ∀ i, s (e i) = r i) (hl : ∀ i, m (e i) = l i) (hp : ∀ i, 0 < l i)
    (F : (V → ℝ) → ℝ) :
    (∫ y, F y ∂gibbsMeasure K g s m) =
      ∫ x, F (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) ∂gibbsMeasure J h r l := by
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hT : MeasurePreserving T volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e
  have ht (x : I → ℝ) (i) : T x (e i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e x i
  have hw (x) : weight K g s m (T x) = weight J h r l x := by
    unfold weight logWeight
    rw [← e.sum_comp (fun v => g v * T x v - s v / 2 * T x v ^ 2 - m v * T x v ^ 4),
      ← e.sum_comp (fun v => ∑ w, K v w * T x v * T x w)]
    simp only [hh,hr,hl,ht]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.sum_comp (fun w => K (e i) w * x i * T x w)]
    simp only [hb,ht]
  have hm : ∀ v, 0 < m v := by
    intro v
    obtain ⟨i,rfl⟩ := e.surjective v
    rw [hl]; exact hp i
  rw [integral_gibbsMeasure _ _ _ _ hm, integral_gibbsMeasure _ _ _ _ hp]
  unfold gibbsMean partitionFn
  rw [← hT.integral_comp' (fun y => weight K g s m y * F y),
    ← hT.integral_comp' (weight K g s m)]
  simp only [hw]
  rfl

theorem cut (e : I ≃ V) {J : I → I → ℝ} {K : V → V → ℝ}
    {h r l : I → ℝ} {g s m : V → ℝ}
    (hb : ∀ i j, K (e i) (e j) = J i j) (hh : ∀ i, g (e i) = h i)
    (hr : ∀ i, s (e i) = r i) (hl : ∀ i, m (e i) = l i) (hp : ∀ i, 0 < l i)
    {S : Set (I → ℝ)} {U : Set (V → ℝ)} (hs : MeasurableSet S) (hu : MeasurableSet U)
    (hc : ∀ x, MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x ∈ U ↔ x ∈ S)
    {F : (V → ℝ) → ℝ} {G : (I → ℝ) → ℝ}
    (he : ∀ x, F (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) = G x) :
    (∫ y, F y ∂Split.normalized (gibbsMeasure K g s m) U) =
      ∫ x, G x ∂Split.normalized (gibbsMeasure J h r l) S := by
  have aux {P : (V → ℝ) → ℝ} {Q : (I → ℝ) → ℝ}
      (eq : ∀ x, P (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) = Q x) :
      (∫ y in U, P y ∂gibbsMeasure K g s m) = ∫ x in S, Q x ∂gibbsMeasure J h r l := by
    rw [← integral_indicator hu, ← integral_indicator hs, integral e hb hh hr hl hp]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [Set.indicator, hc, eq])
  have hm := aux (P := fun _ => 1) (Q := fun _ => 1) (fun _ => rfl)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hm
  rw [Split.normalized_integral, Split.normalized_integral, aux he, hm]

end Reindex
end

section
namespace MixIntegral

open LatticeGibbs.Quartic

variable (p : Parameters) (n : ℕ) (B : Finset Site)

/-- The expectation of a fixed measurable function depends measurably on the pins. -/
theorem mean_measurable {G : (↥B → ℝ) → ℝ} (hg : Measurable G) :
    Measurable (fun η : Pins B => ∫ φ, G φ ∂(pinned p n B η).toMeasure) := by
  let w : Pins B → (↥B → ℝ) → ℝ := fun η =>
    weight (interaction n (fun x y : ↥B => adj x.val y.val))
      (fun x => mesh n ^ 3 * p.field +
        ∑ y : ↥(exteriorSites B), interaction n adj x.val y.val * η y)
      (fun _ => diagonal p n) (fun _ => p.coupling * mesh n ^ 3)
  have hw : Continuous (Function.uncurry w) := by
    unfold w Function.uncurry weight logWeight
    fun_prop
  have hn : Measurable (fun η => ∫ φ, w η φ * G φ) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    exact hw.measurable.mul (hg.comp measurable_snd)
  have hd : Measurable (fun η => ∫ φ, w η φ) :=
    hw.stronglyMeasurable.integral_prod_right.measurable
  have eq (η : Pins B) : (∫ φ, G φ ∂(pinned p n B η).toMeasure) =
      (∫ φ, w η φ * G φ) / ∫ φ, w η φ :=
    integral_gibbsMeasure _ _ _ _
      (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) G
  rw [funext eq]
  exact hn.div hd

/-- The pinned laws form a measurable family of measures. -/
theorem pinned_measurable :
    Measurable (fun η : Pins B => (pinned p n B η).toMeasure) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have eq (η : Pins B) : (pinned p n B η).toMeasure A =
      ENNReal.ofReal (∫ φ, A.indicator 1 φ ∂(pinned p n B η).toMeasure) := by
    rw [integral_indicator_one hA, ofReal_measureReal]
  rw [funext eq]
  exact (mean_measurable p n B (measurable_one.indicator hA)).ennreal_ofReal

/-- The identity for events defining a mixture extends to measurable functions
with values in the unit interval. -/
theorem average {p : Parameters} {n : ℕ} {B : Finset Site} {P : State}
    (h : Mixture p n B P) {F : Field → ℝ} (hf : Measurable F)
    (hb : ∀ X, F X ∈ Set.Icc 0 1) :
    ∃ ν : ProbabilityMeasure (Pins B), (∀ᵐ η ∂ν.toMeasure, admissible n η) ∧
      Integrable (fun η => ∫ φ, F (boxField n B φ) ∂(pinned p n B η).toMeasure)
        ν.toMeasure ∧
      (∫ X, F X ∂P.toMeasure) =
        ∫ η, ∫ φ, F (boxField n B φ) ∂(pinned p n B η).toMeasure ∂ν.toMeasure := by
  obtain ⟨ν, ha, hm⟩ := h
  have hbox := measurable_boxField n B
  have hg : Measurable (fun φ => F (boxField n B φ)) := hf.comp hbox
  have hv := mean_measurable p n B hg
  have h0 (η : Pins B) : 0 ≤ ∫ φ, F (boxField n B φ) ∂(pinned p n B η).toMeasure :=
    integral_nonneg fun φ => (hb _).1
  have h1 (η : Pins B) : ‖∫ φ, F (boxField n B φ) ∂(pinned p n B η).toMeasure‖ ≤ 1 := by
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (pinned p n B η).toMeasure)
        (f := fun φ => F (boxField n B φ)) (C := 1) (ae_of_all _ fun φ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]; exact (hb _).2))
  refine ⟨ν, ha, Integrable.of_bound hv.aestronglyMeasurable 1 (ae_of_all _ h1), ?_⟩
  let κ : Pins B → Measure Field := fun η => (pinned p n B η).toMeasure.map (boxField n B)
  have hκ : Measurable κ := (Measure.measurable_map _ hbox).comp (pinned_measurable p n B)
  have hP : P.toMeasure = ν.toMeasure.bind κ := by
    ext A hA
    rw [Measure.bind_apply hA hκ.aemeasurable, hm A hA]
    exact lintegral_congr fun η => (Measure.map_apply hbox hA).symm
  have inner (η : Pins B) : (∫⁻ X, ENNReal.ofReal (F X) ∂κ η) =
      ENNReal.ofReal (∫ φ, F (boxField n B φ) ∂(pinned p n B η).toMeasure) := by
    rw [lintegral_map hf.ennreal_ofReal hbox]
    refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun φ => (hb _).1)).symm
    refine Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun φ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]
    exact (hb _).2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun X => (hb X).1)
      hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hv.aestronglyMeasurable,
    hP, Measure.lintegral_bind hκ.aemeasurable hf.ennreal_ofReal.aemeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr inner)

end MixIntegral
end

end Ordered.Surface
end
