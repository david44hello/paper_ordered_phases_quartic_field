-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PairEntropy
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop

/-! The Markov comparison in Section 24. Integrate the one-step densities
backwards. Rows on a zero marginal can be taken to vanish. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace Ordered.Markov
open PairEntropy

section Product
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
  [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Refreshing one independent coordinate leaves the product unchanged. -/
theorem refresh (i : ι) :
    MeasurePreserving (fun p : (∀ j, X j) × X i => update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update', (Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply measurable_update' (.univ_pi hs)]
  have h : (fun p : (∀ j, X j) × X i => update p.1 i p.2) ⁻¹' (univ.pi s) =
      univ.pi (update s i univ) ×ˢ s i := by
    ext p
    simp only [mem_preimage,mem_prod,mem_univ_pi]
    constructor
    · intro h
      refine ⟨fun j => ?_,by simpa using h i⟩
      by_cases he : j = i
      · subst j; simp
      · simpa only [update_of_ne he] using h j
    · rintro ⟨h,k⟩ j
      by_cases he : j = i
      · subst j; simpa using k
      · simpa only [update_of_ne he] using h j
  rw [h,Measure.prod_prod,Measure.pi_pi]
  let f := fun j => μ j (s j)
  let g := fun j => μ j (update s i univ j)
  rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i),
    ← Finset.prod_erase_mul Finset.univ g (Finset.mem_univ i)]
  have e : ∏ j ∈ Finset.univ.erase i, g j = ∏ j ∈ Finset.univ.erase i, f j :=
    Finset.prod_congr rfl fun j hj => by simp [g,f,update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e,show g i = 1 by simp [g],mul_one]

end Product

variable {n : ℕ} {X : Fin (n+1) → Type} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

abbrev Path (X : Fin (n+1) → Type) := ∀ j, X j
abbrev Step (X : Fin (n+1) → Type) := ∀ i : Fin n, X i.castSucc → X i.succ → ℝ≥0∞

def initialWeight (u : X 0 → ℝ≥0∞) (w : Step X) (k : ℕ) (ω : Path X) :=
  u (ω 0) * ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i (ω i.castSucc) (ω i.succ)

variable {u : X 0 → ℝ≥0∞} {w : Step X}

theorem initialWeight_measurable (hu : Measurable u)
    (hw : ∀ i, Measurable (uncurry (w i))) (k : ℕ) : Measurable (initialWeight u w k) := by
  unfold initialWeight
  refine (hu.comp (measurable_pi_apply _)).mul (Finset.measurable_fun_prod _ fun i _ => ?_)
  exact (hw i).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

omit [∀ i, MeasurableSpace (X i)] in
theorem initialWeight_update (u : X 0 → ℝ≥0∞) (w : Step X)
    (ω : Path X) (i : Fin n) (x : X i.succ) :
    initialWeight u w i.val (update ω i.succ x) = initialWeight u w i.val ω := by
  unfold initialWeight
  rw [update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have h := (Finset.mem_filter.mp hj).2
  rw [update_of_ne (show j.castSucc ≠ i.succ by intro e; have h' := congrArg Fin.val e; simp at h'; omega),
    update_of_ne (show j.succ ≠ i.succ by simpa using (show j ≠ i from (show j < i from h).ne))]

omit [∀ i, MeasurableSpace (X i)] in
theorem initialWeight_succ (u : X 0 → ℝ≥0∞) (w : Step X) (ω : Path X) (i : Fin n) :
    initialWeight u w (i.val+1) ω = initialWeight u w i.val ω * w i (ω i.castSucc) (ω i.succ) := by
  have he : Finset.univ.filter (fun j : Fin n => j.val < i.val+1) =
      insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    omega
  rw [initialWeight, he, Finset.prod_insert (by simp),initialWeight]
  ac_rfl

theorem step_le (hu : Measurable u) (hw : ∀ i, Measurable (uncurry (w i))) (i : Fin n)
    (hl : ∀ᵐ x ∂μ i.castSucc, (∫⁻ y, w i x y ∂μ i.succ) ≤ 1) :
    (∫⁻ ω, initialWeight u w (i.val+1) ω ∂Measure.pi μ) ≤
      ∫⁻ ω, initialWeight u w i.val ω ∂Measure.pi μ := by
  have ht := refresh μ i.succ
  have he := lintegral_map (μ := (Measure.pi μ).prod (μ i.succ))
    (initialWeight_measurable hu hw (i.val+1)) ht.measurable
  rw [ht.map_eq] at he
  rw [he,lintegral_prod (fun a : Path X × X i.succ =>
    initialWeight u w (i.val+1) (update a.1 i.succ a.2))
      ((initialWeight_measurable hu hw _).comp ht.measurable).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [(measurePreserving_eval μ i.castSucc).quasiMeasurePreserving.ae hl] with ω hω
  simp_rw [initialWeight_succ, initialWeight_update, update_self,
    update_of_ne (show i.castSucc ≠ i.succ by intro e; have h' := congrArg Fin.val e; simp at h')]
  have mh : Measurable (w i (ω i.castSucc)) := (hw i).comp measurable_prodMk_left
  rw [lintegral_const_mul _ mh]
  exact (mul_le_mul_right hω _).trans_eq (mul_one _)

theorem markov_le (hu : Measurable u) (hw : ∀ i, Measurable (uncurry (w i)))
    (h₀ : (∫⁻ x, u x ∂μ 0) ≤ 1)
    (hl : ∀ i, ∀ᵐ x ∂μ i.castSucc, (∫⁻ y, w i x y ∂μ i.succ) ≤ 1) :
    (∫⁻ ω, u (ω 0) * ∏ i, w i (ω i.castSucc) (ω i.succ) ∂Measure.pi μ) ≤ 1 := by
  have aux (k : ℕ) (hk : k ≤ n) : (∫⁻ ω, initialWeight u w k ω ∂Measure.pi μ) ≤ 1 := by
    induction k with
    | zero =>
      have h := measurePreserving_eval μ 0
      have he := lintegral_map (μ := Measure.pi μ) hu h.measurable
      rw [h.map_eq] at he
      simpa [initialWeight,Function.eval] using he.symm.trans_le h₀
    | succ k ih =>
      exact (step_le μ hu hw ⟨k,hk⟩ (hl _)).trans (ih (by omega))
  simpa [initialWeight] using aux n le_rfl

end Ordered.Markov
end
