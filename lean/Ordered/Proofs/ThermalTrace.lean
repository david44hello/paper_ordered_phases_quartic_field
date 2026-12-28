-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalTraceInformation
public import Ordered.Proofs.ThermalTraceStrips
public import Mathlib.Probability.Kernel.CondDistrib
public import Ordered.Proofs.ThermalDiscrete
public import Ordered.Proofs.ThermalTraceBounds

/-! Sections 4 and 8. The two trace inputs for Thermal.Discrete.

`htrace_phys` holds for every graph datum. The reference upper bound
`htrace_ref_actual` uses the relative entropy of the two antipodal slices
of the normalized Gibbs measure. The remaining covariance comparison
uses the two interior layers in `GraphData.I_YZ_v`. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalTrace
open Thermal FiniteParts ProbabilityTheory

variable {I : Type} [Fintype I] [DecidableEq I] {N m : ℕ} [NeZero N]
    {ε b : ℝ} {w lam : I → ℝ} {L : I → I → ℝ}
    (a : TimeAction N ε w lam L) (d r : I → ℝ) (s : ℝ)

/-- The normalized law uses exactly the finite graph partition function. -/
def probability : ProbabilityMeasure (ZMod N × I → ℝ) :=
  ⟨(ENNReal.ofReal (a.Z d r s))⁻¹ • gibbs a d r s,by
    constructor
    rw [smul_apply,gibbs_mass,smul_eq_mul,mul_comm,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (a.pos d r s)).ne' ENNReal.ofReal_ne_top]⟩

/-- Physical endpoint observation at time zero and the given time step. -/
def observed (k : ℕ) : ProbabilityMeasure (Pair I) :=
  ⟨(probability a d r s).toMeasure.map (endpoints k),
    (Measure.isProbabilityMeasure_map_iff (endpoints_meas k).aemeasurable).mpr inferInstance⟩

theorem observed_eq (hN : N = (m+1)+(m+1)) :
    (observed a d r s (m+1)).toMeasure = ((ofTime a d r s).pairLaw m).toMeasure := by
  change ((ENNReal.ofReal (a.Z d r s))⁻¹ • gibbs a d r s).map (endpoints (m+1)) = _
  rw [Measure.map_smul _ (endpoints_meas _).aemeasurable,endpoint_law a d r s hN,
    trace_eq a d r s hN, Action.pairLaw_eq]

/-- Same indexing as the spatial strip in `GraphData`. -/
theorem observed_even {M : ℕ} (hM : 0 < M) (hN : N = 2*M) :
    (observed a d r s M).toMeasure = ((ofTime a d r s).pairLaw (M-1)).toMeasure := by
  have h := observed_eq a d r s (m := M-1) (by omega)
  rwa [Nat.sub_add_cancel hM] at h

/-- The one-period and two-period partition functions with exactly
`M-1` open time layers per strip. -/
theorem traces [NeZero (2*N)] (a' : TimeAction (2*N) ε w lam L)
    {M : ℕ} (hM : 0 < M) (hN : N = 2*M) :
    let D := ofTime a d r s
    a.Z d r s = (∫ q : Pair I, D.B (M-1) q.1 q.2 ^ 2) ∧
    a'.Z d r s = ∫ q : Pair I, (∫ t, D.B (M-1) q.1 t * D.B (M-1) t q.2)^2 :=
  ⟨trace_eq a d r s (m := M-1) (by omega),
    double_trace_eq a d r s a' (m := M-1) (by omega)⟩

/-- The normalized finite graph disintegrates into the actual pair law
and the two bridges, with the endpoints exchanged on the return arc. -/
theorem disintegrate (hN : N = (m+1)+(m+1)) :
    (probability a d r s).toMeasure.map (split m) =
      (observed a d r s (m+1)).toMeasure ⊗ₘ (ofTime a d r s).strips m := by
  change ((ENNReal.ofReal (a.Z d r s))⁻¹ • gibbs a d r s).map (split m) = _
  rw [Measure.map_smul _ (split_volume hN).measurable.aemeasurable,
    split_law a d r s hN,observed_eq a d r s hN,Action.pairLaw_eq,
    trace_eq a d r s hN,Measure.compProd_smul_left]

local instance interiorBorel : StandardBorelSpace (Interiors I m) := by
  have : StandardBorelSpace (I → ℝ) :=
    StandardBorelSpace.pi_countable (α := fun _ : I => ℝ)
  have : StandardBorelSpace (Fin m → I → ℝ) :=
    StandardBorelSpace.pi_countable (α := fun _ : Fin m => I → ℝ)
  exact StandardBorelSpace.prod

theorem conditional_strips (hN : N = (m+1)+(m+1)) :
    condDistrib (Prod.snd ∘ split m : (ZMod N × I → ℝ) → Interiors I m)
      (endpoints (m+1)) (probability a d r s).toMeasure
      =ᵐ[(observed a d r s (m+1)).toMeasure] (ofTime a d r s).strips m :=
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (endpoints_meas _)
    (measurable_snd.comp (split_volume hN).measurable) (disintegrate a d r s hN)

/-- Full finite-graph endpoint result, with the exact mutual information
of the joint law against the product of its own marginals. -/
theorem bounds [NeZero (2*N)] (a' : TimeAction (2*N) ε w lam L)
    {M : ℕ} (hM : 0 < M) (hN : N = 2 * M) :
    information (observed a d r s M).toMeasure ≠ ∞ ∧
    0 ≤ 2 * Real.log (a.Z d r s) - Real.log (a'.Z d r s) ∧
    2 * Real.log (a.Z d r s) - Real.log (a'.Z d r s) ≤
      2 * (information (observed a d r s M).toMeasure).toReal := by
  obtain _ | k := M
  · omega
  have hn : N = (k+1)+(k+1) := by omega
  rw [observed_eq a d r s hn]
  have hi := (ofTime a d r s).information_eq k
  rw [hi.2]
  exact ⟨hi.1,finite_bounds a a' d r s hn⟩

variable [NeZero (2*N)] {c : Uniform} (u : GraphData N ε b w c)

def reference := observed u.first u.start u.r 0 u.M

def sliceInfo := (information (reference u).toMeasure).toReal

theorem reference_finite : information (reference u).toMeasure ≠ ∞ :=
  (bounds u.first u.start u.r 0 u.second (by have := u.hM; omega) u.even).1

theorem htrace_phys : 0 ≤ 2 * Real.log (u.Z_b 1) - Real.log (u.Z_2b 1) :=
  (bounds u.first u.start u.r 1 u.second (by have := u.hM; omega) u.even).2.1

theorem htrace_ref_actual : 2 * Real.log (u.Z_b 0) - Real.log (u.Z_2b 0) ≤ 2 * sliceInfo u :=
  (bounds u.first u.start u.r 0 u.second (by have := u.hM; omega) u.even).2.2

/-- Integral form of the same information, usable in the strip estimate. -/
theorem sliceInfo_eq :
    sliceInfo u = (ofTime u.first u.start u.r 0).info (u.M-1) := by
  unfold sliceInfo reference
  rw [observed_even u.first u.start u.r 0 (by have := u.hM; omega) u.even]
  exact ((ofTime u.first u.start u.r 0).information_eq _).2

theorem htrace_ref (hI : sliceInfo u ≤ u.I_YZ_v) :
    2 * Real.log (u.Z_b 0) - Real.log (u.Z_2b 0) ≤ 2 * u.I_YZ_v :=
  (htrace_ref_actual u).trans (mul_le_mul_of_nonneg_left hI zero_le_two)

theorem htrace_ref_integral
    (hI : (ofTime u.first u.start u.r 0).info (u.M-1) ≤ u.I_YZ_v) :
    2 * Real.log (u.Z_b 0) - Real.log (u.Z_2b 0) ≤ 2 * u.I_YZ_v :=
  htrace_ref u ((sliceInfo_eq u).trans_le hI)

/-- Discharge both trace fields. The two field comparisons and the
separate identification or bound for the supplied information remain. -/
def discrete (hI : sliceInfo u ≤ u.I_YZ_v)
    (h₁ : ∀ s ∈ Set.Ioo (0:ℝ) 1, u.rangeAt (TimeWalk.heat (N := N) ε) s →
      u.compareAt (TimeWalk.heat (N := N) ε) (u.Γ_b_vp_fam 1) (u.G_b s))
    (h₂ : ∀ s ∈ Set.Ioo (0:ℝ) 1, u.rangeAt (TimeWalk.heat (N := 2*N) ε) s →
      u.compareAt (TimeWalk.heat (N := 2*N) ε) (u.Γ_2b_vp_fam 1) (u.G_2b s)) :
    Discrete N ε b w c where
  toGraphData := u
  htrace_ref := htrace_ref u hI
  htrace_phys := htrace_phys u
  field := h₁
  field' := h₂

structure Comparisons where
  information_le : sliceInfo u ≤ u.I_YZ_v
  first : ∀ s ∈ Set.Ioo (0:ℝ) 1, u.rangeAt (TimeWalk.heat (N := N) ε) s →
    u.compareAt (TimeWalk.heat (N := N) ε) (u.Γ_b_vp_fam 1) (u.G_b s)
  second : ∀ s ∈ Set.Ioo (0:ℝ) 1, u.rangeAt (TimeWalk.heat (N := 2*N) ε) s →
    u.compareAt (TimeWalk.heat (N := 2*N) ε) (u.Γ_2b_vp_fam 1) (u.G_2b s)

theorem estimate (h : Comparisons u) :
    2 * Real.log (u.Z_b 1) - Real.log (u.Z_2b 1) ∈
      Set.Icc 0 (c.cost * ∑ i : I, w i) :=
  (discrete u h.information_le h.first h.second).estimate

end Ordered.ThermalTrace
end
