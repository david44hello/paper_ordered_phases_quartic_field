-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorMoment
public import Ordered.Proofs.SlabTransferBridge

/-! Section 22. The positive operator on one line interval and
operator norm continuity in its path weight. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

namespace Law

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {μ : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {p q : ℝ} (l : Law P μ) (w v : Weight P)

omit [IsProbabilityMeasure P] in
def path : EndpointLaw w.weighted μ μ (l.kernel w) where
  i ω := (l.x ω).1
  j ω := (l.x ω).2
  hi := measurable_fst.comp l.meas
  hj := measurable_snd.comp l.meas
  joint := l.law w

variable (hpq : p.HolderConjugate q)
  (hh : MemLp l.free (ENNReal.ofReal (p+1)) (μ.prod μ))
  (hw : MemLp w.W (ENNReal.ofReal (2*q)) P)
  (hv : MemLp v.W (ENNReal.ofReal (2*q)) P)

def operator (hpq : p.HolderConjugate q)
    (hh : MemLp l.free (ENNReal.ofReal (p+1)) (μ.prod μ))
    (hw : MemLp w.W (ENNReal.ofReal (2*q)) P) : H μ →L[ℂ] H μ :=
  HS.operator (l.kernel_mem w hpq hh hw)

theorem represents : Represents (l.kernel w) (l.operator w hpq hh hw) :=
  HS.represents _ (l.kernel_meas w) (l.kernel_nn w)

/-- Physical matrix element for arbitrary square-integrable slice tests. -/
theorem matrix (u v : H μ) :
    ⟪u,l.operator w hpq hh hw v⟫_ℂ =
      ∫ ω, (w.W ω : ℂ) * (conj (u (l.x ω).1) * v (l.x ω).2) ∂P := by
  rw [(l.path w).matrix (l.represents w hpq hh hw)]
  change (∫ ω, conj (u (l.x ω).1) * v (l.x ω).2
    ∂P.withDensity (fun ω => ENNReal.ofReal (w.W ω))) = _
  rw [integral_withDensity_eq_integral_toReal_smul w.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [w.nonneg] with ω hω
  rw [ENNReal.toReal_ofReal hω, Complex.real_smul]

theorem joint : Joint (l.endpoints w) (l.operator w hpq hh hw) := by
  refine ⟨l.ac_weighted w,fun s t hs ht => ?_⟩
  let d := l.path w
  have h₁ := (show QuasiMeasurePreserving d.i w.weighted μ from
    ⟨d.hi.aemeasurable,d.left_ac⟩).ae_eq_comp
      (show ⇑(ind μ hs) =ᵐ[μ] s.indicator (fun _ => (1:ℂ)) from indicatorConstLp_coeFn)
  have h₂ := (show QuasiMeasurePreserving d.j w.weighted μ from
    ⟨d.hj.aemeasurable,d.right_ac⟩).ae_eq_comp
      (show ⇑(ind μ ht) =ᵐ[μ] t.indicator (fun _ => (1:ℂ)) from indicatorConstLp_coeFn)
  rw [d.matrix (l.represents w hpq hh hw)]
  let E := l.x ⁻¹' (s ×ˢ t)
  have he : MeasurableSet E := l.meas (hs.prod ht)
  have e : (l.endpoints w).real (s ×ˢ t) = w.weighted.real E := by
    rw [Measure.real, endpoints, Measure.map_apply l.meas (hs.prod ht)]
    rfl
  rw [e]
  have h₃ : (∫ ω, E.indicator (fun _ => (1:ℂ)) ω ∂w.weighted) =
      (w.weighted.real E : ℂ) := by rw [integral_indicator he,setIntegral_const]; simp
  refine (integral_congr_ae ?_).trans h₃
  filter_upwards [h₁,h₂] with ω hu hv
  simp only [Function.comp_apply] at hu hv
  rw [hu,hv]
  have hem : ω ∈ E ↔ d.i ω ∈ s ∧ d.j ω ∈ t := Iff.rfl
  by_cases ha : d.i ω ∈ s <;> by_cases hb : d.j ω ∈ t <;> simp [hem,ha,hb]

theorem norm_sub :
    ‖l.operator w hpq hh hw - l.operator v hpq hh hv‖ ≤
      Real.sqrt (eLpNorm (l.free ∘ l.x) (ENNReal.ofReal p) P).toReal *
        (eLpNorm (w.W - v.W) (ENNReal.ofReal (2*q)) P).toReal :=
  (HS.op_sub (l.represents w hpq hh hw) (l.represents v hpq hh hv)
    ((l.kernel_mem w hpq hh hw).sub (l.kernel_mem v hpq hh hv))).trans
      (l.hs_bound w v hpq hh hw hv)

/-- A single finite Lᵖ mode of convergence suffices, for both midpoint
approximations and piecewise constant changes of the profile. -/
theorem convergence {ι : Type} {a : Filter ι} (u : ι → Weight P)
    (hu : ∀ k, MemLp (u k).W (ENNReal.ofReal (2*q)) P)
    (ht : Tendsto (fun k => eLpNorm ((u k).W - w.W) (ENNReal.ofReal (2*q)) P) a (𝓝 0)) :
    Tendsto (fun k => HS.size μ (l.kernel (u k) - l.kernel w)) a (𝓝 0) ∧
    Tendsto (fun k => l.operator (u k) hpq hh (hu k)) a (𝓝 (l.operator w hpq hh hw)) := by
  have he : Tendsto (fun k => Real.sqrt (eLpNorm (l.free ∘ l.x) (ENNReal.ofReal p) P).toReal *
      (eLpNorm ((u k).W - w.W) (ENNReal.ofReal (2*q)) P).toReal) a (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp ht).const_mul
      (Real.sqrt (eLpNorm (l.free ∘ l.x) (ENNReal.ofReal p) P).toReal)
  refine ⟨squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun k => l.hs_bound _ _ hpq hh (hu k) hw) he, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => l.norm_sub _ _ hpq hh (hu k) hw) he

end Law
end Ordered.LineOperator
end
