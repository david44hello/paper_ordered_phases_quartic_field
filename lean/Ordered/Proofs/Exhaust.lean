-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Interior
public import Aesop.Main
public import Mathlib.MeasureTheory.Constructions.Cylinders

/-! The exhaustion argument in Section 26, in the sigma field of test smears. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Topology

namespace Ordered

/-- A single observation ball suffices for any finite list of test smears. -/
theorem finite_support (s : Finset Test) :
    ∃ r : ℝ, 0 < r ∧ ∀ f ∈ s, f ∈ regionTests (B r) := by
  have h : IsCompact (⋃ f ∈ s, tsupport (f : Space → ℝ)) :=
    s.finite_toSet.isCompact_biUnion (fun f _ => f.hasCompactSupport)
  obtain ⟨r, hr, hs⟩ := (h.image coord.symm.continuous).isBounded.subset_ball_lt 0 0
  refine ⟨r, hr, fun f hf x hx => ?_⟩
  exact hs ⟨x, mem_iUnion₂.mpr ⟨f,hf,hx⟩, rfl⟩

theorem equal_of_balls {P Q : State} (h : ∀ r : ℝ, 0 < r → marginal P (B r) = marginal Q (B r)) :
    P = Q := by
  apply Subtype.ext
  change P.toMeasure = Q.toMeasure
  refine ext_of_generate_finite (measurableCylinders (fun _ : Test => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro A hA
  obtain ⟨s, U, hU, rfl⟩ := (mem_measurableCylinders _).mp hA
  obtain ⟨r, hr, hs⟩ := finite_support s
  let read : Inside (B r) → (↥s → ℝ) := fun Y f => Y ⟨f.val, hs f.val f.property⟩
  have hm : Measurable read := Measurable.of_eval fun f =>
    measurable_pi_apply (⟨f.val,hs f.val f.property⟩ : ↥(regionTests (B r)))
  have he := congrArg (fun μ : Measure (Inside (B r)) => μ (read ⁻¹' U)) (h r hr)
  dsimp only [marginal] at he
  rw [Measure.map_apply (measurable_observe _) (hm hU),
    Measure.map_apply (measurable_observe _) (hm hU)] at he
  exact he

/-- The measure on the observation ball stays fixed as H tends to infinity. -/
theorem exhaust_event {s D c : ℝ} (hs : 0 < s)
    (hb : ∀ H, 64*s ≤ H → |D| ≤ c / Real.sqrt (Real.log (H/s))) : D = 0 := by
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_id.atTop_div_const hs : Tendsto (fun x : ℝ => x/s) atTop atTop)
  have hroot : Tendsto (fun H : ℝ => Real.sqrt (Real.log (H/s))) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hlog.eventually (eventually_ge_atTop (b^2))] with y hy
    exact Real.le_sqrt_of_sq_le hy
  have hle := ge_of_tendsto ((tendsto_const_nhds (x := c)).div_atTop hroot)
    ((eventually_ge_atTop (64*s)).mono hb)
  exact abs_nonpos_iff.mp hle

theorem invariant_of_translationBound {p : Parameters} {K : Specification}
    {P : State} {C r₀ : ℝ} (hc : CommonTraceLaws p K) (hp : DLR p K P)
    (hb : TranslationBound p K C r₀) : Invariant P := by
  intro z
  let h : E := coord.symm (-z)
  have he : shift h = translateField z := by simp [shift, h]
  rw [← he]
  apply Eq.symm
  apply equal_of_balls
  intro r hr
  have hs : 0 < radius r₀ r h :=
    lt_of_lt_of_le (by positivity : 0 < r + ‖h‖ + 1) (le_max_right _ _)
  apply Measure.ext
  intro A hA
  have hm (Q : State) : IsProbabilityMeasure (marginal Q (B r)) :=
    by
      constructor
      rw [marginal, Measure.map_apply (measurable_observe _) MeasurableSet.univ]
      simp
  have := hm P
  have := hm (P.map (shift h))
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  exact sub_eq_zero.mp (exhaust_event (c := C * ‖h‖) hs fun H hH =>
    hb H P (whole_interior hc hp H) r hr h hH A hA)

end Ordered
end
