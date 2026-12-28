-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorConvergence
public import Ordered.Proofs.SewnPathInsertion

/-! Section 22. Composition on adjacent line intervals from the
free Markov property. Only equality of conditional expectations of the
weighted future observables is required. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

namespace Law
variable {Ω X : Type} {past : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {μ : Measure X}
    {U V T : H μ →L[ℂ] H μ}
    {l r a : Law P μ} {w v b : Weight P}

def left (l : Law P μ) (ω : Ω) := (l.x ω).1
def right (l : Law P μ) (ω : Ω) := (l.x ω).2
def future (l : Law P μ) (w : Weight P) (u : H μ) (ω : Ω) :=
  (w.W ω : ℂ) * u (l.right ω)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem value (h : Represents (l.kernel w) U) (u y : H μ) :
    Integrable (fun ω => conj (u (l.left ω)) * l.future w y ω) P ∧
    ⟪u,U y⟫_ℂ = ∫ ω, conj (u (l.left ω)) * l.future w y ω ∂P := by
  have hi := (SewnPath.Interval.of_endpoint (l.path w) h).integrable u y
  have he := (l.path w).matrix h u y
  let F := fun ω => conj (u (l.left ω)) * y (l.right ω)
  change Integrable F (P.withDensity (fun ω => ENNReal.ofReal (w.W ω))) at hi
  change _ = ∫ ω, F ω ∂P.withDensity (fun z => ENNReal.ofReal (w.W z)) at he
  rw [integrable_withDensity_iff_integrable_smul' w.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  rw [integral_withDensity_eq_integral_toReal_smul w.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  have eq : (fun ω => (ENNReal.ofReal (w.W ω)).toReal • F ω) =ᵐ[P]
      fun ω => conj (u (l.left ω)) * l.future w y ω := by
    filter_upwards [w.nonneg] with ω hω
    rw [ENNReal.toReal_ofReal hω,Complex.real_smul,future]
    exact mul_left_comm _ _ _
  exact ⟨hi.congr eq,he.trans (integral_congr_ae eq)⟩

omit [IsProbabilityMeasure P] in
theorem event_value (h : Represents (l.kernel w) U) (hx : MeasurePreserving l.left P μ)
    (y : H μ) (s : Set X) (hs : MeasurableSet s) :
    IntegrableOn (l.future w y) (l.left ⁻¹' s) P ∧
    (∫ ω in l.left ⁻¹' s, U y (l.left ω) ∂P) =
      ∫ ω in l.left ⁻¹' s, l.future w y ω ∂P := by
  have hi := value h (ind μ hs) y
  have hu : ⇑(ind μ hs) =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have he : (fun ω => conj (ind μ hs (l.left ω)) * l.future w y ω) =ᵐ[P]
      (l.left ⁻¹' s).indicator (l.future w y) := by
    filter_upwards [hx.quasiMeasurePreserving.ae_eq_comp hu] with ω hω
    simp only [Function.comp_apply] at hω
    by_cases a : l.left ω ∈ s <;> simp [hω,a]
  refine ⟨(integrable_indicator_iff (hx.measurable hs)).mp (hi.1.congr he),?_⟩
  rw [← setIntegral_map hs (Lp.aestronglyMeasurable (U y) (μ := μ) |>.mono_ac
      hx.quasiMeasurePreserving.absolutelyContinuous) hx.measurable.aemeasurable, hx.map_eq,
    ← ind_inner hs,hi.2, integral_congr_ae he,integral_indicator (hx.measurable hs)]

omit [IsProbabilityMeasure P] in
theorem future_int (h : Represents (l.kernel w) U) (hx : MeasurePreserving l.left P μ)
    (y : H μ) : Integrable (l.future w y) P := by
  simpa using (event_value h hx y univ MeasurableSet.univ).1

theorem row_cond (h : Represents (l.kernel w) U) (hx : MeasurePreserving l.left P μ)
    (y : H μ) : (⇑(U y) ∘ l.left) =ᵐ[P]
      P[l.future w y | MeasurableSpace.comap l.left inferInstance] := by
  have hi := hx.integrable_comp_of_integrable ((Lp.memLp (U y)).integrable (by norm_num))
  apply ae_eq_condExp_of_forall_setIntegral_eq hx.measurable.comap_le (future_int h hx y)
    (fun _ _ _ => hi.integrableOn)
  · rintro _ ⟨s,hs,rfl⟩ _
    exact (event_value h hx y s hs).2
  · exact ((Lp.stronglyMeasurable _).comp_measurable
      (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

/-- The identities of the endpoint maps, factorization of the weight and
the ordinary free Markov property imply the operator product. -/
theorem compose (hl : Represents (l.kernel w) U) (hr : Represents (r.kernel v) V)
    (ha : Represents (a.kernel b) T) (hx : MeasurePreserving r.left P μ)
    (he₀ : a.left = l.left) (he₁ : l.right = r.left) (he₂ : a.right = r.right)
    (hb : b.W =ᵐ[P] w.W * v.W)
    (hm : past ≤ mΩ)
    (hp : Measurable[past] l.left) (hw : Measurable[past] w.W)
    (markov : ∀ y : H μ, P[r.future v y | past] =ᵐ[P]
      P[r.future v y | MeasurableSpace.comap r.left inferInstance]) :
    T = U * V := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro u
  let F := fun ω => conj (u (l.left ω)) * (w.W ω : ℂ)
  have hf : StronglyMeasurable[past] F :=
    ((Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable u).measurable.comp hp)).mul hw.complex_ofReal).stronglyMeasurable
  have he : (fun ω => conj (u (a.left ω)) * a.future b y ω) =ᵐ[P]
      fun ω => F ω * r.future v y ω := by
    filter_upwards [hb] with ω hω
    simp only [F,future,he₀,he₂,hω,Pi.mul_apply,Complex.ofReal_mul,mul_assoc]
  have hi := (value ha u y).1.congr he
  have hcond : P[(fun ω => F ω * r.future v y ω) | past] =ᵐ[P]
      fun ω => F ω * P[r.future v y | past] ω :=
    condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hf hi
      (future_int hr hx y)
  change ⟪u,T y⟫_ℂ = ⟪u,U (V y)⟫_ℂ
  rw [(value ha u y).2,(value hl u (V y)).2, integral_congr_ae he,← integral_condExp hm,
    integral_congr_ae hcond]
  apply integral_congr_ae
  filter_upwards [markov y, row_cond hr hx y] with ω hω hy
  simp only [Function.comp_apply] at hy
  simp only [F,hω,← hy,future,he₁,mul_assoc]

section Symmetry
open Angular

omit [IsProbabilityMeasure P] in
/-- Reversing the weighted pair of endpoints takes the adjoint. -/
theorem reverse (hl : Represents (l.kernel w) U) (hr : Represents (r.kernel v) V)
    (hs : (l.endpoints w).map Prod.swap = r.endpoints v) : V = U.adjoint := by
  let d : EndpointLaw w.weighted μ μ (r.kernel v) :=
    ⟨l.right,l.left,(l.path w).hj,(l.path w).hi,by
      change w.weighted.map (Prod.swap ∘ l.x) = _
      rw [← Measure.map_map measurable_swap l.meas]
      exact hs.trans (r.law v)⟩
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro u
  rw [d.matrix hr,ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, (l.path w).matrix hl, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  change conj (u (l.right ω)) * y (l.left ω) =
    conj (conj (y (l.left ω)) * u (l.right ω))
  rw [map_mul,starRingEnd_self_apply,mul_comm]

omit [IsProbabilityMeasure P] in
theorem rotate_matrix (hl : Represents (l.kernel w) U) (R : SlabRotation μ) (θ : Angle)
    (hs : MeasurePreserving (Prod.map (R.U θ) (R.U θ)) (l.endpoints w) (l.endpoints w))
    (u y : H μ) :
    ⟪R.rotation.act θ u,U (R.rotation.act θ y)⟫_ℂ = ⟪u,U y⟫_ℂ := by
  let d : EndpointLaw w.weighted μ μ (l.kernel w) :=
    ⟨R.U θ ∘ l.left,R.U θ ∘ l.right,(R.preserves θ).measurable.comp (l.path w).hi,
      (R.preserves θ).measurable.comp (l.path w).hj,by
        change w.weighted.map ((Prod.map (R.U θ) (R.U θ)) ∘ l.x) = _
        rw [← Measure.map_map hs.measurable l.meas]
        exact hs.map_eq.trans (l.law w)⟩
  have hu : ⇑(R.rotation.act θ u) =ᵐ[μ] ⇑u ∘ R.U θ :=
    Lp.coeFn_compMeasurePreserving u (R.preserves θ)
  have hy : ⇑(R.rotation.act θ y) =ᵐ[μ] ⇑y ∘ R.U θ :=
    Lp.coeFn_compMeasurePreserving y (R.preserves θ)
  have p := SewnPath.Interval.of_endpoint (l.path w) hl
  rw [(l.path w).matrix hl, d.matrix hl]
  apply integral_congr_ae
  filter_upwards [p.left.ae_eq_comp hu,p.right.ae_eq_comp hy] with ω h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁,h₂]
  rfl

omit [IsProbabilityMeasure P] in
/-- Invariance of the weighted endpoint law suffices for equivariance
of the line operator on all slice vectors. -/
theorem intertwines (hl : Represents (l.kernel w) U) (R : SlabRotation μ) (θ : Angle)
    (hs : MeasurePreserving (Prod.map (R.U θ) (R.U θ)) (l.endpoints w) (l.endpoints w))
    (y : H μ) : R.rotation.act θ (U y) = U (R.rotation.act θ y) := by
  apply ext_inner_left ℂ
  intro u
  have he : R.rotation.act θ (R.rotation.act (-θ) u) = u := by
    rw [R.rotation.add,add_neg_cancel,R.rotation.zero]
  rw [← he, LinearIsometry.inner_map_map, rotate_matrix hl R θ hs]

end Symmetry
end Law
end Ordered.LineOperator
end
