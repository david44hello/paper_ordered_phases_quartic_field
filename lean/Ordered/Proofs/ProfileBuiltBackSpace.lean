-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltBack

/-! The localized Hilbert space: classes of random fields, kernels as operators, conditional expectation at each site, and integrals over time. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical InnerProductSpace
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

section BackHilbert
variable {k : ℕ} {G : Collars.Grid (Fin k)} {v : Fin k → ℝ}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {M : ℝ}

/-- The localized measure as a sum over the sites. -/
theorem back_measure [SFinite P] : local' G v P M =
    Measure.sum fun i => ENNReal.ofReal (G.w i * v i / M) • P.map (Prod.mk i) := by
  ext s hs
  rw [local',Measure.prod_apply hs,Measure.sum_apply _ hs,
    lintegral_withDensity_eq_lintegral_mul _ .of_discrete .of_discrete,lintegral_count]
  refine tsum_congr fun i => ?_
  rw [Measure.smul_apply,Measure.map_apply measurable_prodMk_left hs]
  rfl

theorem back_coefficient (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M) (i : Fin k) :
    ENNReal.ofReal (G.w i * v i / M) ≠ 0 := by
  have := div_pos (mul_pos (hw i) (hv i)) hM
  simpa using this

/-- Null sets of the localized space are null at each site. -/
theorem back_ae [SFinite P] (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    {p : Fin k × Ω → Prop} : (∀ᵐ z ∂local' G v P M, p z) ↔ ∀ i, ∀ᵐ x ∂P, p (i,x) := by
  rw [back_measure,Measure.ae_sum_iff]
  refine forall_congr' fun i => ?_
  rw [Measure.ae_ennreal_smul_measure_iff (back_coefficient hw hv hM i),
    (measurableEmbedding_prodMk_left i).ae_map_iff]

theorem back_finite [IsProbabilityMeasure P] : IsFiniteMeasure (local' G v P M) := by
  constructor
  rw [back_measure,Measure.sum_fintype,Measure.finsetSum_apply]
  refine ENNReal.sum_lt_top.mpr fun i _ => ?_
  rw [Measure.smul_apply,Measure.map_apply measurable_prodMk_left .univ,preimage_univ,measure_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top

theorem back_integrable [SFinite P] (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    {f : Fin k × Ω → ℝ} : Integrable f (local' G v P M) ↔ ∀ i, Integrable (fun x => f (i,x)) P := by
  rw [back_measure,Measure.sum_fintype,integrable_finsetSum_measure]
  simp only [Finset.mem_univ,forall_const]
  refine forall_congr' fun i => ?_
  rw [integrable_smul_measure (back_coefficient hw hv hM i) ENNReal.ofReal_ne_top,
    (measurableEmbedding_prodMk_left i).integrable_map_iff]
  rfl

theorem back_mean [SFinite P] (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    {f : Fin k × Ω → ℝ} (hf : ∀ i, Integrable (fun x => f (i,x)) P) :
    ∫ z, f z ∂local' G v P M = M⁻¹ * ∑ i, G.w i * v i * ∫ x, f (i,x) ∂P := by
  have h := (back_integrable hw hv hM).mpr hf
  rw [back_measure,Measure.sum_fintype,integrable_finsetSum_measure] at h
  rw [back_measure,Measure.sum_fintype,integral_finsetSum_measure h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure,(measurableEmbedding_prodMk_left i).integral_map,
    ENNReal.toReal_ofReal (div_pos (mul_pos (hw i) (hv i)) hM).le,smul_eq_mul]
  ring

theorem back_strong [SFinite P] (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    {f : Fin k × Ω → ℝ} : AEStronglyMeasurable f (local' G v P M) ↔
      ∀ i, AEStronglyMeasurable (fun x => f (i,x)) P := by
  constructor
  · intro h i
    refine h.comp_quasiMeasurePreserving ⟨measurable_prodMk_left.aemeasurable,?_⟩
    refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
    rw [Measure.map_apply measurable_prodMk_left hs]
    have h' : ∀ᵐ z ∂local' G v P M, z ∉ s := measure_eq_zero_iff_ae_notMem.mp h
    exact measure_eq_zero_iff_ae_notMem.mpr ((back_ae hw hv hM).mp h' i)
  · intro h
    rw [back_measure,aestronglyMeasurable_sum_measure_iff]
    exact fun i => ((measurableEmbedding_prodMk_left i).aestronglyMeasurable_map_iff.mpr (h i)).smul_measure _

theorem back_mem [SFinite P] (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    {f : Fin k × Ω → ℝ} : MemLp f 2 (local' G v P M) ↔ ∀ i, MemLp (fun x => f (i,x)) 2 P := by
  constructor
  · intro h i
    have h₁ := (back_strong hw hv hM).mp h.aestronglyMeasurable i
    exact (memLp_two_iff_integrable_sq h₁).mpr
      ((back_integrable hw hv hM).mp ((memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h) i)
  · intro h
    have h₁ := (back_strong hw hv hM).mpr fun i => (h i).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq h₁).mpr
      ((back_integrable hw hv hM).mpr fun i => (memLp_two_iff_integrable_sq (h i).aestronglyMeasurable).mp (h i))

theorem back_class {f : Ω → Fin k → ℝ}
    (hf : MemLp (fun z : Fin k × Ω => f z.2 z.1) 2 (local' G v P M)) :
    backLp G v P M f =ᵐ[local' G v P M] fun z => f z.2 z.1 := by
  rw [backLp,dite_eq_left hf]
  exact hf.coeFn_toLp

/-- The norm of any element through its values at the sites. -/
theorem back_norm [SFinite P] (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    (F : BackE G v P M) {f : Fin k × Ω → ℝ} (hF : F =ᵐ[local' G v P M] f) :
    ‖F‖^2 = M⁻¹ * ∑ i, G.w i * v i * ∫ x, f (i,x)^2 ∂P := by
  have hf : MemLp f 2 (local' G v P M) := (Lp.memLp F).ae_eq hF
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,
    ← back_mean (f := fun z => f z^2) hw hv hM fun i =>
      (memLp_two_iff_integrable_sq ((back_mem hw hv hM).mp hf i).aestronglyMeasurable).mp ((back_mem hw hv hM).mp hf i)]
  refine integral_congr_ae ?_
  filter_upwards [hF] with z hz
  simp only [hz,sq]
  simp
  ring

theorem back_size [SFinite P] (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    {f : Ω → Fin k → ℝ} {b : ℝ} (hf : BackSize G v P M 2 f b) :
    MemLp (fun z : Fin k × Ω => f z.2 z.1) 2 (local' G v P M) ∧ ‖backLp G v P M f‖ ≤ b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf
  simp only [sq_abs] at h₃ h₄
  have h : MemLp (fun z : Fin k × Ω => f z.2 z.1) 2 (local' G v P M) :=
    (back_mem hw hv hM).mpr fun i => (memLp_two_iff_integrable_sq (h₁ i)).mpr (h₃ i)
  refine ⟨h,le_of_sq_le_sq ?_ h₂⟩
  rw [back_norm hw hv hM _ (back_class h)]
  exact h₄

theorem back_size_norm [SFinite P] (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    {f : Ω → Fin k → ℝ} (hf : MemLp (fun z : Fin k × Ω => f z.2 z.1) 2 (local' G v P M)) :
    BackSize G v P M 2 f ‖backLp G v P M f‖ := by
  have h := (back_mem hw hv hM).mp hf
  refine ⟨fun i => (h i).aestronglyMeasurable,norm_nonneg _,fun i => ?_,?_⟩
  · simp only [sq_abs]
    exact (memLp_two_iff_integrable_sq (h i).aestronglyMeasurable).mp (h i)
  · simp only [sq_abs]
    exact (back_norm hw hv hM _ (back_class hf)).ge

/-- One kernel application to a field. -/
def backKernelAct (G : Collars.Grid (Fin k)) (K : Fin k → Fin k → ℝ) (f : Fin k × Ω → ℝ)
    (x : Ω) (i : Fin k) : ℝ := ∑ j, G.w j * K i j * f (j,x)

theorem back_act_mem [SFinite P] (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    (K : Fin k → Fin k → ℝ) {f : Fin k × Ω → ℝ} (hf : MemLp f 2 (local' G v P M)) :
    MemLp (fun z : Fin k × Ω => backKernelAct G K f z.2 z.1) 2 (local' G v P M) :=
  (back_mem hw hv hM).mpr fun i => memLp_finsetSum _ fun j _ =>
    ((back_mem hw hv hM).mp hf j).const_mul (G.w j * K i j)

theorem back_act_congr [SFinite P] (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    (K : Fin k → Fin k → ℝ) {f g : Fin k × Ω → ℝ} (h : f =ᵐ[local' G v P M] g) :
    (fun z : Fin k × Ω => backKernelAct G K f z.2 z.1) =ᵐ[local' G v P M]
      fun z => backKernelAct G K g z.2 z.1 := by
  have h' : ∀ᵐ x ∂P, ∀ j, f (j,x) = g (j,x) := ae_all_iff.mpr ((back_ae hw hv hM).mp h)
  refine (back_ae hw hv hM).mpr fun i => ?_
  filter_upwards [h'] with x hx
  simp only [backKernelAct,hx]

theorem back_operator (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    [IsProbabilityMeasure P] {K : Fin k → Fin k → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K j i = K i j) {R : ℝ} (hR : 0 ≤ R) (row : ∀ i, ∑ j, G.w j * K i j ≤ R)
    (col : ∀ i, ∑ j, G.w j * K i j * v j ≤ R * v i) :
    ∃ A : Lp ℝ 2 (local' G v P M) →L[ℝ] Lp ℝ 2 (local' G v P M), ‖A‖ ≤ R ∧
      ∀ f, A f =ᵐ[local' G v P M] fun z => ∑ j, G.w j * K z.1 j * f (j,z.2) := by
  let A (f : BackE G v P M) : BackE G v P M := backLp G v P M (backKernelAct G K f)
  have hA (f : BackE G v P M) : A f =ᵐ[local' G v P M] fun z => backKernelAct G K f z.2 z.1 :=
    back_class (back_act_mem hw hv hM K (Lp.memLp f))
  have hadd (f g : BackE G v P M) : A (f+g) = A f + A g := by
    refine Lp.ext ?_
    filter_upwards [hA (f+g),hA f,hA g,Lp.coeFn_add (A f) (A g),
      back_act_congr hw hv hM K (Lp.coeFn_add f g)] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,h₄,Pi.add_apply,h₂,h₃]
    simp only [backKernelAct,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  have hsmul (r : ℝ) (f : BackE G v P M) : A (r • f) = r • A f := by
    refine Lp.ext ?_
    filter_upwards [hA (r • f),hA f,Lp.coeFn_smul r (A f),
      back_act_congr hw hv hM K (Lp.coeFn_smul r f)] with z h₁ h₂ h₃ h₄
    rw [h₁,h₄,h₃,Pi.smul_apply,h₂]
    simp only [backKernelAct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hbound (f : BackE G v P M) : ‖A f‖ ≤ R * ‖f‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hR (norm_nonneg _))
    rw [mul_pow,back_norm hw hv hM _ (hA f),back_norm hw hv hM f (Filter.EventuallyEq.refl _ _),
      mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hM.le)
    have h₁ (i) := (back_mem hw hv hM).mp (Lp.memLp f) i
    have h₂ (i) := (back_mem hw hv hM).mp (back_act_mem hw hv hM K (Lp.memLp f)) i
    have h₃ (i) := ((memLp_two_iff_integrable_sq (h₁ i).aestronglyMeasurable).mp (h₁ i)).const_mul (G.w i * v i)
    have h₄ (i) := ((memLp_two_iff_integrable_sq (h₂ i).aestronglyMeasurable).mp (h₂ i)).const_mul (G.w i * v i)
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => h₄ i,← integral_finsetSum _ fun i _ => h₃ i,
      ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun i _ => h₄ i)
      ((integrable_finsetSum _ fun i _ => h₃ i).const_mul _) fun x => ?_
    have h := Weighted.schur (v := G.w) (w := v) (K := K) (R := R) (S := R)
      (fun i => (hw i).le) (fun i => (hv i).le) hK hR row (fun j => by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (col j)
        rw [hs i j]; ring) (fun j => f (j,x))
    rw [← sq] at h
    exact h
  refine ⟨LinearMap.mkContinuous ⟨⟨A,hadd⟩,hsmul⟩ R hbound,
    LinearMap.mkContinuous_norm_le _ hR _,fun f => hA f⟩

/-- Integrals over one site. -/
theorem back_slice [SFinite P] (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    {f : Fin k × Ω → ℝ} (hf : ∀ i, Integrable (fun x => f (i,x)) P) (i : Fin k) {s : Set Ω}
    (hs : MeasurableSet s) :
    ∫ z in {i} ×ˢ s, f z ∂local' G v P M = M⁻¹ * (G.w i * v i * ∫ x in s, f (i,x) ∂P) := by
  have hm : MeasurableSet (({i}:Set (Fin k)) ×ˢ s) := (measurableSet_singleton i).prod hs
  have he (l : Fin k) : (fun x => (({i}:Set (Fin k)) ×ˢ s).indicator f (l,x)) =
      if l = i then s.indicator (fun x => f (i,x)) else 0 := by
    funext x
    by_cases h : l = i
    · subst h
      by_cases hx : x ∈ s <;> simp [hx]
    · simp [h]
  rw [← integral_indicator hm,back_mean hw hv hM (fun l => by
    rw [he l]
    split_ifs
    · exact (hf i).indicator hs
    · exact integrable_zero _ _ _)]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [he i,ite_eq_left rfl,integral_indicator hs]
  · intro l _ hl
    rw [he l,ite_eq_right hl]
    simp
  · simp

end BackHilbert

/-- The product of all site events with the events of m. -/
def backPast {k : ℕ} {Ω : Type} (m : MeasurableSpace Ω) : MeasurableSpace (Fin k × Ω) :=
  @Prod.instMeasurableSpace (Fin k) Ω _ m

theorem backPast_le {k : ℕ} {Ω : Type} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    backPast (k := k) m ≤ @Prod.instMeasurableSpace (Fin k) Ω _ mΩ :=
  sup_le_sup le_rfl (MeasurableSpace.comap_mono hm)

theorem backPast_left {k : ℕ} {Ω : Type} (m : MeasurableSpace Ω) (i : Fin k) :
    Measurable[m, backPast m] (Prod.mk i : Ω → Fin k × Ω) :=
  @measurable_prodMk_left (Fin k) Ω _ m i

theorem backPast_slice {k : ℕ} {Ω : Type} (m : MeasurableSpace Ω) (i : Fin k) {s : Set Ω}
    (hs : MeasurableSet[m] s) : MeasurableSet[backPast m] (({i}:Set (Fin k)) ×ˢ s) :=
  @MeasurableSet.prod (Fin k) Ω _ m _ _ (measurableSet_singleton i) hs

/-- Conditional expectation as a contraction of L². -/
theorem back_project {α : Type} {m m₀ : MeasurableSpace α} {ν : Measure α} [IsFiniteMeasure ν]
    (hm : m ≤ m₀) : ∃ A : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν, ‖A‖ ≤ 1 ∧ ∀ f, A f =ᵐ[ν] ν[f | m] := by
  refine ⟨(lpMeas ℝ ℝ m 2 ν).subtypeL.comp (condExpL2 ℝ ℝ hm),
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_,fun f => ?_⟩
  · rw [one_mul]
    exact norm_condExpL2_coe_le hm f
  · have h := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
    rw [Lp.toLp_coeFn] at h
    exact h

/-- On the localized space the conditional expectation is taken at each site. -/
theorem back_section {k : ℕ} {G : Collars.Grid (Fin k)} {v : Fin k → ℝ} {Ω : Type}
    {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {M : ℝ} [IsProbabilityMeasure P]
    (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M) (hm : m ≤ mΩ) {f : Fin k × Ω → ℝ}
    (hf : Integrable f (local' G v P M)) (i : Fin k) :
    (fun x => ((local' G v P M)[f | backPast m]) (i,x)) =ᵐ[P] P[fun x => f (i,x) | m] := by
  have := back_finite (G := G) (v := v) (P := P) (M := M)
  have h₃ := (back_integrable hw hv hM).mp hf
  have h₄ : ∀ i, Integrable (fun x => ((local' G v P M)[f | backPast m]) (i,x)) P :=
    (back_integrable hw hv hM).mp integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (h₃ i) (fun s _ _ => (h₄ i).integrableOn)
    (fun s hs _ => ?_)
    (stronglyMeasurable_condExp.comp_measurable (backPast_left m i)).aestronglyMeasurable
  have h₇ := setIntegral_condExp (backPast_le hm) hf (backPast_slice m i hs)
  rw [back_slice hw hv hM h₄ i (hm s hs),back_slice hw hv hM h₃ i (hm s hs)] at h₇
  exact mul_left_cancel₀ (mul_pos (hw i) (hv i)).ne' (mul_left_cancel₀ (inv_pos.mpr hM).ne' h₇)

section BackConditional
variable {k : ℕ} {G : Collars.Grid (Fin k)} {v : Fin k → ℝ}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {M : ℝ}

theorem back_cond (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ) :
    ∃ A : @BackE k G v Ω mΩ P M →L[ℝ] @BackE k G v Ω mΩ P M, ‖A‖ ≤ 1 ∧
      ∀ f, ∀ i, (fun x => A f (i,x)) =ᵐ[P] P[fun x => f (i,x) | m] := by
  have := @back_finite k G v Ω mΩ P M _
  obtain ⟨A,hA,h⟩ := back_project (ν := @local' k G v Ω mΩ P M) (backPast_le hm)
  refine ⟨A,hA,fun f i => ?_⟩
  have h₁ : (fun x => A f (i,x)) =ᵐ[P]
      fun x => ((@local' k G v Ω mΩ P M)[f | backPast m]) (i,x) :=
    (@back_ae k G v Ω mΩ P M _ hw hv hM
      (fun z => A f z = ((@local' k G v Ω mΩ P M)[f | backPast m]) z)).mp (h f) i
  exact h₁.trans (back_section hw hv hM hm ((Lp.memLp f).integrable one_le_two) i)

end BackConditional

/-- The L¹ norm is bounded by the L² norm on a finite space. -/
theorem back_one {α : Type} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν] :
    ∃ C : ℝ, ∀ f : Lp ℝ 2 ν, ∫ z, ‖f z‖ ∂ν ≤ C * ‖f‖ := by
  let u : Lp ℝ 2 ν := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν univ) (1:ℝ)
  refine ⟨‖u‖,fun f => ?_⟩
  have h := L2.inner_indicatorConstLp_one (𝕜 := ℝ) MeasurableSet.univ (measure_ne_top ν univ) |f|
  rw [setIntegral_univ] at h
  have h₁ : ∫ z, ‖f z‖ ∂ν = ⟪u,|f|⟫_ℝ := by
    rw [h]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs f] with z hz
    rw [hz,Real.norm_eq_abs]
  rw [h₁,← norm_abs_eq_norm f]
  exact real_inner_le_norm _ _

/-- The integral in L² is the pointwise integral. -/
theorem back_integral {α : Type} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {s : Set ℝ} (hs : MeasurableSet s) {φ : ℝ → α → ℝ} (hφ : Measurable (fun z : ℝ × α => φ z.1 z.2))
    {F : ℝ → Lp ℝ 2 ν} (hF : IntegrableOn F s) (he : ∀ t ∈ s, F t =ᵐ[ν] φ t) :
    ((∫ t in s, F t : Lp ℝ 2 ν) : α → ℝ) =ᵐ[ν] fun z => ∫ t in s, φ t z := by
  obtain ⟨C,hC⟩ := back_one (ν := ν)
  have hs' : ∀ᵐ t ∂volume.restrict s, F t =ᵐ[ν] φ t := by
    filter_upwards [ae_restrict_mem hs] with t ht using he t ht
  have hφ' : StronglyMeasurable (Function.uncurry φ) := Measurable.stronglyMeasurable hφ
  have hi : Integrable (Function.uncurry φ) ((volume.restrict s).prod ν) := by
    rw [integrable_prod_iff hφ'.aestronglyMeasurable]
    constructor
    · filter_upwards [hs'] with t ht
      exact ((Lp.memLp (F t)).integrable one_le_two).congr ht
    · refine (hF.norm.const_mul C).mono' hφ'.norm.integral_prod_right.aestronglyMeasurable ?_
      filter_upwards [hs'] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
      refine le_trans (le_of_eq (integral_congr_ae ?_)) (hC (F t))
      filter_upwards [ht] with z hz
      rw [hz]
      rfl
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp _).integrable one_le_two)
    hi.integral_prod_right fun A hA _ => ?_
  have h₁ (f : Lp ℝ 2 ν) := L2.inner_indicatorConstLp_one (𝕜 := ℝ) hA (measure_ne_top ν A) f
  rw [← h₁,← integral_inner hF]
  have h₂ : Integrable (Function.uncurry φ) ((volume.restrict s).prod (ν.restrict A)) := by
    refine hi.mono_measure ?_
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  rw [← integral_integral_swap h₂]
  refine integral_congr_ae ?_
  filter_upwards [hs'] with t ht
  rw [h₁]
  exact integral_congr_ae (ae_restrict_of_ae ht)

end Ordered.Profile.Built
end
