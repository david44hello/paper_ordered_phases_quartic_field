-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowSame
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! The Itô formula on events of the path: the pull towards the terminal field
is replaced by the velocity. The test may contain a deterministic parameter. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Profile.Built.FlowPath
open ScaleEvolution

variable {I : Type} [Fintype I] {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- The test does not see the terminal field. -/
def Blind (f : State I Θ → ℝ) : Prop := ∀ a x v, f (a,x,v) = f (0,x,v)

lemma Blind.dir {f : State I Θ → ℝ} (h : Blind f) (hf : Test f) (k : I) : Blind (D (axis k) f) := by
  intro a x v
  refine D_affine hf.diff hf.diff fun t => ?_
  have e₁ : ((a,x,v) : State I Θ) + t • axis k = (a,x + t • e k,v) := by simp [axis]
  have e₂ : ((0,x,v) : State I Θ) + t • axis k = (0,x + t • e k,v) := by simp [axis]
  rw [e₁,e₂]
  exact h _ _ _

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {M : Modes (I → ℝ) I} {B : Input M μ} {V : (I → ℝ) → ℝ}

/-- The rate of a test along the path, with the velocity as drift. -/
def rate (B : Input M μ) (V : (I → ℝ) → ℝ) (f : State I Θ → ℝ) (s : ℝ) (v : Θ) (y : Θ) (x : Ω) :=
  (∑ k, M.r s k ^ 2 * D (axis k) (D (axis k) f) (B.Y x,B.coord s x,y)) / 2 +
    D (0,0,v) f (B.Y x,B.coord s x,y) -
      ∑ k, vel B V k s x * D (axis k) f (B.Y x,B.coord s x,y)

variable (hV : Well V)
include hV

lemma state_int {s : ℝ} (hs : 0 ≤ s) {f : State I Θ → ℝ} (hf : Test f) (y : Θ) :
    Integrable (fun x => f (B.Y x,B.coord s x,y)) (law B V) := by
  have h := (represent (B := B) (θ := fun _ => y) hV le_rfl hs MeasurableSet.univ hf).1
  rwa [integrableOn_univ] at h

omit [IsProbabilityMeasure μ] hV in
lemma state_meas {s : ℝ} {f : State I Θ → ℝ} (hf : Test f) (y : Θ) :
    Measurable (fun x => f (B.Y x,B.coord s x,y)) := by
  have hc : Continuous (fun z : (I → ℝ) × (I → ℝ) => f (z.1,z.2,y)) :=
    hf.smooth.continuous.comp (by fun_prop)
  exact hc.measurable.comp (B.my.prodMk (B.coord_meas s))

lemma vel_mul {s : ℝ} (hs : 0 ≤ s) {f : State I Θ → ℝ} (hf : Test f) (y : Θ) (k : I) :
    Integrable (fun x => vel B V k s x * f (B.Y x,B.coord s x,y)) (law B V) := by
  obtain ⟨m,hm⟩ := vel_moments (B := B) hV k 2
  have h₁ := (hm s).1
  simp only [sq_abs] at h₁
  have h₂ := state_int (B := B) hV hs (hf.pow 2) y
  exact ((memLp_two_iff_integrable_sq (vel_meas hV k s).aestronglyMeasurable).mpr h₁).integrable_mul
    ((memLp_two_iff_integrable_sq (state_meas hf y).aestronglyMeasurable).mpr h₂)

lemma pull_event {s : ℝ} (hs : 0 ≤ s) {A : Set Ω} (hA : MeasurableSet[past B s] A)
    {f : State I Θ → ℝ} (hf : Test f) (hb : Blind f) (y : Θ) (k : I) :
    (∫ x in A, M.r s k * (B.Y x k - B.coord s x k) * f (B.Y x,B.coord s x,y) ∂law B V) =
      -∫ x in A, vel B V k s x * f (B.Y x,B.coord s x,y) ∂law B V := by
  have hp := probability (B := B) hV
  let h := fun x => f (B.Y x,B.coord s x,y)
  have hh : StronglyMeasurable[past B s] h := by
    have he : h = fun x => f (0,B.coord s x,y) := funext fun x => hb _ _ _
    have hc : Continuous (fun z : I → ℝ => f (0,z,y)) := hf.smooth.continuous.comp (by fun_prop)
    rw [he]
    exact (hc.measurable.comp (coord_past B hs le_rfl)).stronglyMeasurable
  let E := fun x => M.r s k * (B.Y x k - B.coord s x k) + vel B V k s x
  have hx : Test (fun x : I → ℝ => x k) :=
    test_of (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k) fun _ => rfl
  have i₁ : Integrable (fun x => M.r s k * (B.Y x k - B.coord s x k)) (law B V) :=
    ((terminal_int (B := B) hV hx).sub (coord_int hV hs k)).const_mul _
  have hE : Integrable E (law B V) := i₁.add (vel_int hV k s)
  have hz : (fun _ => (0:ℝ)) =ᵐ[law B V] (law B V)[E|past B s] :=
    ae_eq_condExp_of_forall_setIntegral_eq (past_le B s) hE (fun _ _ _ => integrableOn_zero)
      (fun A hA _ => by
        have h₁ : (∫ x in A, E x ∂law B V) =
            (∫ x in A, M.r s k * (B.Y x k - B.coord s x k) ∂law B V) + ∫ x in A, vel B V k s x ∂law B V :=
          integral_add i₁.integrableOn (vel_int hV k s).integrableOn
        rw [h₁,pull hV hs hA k]; simp) aestronglyMeasurable_const
  have j₁ : Integrable (fun x => M.r s k * (B.Y x k - B.coord s x k) * f (B.Y x,B.coord s x,y)) (law B V) :=
    state_int (B := B) hV hs (((Test.const (M.r s k)).mul ((field_test k).sub (coord_test k))).mul hf) y
  have j₂ := vel_mul (B := B) hV hs hf y k
  have hprod : Integrable (h * E) (law B V) := by
    refine (j₁.add j₂).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply,Pi.mul_apply,h,E]; ring
  have hm := condExp_mul_of_stronglyMeasurable_left hh hprod hE
  have hset := setIntegral_condExp (past_le B s) hprod hA
  have h0 : (∫ x in A, (h * E) x ∂law B V) = 0 := by
    rw [← hset]
    refine (integral_congr_ae (ae_restrict_of_ae ?_)).trans (integral_zero _ _)
    filter_upwards [hm,hz] with x h₁ h₂
    rw [h₁,Pi.mul_apply,← h₂,mul_zero]
  have hs' : (∫ x in A, (h * E) x ∂law B V) =
      (∫ x in A, M.r s k * (B.Y x k - B.coord s x k) * f (B.Y x,B.coord s x,y) ∂law B V) +
        ∫ x in A, vel B V k s x * f (B.Y x,B.coord s x,y) ∂law B V := by
    rw [← integral_add j₁.integrableOn j₂.integrableOn]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply,h,E]; ring
  rw [hs'] at h0
  exact eq_neg_of_add_eq_zero_left h0

lemma rate_int {s : ℝ} (hs : 0 ≤ s) {f : State I Θ → ℝ} (hf : Test f) (v y : Θ) :
    Integrable (rate B V f s v y) (law B V) :=
  (((integrable_finsetSum _ fun k _ => (state_int hV hs ((hf.dir (axis k)).dir (axis k)) y).const_mul _
    ).div_const 2).add (state_int hV hs (hf.dir _) y)).sub
      (integrable_finsetSum _ fun k _ => vel_mul hV hs (hf.dir (axis k)) y k)

theorem gen_rate {s : ℝ} (hs : 0 ≤ s) {A : Set Ω} (hA : MeasurableSet[past B s] A)
    {f : State I Θ → ℝ} (hf : Test f) (hb : Blind f) (v y : Θ) :
    (∫ x in A, gen M f s v (B.Y x,B.coord s x,y) ∂law B V) = ∫ x in A, rate B V f s v y x ∂law B V := by
  have hp := probability (B := B) hV
  have j₁ (k : I) (_ : k ∈ Finset.univ) : IntegrableOn (fun x => M.r s k * (B.Y x k - B.coord s x k) *
      D (axis k) f (B.Y x,B.coord s x,y)) A (law B V) := (state_int (B := B) hV hs
    (((Test.const (M.r s k)).mul ((field_test k).sub (coord_test k))).mul (hf.dir (axis k))) y).integrableOn
  have j₂ (k : I) (_ : k ∈ Finset.univ) : IntegrableOn (fun x => vel B V k s x *
      D (axis k) f (B.Y x,B.coord s x,y)) A (law B V) := (vel_mul hV hs (hf.dir (axis k)) y k).integrableOn
  let R := fun x => (∑ k, M.r s k ^ 2 * D (axis k) (D (axis k) f) (B.Y x,B.coord s x,y)) / 2 +
    D (0,0,v) f (B.Y x,B.coord s x,y)
  have hR : IntegrableOn R A (law B V) :=
    (((integrable_finsetSum _ fun k _ => (state_int hV hs ((hf.dir (axis k)).dir (axis k)) y).const_mul _
      ).div_const 2).add (state_int hV hs (hf.dir _) y)).integrableOn
  have e₁ : (∫ x in A, gen M f s v (B.Y x,B.coord s x,y) ∂law B V) =
      (∑ k, ∫ x in A, M.r s k * (B.Y x k - B.coord s x k) * D (axis k) f (B.Y x,B.coord s x,y) ∂law B V) +
        ∫ x in A, R x ∂law B V := by
    rw [← integral_finsetSum _ j₁,← integral_add (integrable_finsetSum _ j₁) hR]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [gen,R]; ring
  have e₂ : (∫ x in A, rate B V f s v y x ∂law B V) = (∫ x in A, R x ∂law B V) -
      ∑ k, ∫ x in A, vel B V k s x * D (axis k) f (B.Y x,B.coord s x,y) ∂law B V := by
    rw [← integral_finsetSum _ j₂,← integral_sub hR (integrable_finsetSum _ j₂)]
    rfl
  rw [e₁,e₂,sub_eq_add_neg,← Finset.sum_neg_distrib,add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => pull_event hV hs hA (hf.dir _) (hb.dir hf k) y k

/-- The Itô formula on past events. -/
theorem evolve_past {θ : ℝ → Θ} {v : Θ} {t s : ℝ} (ht : 0 ≤ t) (hs : t < s) {A : Set Ω}
    (hA : MeasurableSet[past B t] A) {f : State I Θ → ℝ} (hf : Test f) (hb : Blind f)
    (hθ : HasDerivAt θ v s) :
    HasDerivAt (fun s => ∫ x in A, f (B.Y x,B.coord s x,θ s) ∂law B V)
      (∫ x in A, rate B V f s v (θ s) x ∂law B V) s := by
  rw [← gen_rate hV (ht.trans hs.le) (past_mono B hs.le A hA) hf hb]
  exact evolve_deriv hV ht hs (past_le_full B t A hA) hf hθ

/-- At time zero the formula holds from the right. -/
theorem evolve_start {f : State I ℝ → ℝ} (hf : Test f) (hb : Blind f) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∫ x, f (B.Y x,B.coord s x,(0:ℝ)) ∂law B V)
      (∫ x, rate B V f t 0 0 x ∂law B V) (Ici 0) t := by
  have hd (s : ℝ) (hs : 0 < s) := evolve_past (B := B) (θ := fun _ => (0:ℝ)) hV le_rfl hs
    (A := univ) MeasurableSet.univ hf hb (hasDerivAt_const s (0:ℝ))
  simp only [Measure.restrict_univ] at hd
  rcases ht.eq_or_lt with rfl | ht
  · have hc := evolve_cont (B := B) (θ := fun _ => (0:ℝ)) hV le_rfl (A := univ) MeasurableSet.univ hf
      continuousOn_const
    simp only [Measure.restrict_univ] at hc
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      ((hc 0 self_mem_Ici).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
    have hr (s : ℝ) (hs : 0 ≤ s) : (∫ x, rate B V f s 0 0 x ∂law B V) =
        (∑ k, M.r s k * ∫ x, (B.Y x k - B.coord s x k) * D (axis k) f (B.Y x,B.coord s x,0) ∂law B V) +
          (∑ k, M.r s k ^ 2 * ∫ x, D (axis k) (D (axis k) f) (B.Y x,B.coord s x,0) ∂law B V)/2 := by
      have h := gen_rate (B := B) hV hs (A := univ) MeasurableSet.univ hf hb 0 0
      simp only [Measure.restrict_univ] at h
      rw [← h]
      have j₁ (k : I) (_ : k ∈ Finset.univ) : Integrable (fun x => M.r s k * ((B.Y x k - B.coord s x k) *
          D (axis k) f (B.Y x,B.coord s x,0))) (law B V) := (state_int (B := B) hV hs
        (((field_test k).sub (coord_test k)).mul (hf.dir (axis k))) 0).const_mul _
      have j₂ (k : I) (_ : k ∈ Finset.univ) : Integrable (fun x => M.r s k ^ 2 *
          D (axis k) (D (axis k) f) (B.Y x,B.coord s x,0)) (law B V) :=
        (state_int (B := B) hV hs ((hf.dir (axis k)).dir (axis k)) 0).const_mul _
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ j₁,← integral_finsetSum _ j₂,← integral_div,
        ← integral_add (integrable_finsetSum _ j₁) ((integrable_finsetSum _ j₂).div_const 2)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have h0 : D ((0:I → ℝ),(0:I → ℝ),(0:ℝ)) f (B.Y x,B.coord s x,0) = 0 := by unfold D; exact map_zero _
      simp only [gen,h0,add_zero,mul_assoc]
    have hcont : ContinuousOn (fun s => ∫ x, rate B V f s 0 0 x ∂law B V) (Ici 0) := by
      refine ContinuousOn.congr ?_ fun s hs => hr s hs
      have hrk (k : I) : ContinuousOn (fun s => M.r s k) (Ici 0) := fun s hs =>
        (M.r_deriv hs k).continuousAt.continuousWithinAt
      have c₁ (k : I) := evolve_cont (B := B) (θ := fun _ => (0:ℝ)) hV le_rfl (A := univ) MeasurableSet.univ
        (((field_test k).sub (coord_test k)).mul (hf.dir (axis k))) continuousOn_const
      have c₂ (k : I) := evolve_cont (B := B) (θ := fun _ => (0:ℝ)) hV le_rfl (A := univ) MeasurableSet.univ
        ((hf.dir (axis k)).dir (axis k)) continuousOn_const
      simp only [Measure.restrict_univ] at c₁ c₂
      exact (continuousOn_finsetSum _ fun k _ => (hrk k).mul (c₁ k)).add
        ((continuousOn_finsetSum _ fun k _ => ((hrk k).pow 2).mul (c₂ k)).div_const 2)
    refine (((hcont 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hd s hs).deriv.symm
  · exact (hd t ht).hasDerivWithinAt

end Ordered.Profile.Built.FlowPath
end
