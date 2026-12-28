-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowMoments
public import Ordered.Proofs.ProfileBuiltFlowPull

/-! The Itô formula in expectation and the limit at infinite time, for
polynomials of the field on the sites. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Profile.Built.FlowSite
open ScaleEvolution Thermal FlowPath Collars

variable {k : ℕ} {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}

/-- A polynomial of the field at the present position. -/
def polyState (M : Modes' k) (f : MvPolynomial (Fin k) ℝ) (z : State (Fin k) ℝ) : ℝ :=
  f.eval (M.synth z.2.1)

lemma site_D (M : Modes' k) (l i : Fin k) (z : State (Fin k) ℝ) :
    D (axis l) (fun z : State (Fin k) ℝ => M.synth z.2.1 i) z = M.b l i := by
  have h := D_affine (f := fun z : State (Fin k) ℝ => M.synth z.2.1 i) (g := fun t : ℝ => t * M.b l i)
    (state_site M i).diff (by fun_prop) (x := z) (v := axis l)
    (y := (0:ℝ)) (w := 1)
  have hs : D (axis l) (fun z : State (Fin k) ℝ => M.synth z.2.1 i - M.synth z.2.1 i) z = 0 := by
    simp only [sub_self]; rw [Test.D_const]
  have hl := line (fun z : State (Fin k) ℝ => M.synth z.2.1 i) (state_site M i).diff z (axis l)
  refine hl.unique ?_
  have he : (fun t : ℝ => M.synth (z + t • axis (Θ := ℝ) l).2.1 i) =
      fun t => M.synth z.2.1 i + t * M.b l i := by
    funext t
    exact synth_line M z.2.1 l t i
  rw [he]
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (M.b l i)).const_add (M.synth z.2.1 i)

theorem poly_facts (M : Modes' k) (f : MvPolynomial (Fin k) ℝ) : Test (polyState M f) ∧
    ∀ l z, D (axis l) (polyState M f) z =
      ∑ i, M.b l i * (MvPolynomial.pderiv i f).eval (M.synth z.2.1) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have he : polyState M (MvPolynomial.C a) = fun _ => a := by funext z; simp [polyState]
    rw [he]
    refine ⟨Test.const a,fun l z => ?_⟩
    rw [Test.D_const]
    simp
  | add p q hp hq =>
    have he : polyState M (p+q) = fun z => polyState M p z + polyState M q z := by
      funext z; simp [polyState]
    rw [he]
    refine ⟨hp.1.add hq.1,fun l z => ?_⟩
    rw [hp.1.D_add hq.1]
    simp only [hp.2,hq.2,map_add,mul_add,Finset.sum_add_distrib]
  | mul_X p j hp =>
    have he : polyState M (p * MvPolynomial.X j) = fun z => polyState M p z * M.synth z.2.1 j := by
      funext z; simp [polyState]
    rw [he]
    refine ⟨hp.1.mul (state_site M j),fun l z => ?_⟩
    rw [hp.1.D_mul (state_site M j)]
    simp only [hp.2,site_D,Derivation.leibniz,smul_eq_mul,map_add,map_mul,MvPolynomial.eval_X,
      MvPolynomial.pderiv_X,mul_add,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp [polyState]; ring
      · intro i _ hi
        simp [Pi.single_apply,Ne.symm hi]
      · simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

lemma poly_blind (M : Modes' k) (f : MvPolynomial (Fin k) ℝ) : Blind (polyState M f) := fun _ _ _ => rfl

theorem poly_second (M : Modes' k) (f : MvPolynomial (Fin k) ℝ) (l : Fin k) (z : State (Fin k) ℝ) :
    D (axis l) (D (axis l) (polyState M f)) z =
      ∑ i, ∑ j, M.b l i * M.b l j * (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)).eval (M.synth z.2.1) := by
  let q : MvPolynomial (Fin k) ℝ := ∑ i, MvPolynomial.C (M.b l i) * MvPolynomial.pderiv i f
  have he : D (axis l) (polyState M f) = polyState M q := by
    funext z
    rw [(poly_facts M f).2]
    simp [polyState,q,map_sum]
  rw [he,(poly_facts M q).2]
  have hd (j) : MvPolynomial.pderiv j q =
      ∑ i, MvPolynomial.C (M.b l i) * MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
    unfold q
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => MvPolynomial.pderiv_C_mul
  simp_rw [hd,map_sum,map_mul,MvPolynomial.eval_C,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {F : FlowModes.Frame G.w L T} (κ β : Fin k → ℝ)
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Input F.M μ}

lemma square_kernel (F : FlowModes.Frame G.w L T) {t : ℝ} (ht : 1 ≤ t) (i j : Fin k) :
    square G T t i j = ∑ l, F.M.r (t-1) l ^ 2 * F.M.b l i * F.M.b l j := by
  have h := F.square (sub_nonneg.mpr ht) i j
  rw [add_sub_cancel] at h
  exact h

variable (hκ : ∀ i, 0 < κ i)
include hκ

theorem path_ito (f : MvPolynomial (Fin k) ℝ) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivWithinAt (fun s => ∫ x, f.eval (pathX F B s x) ∂inter F κ β B)
      (∫ x, ((∑ i, ∑ j, square G T t i j * (((f.pderiv i).pderiv j).eval (pathX F B t x))) / 2 -
        ∑ i, (∑ j, G.w j * square G T t i j * pathg F κ β B t x j) *
          ((f.pderiv i).eval (pathX F B t x))) ∂inter F κ β B) (Ici 1) t := by
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  have hW := well_valid G κ β hκ F.M
  have h := evolve_start (B := B) hW (poly_facts F.M f).1 (poly_blind F.M f) hs
  have hsub : HasDerivWithinAt (fun s : ℝ => s-1) 1 (Ici 1) t := ((hasDerivAt_id' t).sub_const 1).hasDerivWithinAt
  have hc := h.scomp t hsub (fun s hs => sub_nonneg.mpr hs)
  rw [one_smul] at hc
  have hv : (∫ x, FlowPath.rate B (well G κ β F.M) (polyState F.M f) (t-1) 0 0 x ∂law B (well G κ β F.M)) =
      ∫ x, ((∑ i, ∑ j, square G T t i j * (((f.pderiv i).pderiv j).eval (pathX F B t x))) / 2 -
        ∑ i, (∑ j, G.w j * square G T t i j * pathg F κ β B t x j) *
          ((f.pderiv i).eval (pathX F B t x))) ∂inter F κ β B := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h0 : D ((0:Fin k → ℝ),(0:Fin k → ℝ),(0:ℝ)) (polyState F.M f) (B.Y x,B.coord (t-1) x,0) = 0 := by
      unfold D; exact map_zero _
    have hX : pathX F B t x = F.M.synth (B.coord (t-1) x) := by unfold pathX; rw [max_eq_right hs]
    simp only [FlowPath.rate,h0,add_zero,poly_second,(poly_facts F.M f).2,velocity κ β hκ ht,hX]
    congr 1
    · congr 1
      simp_rw [square_kernel F ht,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp_rw [synth_apply,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hv] at hc
  refine hc.congr (fun s hs' => ?_) ?_
  · simp only [Function.comp_apply,polyState,pathX,max_eq_right (sub_nonneg.mpr hs')]
  · simp only [Function.comp_apply,polyState,pathX,max_eq_right hs]

theorem path_limit (f : MvPolynomial (Fin k) ℝ) :
    Tendsto (fun s => ∫ x, f.eval (pathX F B s x) ∂inter F κ β B) atTop
      (𝓝 (∫ x, f.eval (B.Φ x) ∂inter F κ β B)) := by
  have hW := well_valid G κ β hκ F.M
  have h := evolve_limit (B := B) (θ := fun _ => (0:ℝ)) hW le_rfl (A := univ) MeasurableSet.univ
    (poly_facts F.M f).1 tendsto_const_nhds
  simp only [Measure.restrict_univ] at h
  have hc := h.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  simp only [Function.comp_apply,id_eq,polyState,pathX,← sub_eq_add_neg,max_eq_right (sub_nonneg.mpr hs)]

end Ordered.Profile.Built.FlowSite
end
