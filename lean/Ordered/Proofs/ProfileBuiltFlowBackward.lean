-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowPolynomial

/-! The backward equation for the gradient: the Itô formula of the gradient
polynomial from time t to infinity, given the past. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Profile.Built.FlowSite
open ScaleEvolution Thermal FlowPath Collars

variable {k : ℕ} {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}

/-- The propagator as a parameter of the test, and its motion in each mode. -/
def prop (M : Modes' k) (s : ℝ) : Ker k := fun p q => M.kernel s p q
def tilt' (M : Modes' k) (l : Fin k) : Ker k := fun p q => M.b l p * M.b l q

lemma prop_deriv (M : Modes' k) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (prop M) (-∑ l, M.r s l ^ 2 • tilt' M l) s := by
  refine hasDerivAt_pi.mpr fun p => hasDerivAt_pi.mpr fun q => ?_
  have h : HasDerivAt (fun s => ∑ l, M.r s l * M.b l p * M.b l q)
      (∑ l, -(M.r s l ^ 2) * M.b l p * M.b l q) s :=
    HasDerivAt.fun_sum fun l _ => ((M.r_deriv hs l).mul_const _).mul_const _
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tilt',← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma prop_limit (M : Modes' k) : Tendsto (prop M) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun q => ?_
  have hr (l) : Tendsto (fun s => M.r s l * M.b l p * M.b l q) atTop (𝓝 0) := by
    have h : Tendsto (fun s => M.r s l) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := M.mass l)).add_atTop tendsto_id).inv_tendsto_atTop
    simpa using (h.mul_const (M.b l p)).mul_const (M.b l q)
  have h := tendsto_finsetSum Finset.univ fun l _ => hr l
  rw [Finset.sum_const_zero] at h
  exact h

lemma prop_symm (M : Modes' k) (s : ℝ) (i j : Fin k) : prop M s j i = prop M s i j := M.symmetric s i j

lemma scaled_eq (F : FlowModes.Frame G.w L T) (κ β : Fin k → ℝ)
    (hT : ∀ s ≥ 0, ∀ i j, T s i j = T s j i) {t : ℝ} (ht : 1 ≤ t) :
    scaled G T κ β hT t = withKernel G κ β (prop F.M (t-1)) (prop_symm F.M (t-1)) := by
  have h : freeResolvent T t = prop F.M (t-1) := by
    funext p q
    have := F.kernel (t-1) (sub_nonneg.mpr ht) p q
    rw [add_sub_cancel] at this
    exact this.symm
  unfold scaled withKernel
  congr 1

variable {F : FlowModes.Frame G.w L T} (κ β : Fin k → ℝ)
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Input F.M μ}

/-- The drift of the gradient polynomial in the form of the backward equation. -/
theorem backward_rate (hκ : ∀ i, 0 < κ i) (hT : ∀ s ≥ 0, ∀ i j, T s i j = T s j i) {t : ℝ} (ht : 1 ≤ t)
    (i : Fin k) (x : Ω) : let S := scaled G T κ β hT t
    S.deriv₂ i (pathX F B t x i) * (∑ l, G.w l * square G T t i l *
      (pathg F κ β B t x l - Polynomial.p S (pathX F B t x) l)) +
      Polynomial.hessian S (pathX F B t x) (fun j => ∑ l, G.w l * square G T t j l * pathg F κ β B t x l) i =
    -∑ l, F.M.r (t-1) l ^ 2 * part B (well G κ β F.M) (prop F.M) (tilt' F.M) (gradState G κ β F.M i) l (t-1) x := by
  intro S
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  have hS : S = withKernel G κ β (prop F.M (t-1)) (prop_symm F.M (t-1)) := scaled_eq F κ β hT ht
  have hX : pathX F B t x = F.M.synth (B.coord (t-1) x) := by unfold pathX; rw [max_eq_right hs]
  let c := fun l => F.M.r (t-1) l ^ 2 * FlowPath.slope B (well G κ β F.M) l (t-1) x
  have hE : (fun j => ∑ l, G.w l * square G T t j l * pathg F κ β B t x l) = fun a => ∑ l, c l * F.M.b l a := by
    funext a
    rw [velocity κ β hκ ht,synth_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold vel c
    rw [max_eq_right hs]
  have hp (l : Fin k) : part B (well G κ β F.M) (prop F.M) (tilt' F.M) (gradState G κ β F.M i) l (t-1) x =
      S.deriv₂ i (pathX F B t x i) * (∑ j, G.w j * (F.M.b l i * F.M.b l j) * Polynomial.p S (pathX F B t x) j) -
        FlowPath.slope B (well G κ β F.M) l (t-1) x *
          (S.deriv₂ i (pathX F B t x i) * F.M.b l i + Polynomial.hessian S (pathX F B t x) (F.M.b l) i) := by
    have h₁ := grad_heat G κ β F.M i l (prop F.M (t-1)) (prop_symm F.M (t-1)) (B.Y x) (B.coord (t-1) x)
    have h₂ := (grad_modes G κ β F.M i l (prop F.M (t-1)) (prop_symm F.M (t-1)) (B.Y x) (B.coord (t-1) x)).1
    rw [hX,hS]
    unfold part spot
    rw [max_eq_right hs]
    dsimp only at h₁ h₂
    rw [h₂]
    congr 1
  simp_rw [hp]
  rw [hE,← hessian_linear]
  have e₁ : (∑ l, G.w l * square G T t i l * (pathg F κ β B t x l - Polynomial.p S (pathX F B t x) l)) =
      (∑ l, c l * F.M.b l i) - ∑ j, G.w j * square G T t i j * Polynomial.p S (pathX F B t x) j := by
    rw [← congrFun hE i,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e₂ : (∑ j, G.w j * square G T t i j * Polynomial.p S (pathX F B t x) j) =
      ∑ l, F.M.r (t-1) l ^ 2 * ∑ j, G.w j * (F.M.b l i * F.M.b l j) * Polynomial.p S (pathX F B t x) j := by
    simp_rw [square_kernel F ht,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e₁,e₂,mul_sub,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold c
  ring

/-- Itô formula for the two polynomial gradients between t and infinity. -/
theorem path_backward (hκ : ∀ i, 0 < κ i) (hT : ∀ s ≥ 0, ∀ i j, T s i j = T s j i) {t : ℝ} (ht : 1 ≤ t)
    (i : Fin k) :
    let S := scaled G T κ β hT
    let R := fun s x j => ∑ l, G.w l * square G T s j l *
      (pathg F κ β B s x l - Polynomial.p (S s) (pathX F B s x) l)
    let E := fun s x j => ∑ l, G.w l * square G T s j l * pathg F κ β B s x l
    (inter F κ β B)[fun x => Polynomial.p (final G κ β) (B.Φ x) i + Polynomial.r (final G κ β) (B.Φ x) i -
      (Polynomial.p (S t) (pathX F B t x) i + Polynomial.r (S t) (pathX F B t x) i) +
      ∫ s in Ioi t, ((S s).deriv₂ i (pathX F B s x i) * R s x i +
        Polynomial.hessian (S s) (pathX F B s x) (E s x) i) | past B (t-1)] =ᵐ[inter F κ β B] 0 := by
  intro S R E
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  have hW := well_valid G κ β hκ F.M
  have h := evolve_return (B := B) hW (θ := prop F.M) (w := 0)
    (fun s hs => (prop_deriv F.M hs).continuousAt.continuousWithinAt) (prop_limit F.M) (tilt' F.M)
    (fun s hs => prop_deriv F.M hs.le) (grad_test G κ β F.M i) (grad_blind G κ β F.M i) hs
  refine EventuallyEq.trans (Eq.eventuallyEq ?_) h
  congr 1
  funext x
  let N := fun s => ∑ l, F.M.r s l ^ 2 *
    part B (well G κ β F.M) (prop F.M) (tilt' F.M) (gradState G κ β F.M i) l s x
  have e₁ : gradState G κ β F.M i (B.Y x,B.Y x,0) =
      Polynomial.p (final G κ β) (B.Φ x) i + Polynomial.r (final G κ β) (B.Φ x) i := rfl
  have e₂ : gradState G κ β F.M i (B.Y x,B.coord (t-1) x,prop F.M (t-1)) =
      Polynomial.p (S t) (pathX F B t x) i + Polynomial.r (S t) (pathX F B t x) i := by
    unfold S
    rw [scaled_eq F κ β hT ht]
    unfold pathX
    rw [max_eq_right hs]
    exact grad_eq G κ β _ (prop_symm F.M (t-1)) _ i
  have e₃ : (∫ s in Ioi t, ((S s).deriv₂ i (pathX F B s x i) * R s x i +
      Polynomial.hessian (S s) (pathX F B s x) (E s x) i)) = -∫ s in Ioi (t-1), N s := by
    have h₁ : (∫ s in Ioi t, ((S s).deriv₂ i (pathX F B s x i) * R s x i +
        Polynomial.hessian (S s) (pathX F B s x) (E s x) i)) = ∫ s in Ioi t, -N (s-1) :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs' =>
        backward_rate κ β hκ hT (ht.trans (le_of_lt hs')) i x
    rw [h₁,integral_neg,← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
      ← integral_sub_right_eq_self (fun s => (Ioi (t-1)).indicator N s) 1]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [indicator,mem_Ioi,sub_lt_sub_iff_right]
  rw [e₁,e₂,e₃,sub_eq_add_neg _ (∫ s in Ioi (t-1), _)]

end Ordered.Profile.Built.FlowSite
end
