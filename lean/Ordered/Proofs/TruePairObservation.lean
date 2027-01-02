-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairProjection
public import Ordered.Proofs.TruePairInverse

/-! Identifying the graph side of ScaleObserved.smooth. Project a heat
trajectory in a common normed space onto the graph, then take its Laplace
integral. All statements use only the heat semigroup at positive times. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
open Ordered.TruePair.Block
namespace Projection

variable {I V Ω : Type} [Fintype I] {g : Model I} (b : Block.Path g)
  {p : Heat g} {q : ℝ}

/-- The resolvent in the heat-equation convention. Its time integral
also equals Thermal.freeResolvent at mass 1+q. -/
theorem resolvent (he : HeatEquation p) (hq : 1 ≤ q) (i j : I) :
    let f := fun t => Real.exp (-(1+q)*t) * p.H t i j
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) = b.C q i j := by
  let v := 1+q
  have hv : 0 < v := by unfold v; linarith
  let f := fun t => Real.exp (-v*t) * p.H t i j
  let R := fun t => comp g.w (p.H t) (b.C q) i j
  let G := fun t => - Real.exp (-v*t) * R t
  have hd (t : ℝ) (ht : t ∈ Ici 0) : HasDerivAt G (f t) t := by
    have h : HasDerivAt (fun s => -v*s) (-v) t := hasDerivAt_const_mul _
    convert! h.exp.neg.mul (b.evolve he hq i j ht) using 1
    unfold f v
    simp only [Pi.neg_apply]
    ring
  have hr (t : ℝ) (ht : 0 ≤ t) : 0 ≤ R t := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (g.volume k).le (p.nonneg _ ht i k)) (b.cpos hq k j)
  have hz : R 0 = b.C q i j := by simp [R,comp,he.initial,Pair.delta,ite_mul]
  let C := ∑ k, b.C q k j
  have hu (t : ℝ) (ht : 0 ≤ t) : R t ≤ C := by
    refine Finset.sum_le_sum fun k _ =>
      mul_le_of_le_one_left (b.cpos hq _ _) (le_trans ?_ (p.stochastic t ht i).le)
    exact Finset.single_le_sum (f := fun k => g.w k * p.H t i k)
      (fun k _ => mul_nonneg (g.volume k).le (p.nonneg _ ht i k)) (Finset.mem_univ k)
  have hx : Tendsto (fun t => Real.exp (-v*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hv))
  have hlim : Tendsto G atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using hx.mul_const C)
    filter_upwards [eventually_ge_atTop 0] with t ht
    change ‖-Real.exp (-v*t) * R t‖ ≤ _
    rw [Real.norm_eq_abs,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hr _ ht))]
    exact mul_le_mul_of_nonneg_left (hu _ ht) (Real.exp_pos _).le
  have hi : IntegrableOn f (Ioi 0) := integrableOn_Ioi_deriv_of_nonneg' hd
    (fun t ht => mul_nonneg (Real.exp_pos _).le (p.nonneg t ht.out.le i j)) hlim
  exact ⟨hi,(integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hlim).trans (by simp [G,hz])⟩

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def site (g : Model I) (test : V →ₗ[ℝ] (I → ℝ)) (ht : ∀ f, square g.w (test f) ≤ ‖f‖^2)
    (i : I) : V →L[ℝ] ℝ :=
  ((LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ).comp test).mkContinuous (Real.sqrt (g.w i))⁻¹ (by
    intro f
    have hp := g.volume i
    have h := (Finset.single_le_sum (f := fun k => g.w k * (test f k)^2)
      (fun k _ => mul_nonneg (g.volume k).le (sq_nonneg _)) (Finset.mem_univ i)).trans (ht f)
    change ‖test f i‖ ≤ _
    rw [← div_eq_inv_mul,le_div_iff₀ (Real.sqrt_pos.mpr hp),Real.norm_eq_abs]
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,sq_abs,Real.sq_sqrt hp.le,mul_comm]
    exact h)

theorem projected (he : HeatEquation p) (hq : 1 ≤ q)
    (test : V →ₗ[ℝ] (I → ℝ)) (ht : ∀ f, square g.w (test f) ≤ ‖f‖^2)
    (f : V) (v : ℝ → V) {M : ℝ} (hc : ContinuousOn v (Ioi 0)) (hM : ∀ t, 0 < t → ‖v t‖ ≤ M)
    (heat : ∀ t, 0 < t → test (v t) = Real.exp (-t) • Block.act g (p.H t) (test f)) :
    test (∫ t in Ioi (0:ℝ), Real.exp (-(q*t)) • v t) = Block.act g (b.C q) (test f) := by
  have hi : IntegrableOn (fun t => Real.exp (-(q*t)) • v t) (Ioi (0:ℝ)) := by
    have ha : ContinuousOn (fun t => Real.exp (-(q*t)) • v t) (Ioi (0:ℝ)) :=
      (by fun_prop : Continuous fun t => Real.exp (-(q*t))).continuousOn.smul hc
    refine ((integrableOn_exp_mul_Ioi (by linarith : -q < 0) 0).mul_const M).mono'
      (ha.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,neg_mul]
    exact mul_le_mul_of_nonneg_left (hM t ht) (Real.exp_pos _).le
  funext i
  change site g test ht i (∫ t in Ioi (0:ℝ), Real.exp (-(q*t)) • v t) = _
  rw [← (site g test ht i).integral_comp_comm hi]
  let F (j : I) (t : ℝ) := g.w j * test f j * (Real.exp (-(1+q)*t) * p.H t i j)
  have heq : (∫ t in Ioi (0:ℝ), site g test ht i (Real.exp (-(q*t)) • v t)) =
      ∫ t in Ioi (0:ℝ), ∑ j, F j t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht' => ?_
    change test (Real.exp (-(q*t)) • v t) i = _
    rw [map_smul,heat t ht',Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    simp only [Block.act,smear,Finset.mul_sum,F,show -(1+q)*t = -(q*t) + -t by ring,
      Real.exp_add]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [heq,integral_finsetSum _ (fun j _ => (resolvent b he hq i j).1.const_mul (g.w j * test f j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,(resolvent b he hq i j).2]
  ring

theorem smooth (he : HeatEquation p) (hq : 1 ≤ q)
    (test : V →ₗ[ℝ] (I → ℝ)) (ht : ∀ f, square g.w (test f) ≤ ‖f‖^2)
    (f : V) (v : ℝ → V) {M : ℝ} (hc : ContinuousOn v (Ioi 0)) (hM : ∀ t, 0 < t → ‖v t‖ ≤ M)
    (heat : ∀ t, 0 < t → test (v t) = Real.exp (-t) • Block.act g (p.H t) (test f))
    (Φ : Ω → I → ℝ) (W : ℝ → Ω → I → ℝ) (ω : Ω) :
    let k := ∫ t in Ioi (0:ℝ), Real.exp (-(q*t)) • v t
    smear g.w (test f) (b.X Φ W q ω) =
      g.linearField test Φ (q • k) ω + g.linearField test (W q) k ω :=
  low_eq b hq test Φ W (projected b he hq test ht f v hc hM heat) ω

end Projection
end Ordered.TruePair
end
