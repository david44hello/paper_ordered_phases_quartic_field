-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltTorusHeat
public import Ordered.Proofs.ProfileBuiltDyadicSites

/-! Exact scaling of the circle walk and of the line walk. It carries the estimates for side one to every side, with a constant which depends on the side only, and it gives the covariance of a torus of any side. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology Classical
namespace Ordered.Profile.Built.Short
open Collars Thermal Rectangular Dyadic

variable {N : ℕ} [NeZero N] {ε u H : ℝ}

theorem walk_scale (hH : 0 < H) (ε s : ℝ) (x y : ZMod N) :
    TimeWalk.heat (ε/H) ((H⁻¹)^2*s) x y = H * TimeWalk.heat ε s x y := by
  have hg : TimeWalk.generator N (ε/H) = H^2 • TimeWalk.generator N ε := by
    ext f z
    change _ = H^2 * TimeWalk.generator N ε f z
    rw [TimeWalk.generator_apply,TimeWalk.generator_apply]
    field_simp
  have hf : TimeWalk.flow (N := N) (ε/H) ((H⁻¹)^2*s) = TimeWalk.flow ε s := by
    unfold TimeWalk.flow
    rw [hg,smul_smul]
    congr 2
    field_simp
  have hs : TimeWalk.spike (ε/H) y = H • TimeWalk.spike ε y := by
    funext z
    simp only [TimeWalk.spike,Pi.smul_apply,smul_eq_mul]
    split_ifs
    · rw [inv_div]; ring
    · ring
  unfold TimeWalk.heat
  rw [hf,hs,map_smul]
  rfl

theorem line_scale (hH : 0 < H) (he : 0 < ε) {s : ℝ} (hs : 0 ≤ s) (m : ℤ) :
    LineWalk.heat (ε/H) ((H⁻¹)^2*s) m = H * LineWalk.heat ε s m := by
  have h1 := LineWalk.cyclic_limit LineWalk.stages (div_pos he hH)
    (show 0 ≤ (H⁻¹)^2*s by positivity) m
  have h2 := (LineWalk.cyclic_limit LineWalk.stages he hs m).const_mul H
  exact tendsto_nhds_unique h1 (h2.congr fun i => (walk_scale hH ε s _ _).symm)

/-- The loss for a small side. -/
def cost (H : ℝ) : ℝ := 1 + H⁻¹

theorem cost_one (hH : 0 < H) : 1 ≤ cost H := by
  have := (inv_pos.mpr hH).le
  unfold cost; linarith

theorem unit_shape (hH : 0 < H) (h : side H N ε) : Shape N N N (ε/H) := by
  have hp : 1 ≤ (N:ℝ)*(ε/H) := by rw [← mul_div_assoc,h.2.2,div_self hH.ne']
  exact ⟨h.1,h.1,h.1,div_pos h.2.1 hH,hp,hp,hp⟩

theorem root_scale (hH : 0 < H) (hu : 0 < u) : (√((H⁻¹)^2*u))⁻¹ = H * (√u)⁻¹ := by
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (inv_pos.mpr hH).le,mul_inv,inv_inv]

theorem walk_diagonal (hH : 0 < H) (h : side H N ε) (hu : 0 < u) (x y : ZMod N) :
    TimeWalk.heat ε u x y ≤ 3*cost H*(1+(√u)⁻¹) := by
  have P := unit_shape hH h
  have h1 := TimeWalk.diagonal P.n P.step P.hp (show 0 < (H⁻¹)^2*u by positivity) x y
  rw [walk_scale hH,root_scale hH hu,← le_div_iff₀' hH] at h1
  refine h1.trans ?_
  have hi := inv_pos.mpr hH
  have ht : 0 < (√u)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hu)
  have e : 3*(1+H*(√u)⁻¹)/H = 3*(H⁻¹+(√u)⁻¹) := by field_simp
  rw [e]
  unfold cost
  nlinarith [mul_pos hi ht]

theorem heat_error (hH : 0 < H) (h : side H N ε) (hu : 0 < u) (x : Cell N N N) :
    Rectangular.kernel ε u 0 x - small ε u (lift x 0).1 (lift x 0).2.1 (lift x 0).2.2 ∈
      Icc 0 (cost H^5 * (3 * (16*u*(6*(1+(√u)⁻¹)) * (512*(1+u⁻¹))))) := by
  have P := unit_shape hH h
  have h1 := P.heat_error (show 0 < (H⁻¹)^2*u by positivity) x
  have e1 : Rectangular.kernel (ε/H) ((H⁻¹)^2*u) 0 x = H^3 * Rectangular.kernel ε u 0 x := by
    simp only [Rectangular.kernel,prodHeat,walk_scale hH]
    ring
  have e2 : small (ε/H) ((H⁻¹)^2*u) (lift x 0).1 (lift x 0).2.1 (lift x 0).2.2 =
      H^3 * small ε u (lift x 0).1 (lift x 0).2.1 (lift x 0).2.2 := by
    simp only [small,line_scale hH h.2.1 hu.le]
    ring
  rw [e1,e2,← mul_sub,root_scale hH hu] at h1
  have h3 : 0 < H^3 := by positivity
  refine ⟨nonneg_of_mul_nonneg_right h1.1 h3,?_⟩
  have h2 := (le_div_iff₀' h3).mpr h1.2
  refine h2.trans ?_
  have hi := inv_pos.mpr hH
  have ht : 0 < (√u)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hu)
  have hv := inv_pos.mpr hu
  have e : 3*(16*((H⁻¹)^2*u)*(6*(1+H*(√u)⁻¹))*(512*(1+((H⁻¹)^2*u)⁻¹)))/H^3 =
      3*16*6*512*u*((H⁻¹)^2*(H⁻¹+(√u)⁻¹)*((H⁻¹)^2+u⁻¹)) := by
    field_simp
  rw [e]
  have hc := cost_one hH
  have hc0 : 0 ≤ cost H := by linarith
  have b1 : H⁻¹ ≤ cost H := by unfold cost; linarith
  have b2 : (H⁻¹)^2 ≤ cost H^2 := pow_le_pow_left₀ hi.le b1 2
  have b3 : H⁻¹+(√u)⁻¹ ≤ cost H*(1+(√u)⁻¹) := by nlinarith
  have b4 : (H⁻¹)^2+u⁻¹ ≤ cost H^2*(1+u⁻¹) := by nlinarith [one_le_pow₀ (n := 2) hc]
  calc
    _ ≤ 3*16*6*512*u*(cost H^2*(cost H*(1+(√u)⁻¹))*(cost H^2*(1+u⁻¹))) := by gcongr
    _ = _ := by ring

omit [NeZero N] in
theorem kernel_cont [NeZero N] (ε : ℝ) (x : Cell N N N) :
    Continuous fun u => Rectangular.kernel ε u 0 x := by
  have h (a b : ZMod N) : Continuous fun u => TimeWalk.heat ε u a b :=
    continuous_iff_continuousAt.mpr fun u => (TimeWalk.heat_deriv ε a b u).continuousAt
  exact (h _ _).mul ((h _ _).mul (h _ _))

theorem kernel_integrable (hN : 2 ≤ N) (he : 0 < ε) (x : Cell N N N) :
    IntegrableOn (fun u => exp (-1*u) * Rectangular.kernel ε u 0 x) (Ioi (0:ℝ)) := by
  have hc := kernel_cont ε x
  refine ((exp_neg_integrableOn_Ioi 0 one_pos).mul_const (ε⁻¹*(ε⁻¹*ε⁻¹))).mono'
    (by fun_prop : Continuous fun u => exp (-1*u) * Rectangular.kernel ε u 0 x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : (0:ℝ) ≤ u := le_of_lt hu
  have h0 (a : ZMod N) := TimeWalk.heat_nonneg he hu' (0 : ZMod N) a
  have h1 (a : ZMod N) : TimeWalk.heat ε u (0 : ZMod N) a ≤ ε⁻¹ := TimeWalk.heat_le_inv hN he hu' 0 a
  have hi := (inv_pos.mpr he).le
  have h2 : 0 ≤ Rectangular.kernel ε u 0 x := mul_nonneg (h0 _) (mul_nonneg (h0 _) (h0 _))
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le h2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h1 _) (mul_le_mul (h1 _) (h1 _) (h0 _) hi)
    (mul_nonneg (h0 _) (h0 _)) hi) (exp_pos _).le

/-- The covariance of a cubic torus of any side. -/
theorem covariance {k m : ℕ} {G : Collars.Grid (Fin k)} {E : Reference}
    {label : Fin k ≃ Collars.Site (2*m)} [NeZero (2*m)] (T : CubicTorus G E m label ε) (hH : 0 < H)
    (hs : ((2*m:ℕ):ℝ)*ε = H) (i j : Fin k) :
    G.C i j = periodic ε (place label i - place label j) := by
  have hG := Dyadic.valid T
  have hS := torus_semigroup T hH hs
  let D : ScaleEvolution.Physical.Data (Fin k) (max 1 (H^3)) (torusHeat H) 1 := {
    G := Dyadic.mesh G label ε
    valid := hG
    heat := by convert hS
    k _ := 1
    residual _ := 0
    lower := one_pos
    lam _ := le_rfl
    upper _ := le_max_left _ _
    mass _ := by rw [abs_zero]; exact zero_le_one.trans (le_max_left _ _)
    vol := by
      refine (Dyadic.total T).trans_le ?_
      rw [hs]
      exact le_max_right _ _
    energy := by simp [Charts.Mesh.energy,Charts.Mesh.form] }
  have h := (match_free T.free D rfl (fun _ _ _ => rfl)).2
  have h1 := hG.free_eq hS
  rw [h]
  change hG.C i j = _
  rw [← h1,← translation T.step]
  unfold freeResolvent
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  refine congrArg (Real.exp (-1*s) * ·) ?_
  rw [(torus_kernel T hH hs s i j).1]
  simp only [Rectangular.kernel,prodHeat,walk_scale hH]
  field_simp

end Ordered.Profile.Built.Short
end
