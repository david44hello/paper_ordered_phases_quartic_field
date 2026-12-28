-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Profile

/-! Section 23. The collar comparison at the selected finite grids.
Both pressures already contain the finite stationary scalar terms. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace Ordered.Profile
open Pressure Collars

variable {R lam mu b H M x : ℝ} {B : Budget} {L : Lattices lam mu}
    {a : ℕ → ℝ} {hb : 0 < b} {hH : 0 < H}

/-- The bound does not require uniform convergence of the time mesh
as the constant varies, nor the existence of either scalar limit. -/
theorem finite_compare (T₀ : ScaleEvolution.Calculus) (J : Kernel R B)
    (hm : ∀ t ∈ Icc (1:ℝ) 5, |L.flat.bulk t| ≤ M)
    (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) (hx : x ∈ Icc (1:ℝ) 5) (hax : Tendsto a atTop (𝓝 x))
    (Z : Grids B R lam hb a) (hlo : 16*R ≤ H) (hhi : H ≤ 32*R)
    (P : Cubes L hH) (Y : Matching J L Z ha x P) :
    UpperLimit (fun i => (Z.P i).total (fun _ => a i) - (Z.P i).total (profile R) -
        contrast R (bulk L.flat R) (a i))
      (areaCost B L b M * R^2) := by
  let c := B.coef lam mu
  let U := ramp R hb
  have hR := J.K.hR
  have hr := zero_lt_one.trans_le hR
  have hs : 2 ≤ H := by linarith
  have hcmp := reverse_flat L.flat hs (eighth_nonneg Y.M Y.D) (P.W hr hb ha)
    (fun i => (Y.C i).change U (ha i)) P.step (P.uniform T₀ hs hr hb ha)
    ((P.sampling hr hb hlo ha hx hax).riemann _) (buffers Y.moment Y.separation)
  have hl := (contrast_cont R (continuous_bulk L.flat R) x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hax, Eventually.of_forall ha⟩)
  have hcurv := (abs_le.mp (U.curvature L.flat hr hx (J.control L)
    (shift_integrable L J.K U hx))).2
  have hrepl := (abs_le.mp (U.replace L.flat hr hx hm)).2
  have hsize : 2*L.flat.C*H^2 ≤ 2*L.flat.C*c^2*R^2 := by
    rw [mul_assoc (2*L.flat.C), ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hH.le (hhi.trans (mul_le_mul_of_nonneg_right B.large hr.le)) 2)
      (mul_nonneg (by norm_num) L.flat.nonneg)
  have he : curvatureCost c * R ≤ curvatureCost c * R^2 :=
    by
      have hc : 0 ≤ c := B.pos
      have := Real.log_pos (by norm_num : (1:ℝ)<5)
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by unfold curvatureCost; positivity)
  intro δ hδ
  have hd : 0 < δ/3 := by positivity
  filter_upwards [hcmp _ hd, (Y.transport T₀ hx).eventually (gt_mem_nhds (lt_add_of_pos_right _ hd)),
    hl.eventually (lt_mem_nhds (sub_lt_self _ hd))] with i hi ht hu
  change contrast R (bulk L.flat R) x - δ/3 < contrast R (bulk L.flat R) (a i) at hu
  change (Z.sample mu i).frozen - (Z.sample mu i).physical -
    contrast R (bulk L.flat R) (a i) ≤ _
  have hcollar := (Z.sample mu i).cost
  unfold areaCost comparisonCost
  unfold bulk at hu ⊢
  unfold area at hcollar hrepl hu ⊢
  unfold c at hsize he
  unfold U at hi hcurv hrepl
  linarith only [hi,ht,hu,hcollar,hsize,he,hcurv,hrepl]

end Ordered.Profile
end
