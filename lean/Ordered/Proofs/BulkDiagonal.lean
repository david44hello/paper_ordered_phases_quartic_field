-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkMaximum
public import Ordered.Proofs.BulkHeat

/-! Section 17. A sufficient graph input requiring only free heat blocks,
the mass-one resolvent identity, cell volumes comparable from below to h³,
and the coefficients of (sc:action). No interacting moment assumption
is needed for this version. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk

variable {n : ℕ} {d v z R : ℝ} {p : Parameters} {D : Finset Site}

/-- v is an upper bound for the ratio h³ / cell volume. -/
theorem heat_diagonal {ι : Type} [Fintype ι] {ref : Scale.Graph ι}
    (heat : ref.HeatBlocks d) (hv : 1 ≤ v) {i : ι} (hw : mesh n ^ 3 ≤ v * ref.w i) :
    ref.C i i ≤ (7/3*(v*d)) / mesh n := by
  have hv' : 0 ≤ v := by linarith
  have hd := heat.sizes.nonneg
  refine dyadic_diagonal (mul_nonneg hv' hd) (heat.sumC i i) (fun k => ?_) (fun k => ?_)
  · exact (heat.sup k i i).trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left hd hv) (Scale.radius_pos k).le)
  · have hrow := (Finset.single_le_sum (f := fun j => ref.w j * heat.C₁ k i j)
      (fun j _ => mul_nonneg (heat.sizes.weight j) (heat.nonneg k i j))
      (Finset.mem_univ i)).trans (heat.row k i)
    refine (mul_le_mul_of_nonneg_right hw (heat.nonneg k i i)).trans ?_
    rw [mul_assoc,mul_assoc v d]
    exact mul_le_mul_of_nonneg_left hrow hv'

/-- Quadratic coefficient in counting-measure units for (sc:action).
The factor 2 on b and 96 in the cube counterterm arise because the
density in QuarticField uses -r x² / 2. -/
def bare {ι : Type} [Fintype ι] (ref : Scale.Graph ι) (J : ι → ι → ℝ) (i : ι) :=
  (∑ j, J i j) + ref.w i * (1 - 12 * ref.lam i * ref.C i i +
    96 * ref.lam i * Scale.single ref.w (fun j => ref.lam j * ref.C i j ^ 3) + 2 * ref.b i)

/-- v controls the minimum cell volume, z the reciprocal of the
minimum quartic coupling. All three constants are at fixed R. -/
structure ScaleData (g : Graph p n D) (d v z : ℝ) where
  ref : Scale.Graph g.I
  heat : ref.HeatBlocks d
  ferro : g.Ferromagnetic
  resolvent : Pair.Resolvent g.J ref.w ref.C
  cells : ∀ i, mesh n ^ 3 ≤ v * ref.w i
  lower : ∀ i, 1 ≤ z * ref.lam i
  quartic : ∀ i, g.l i = ref.w i * ref.lam i
  quadratic : ∀ i, g.r i = bare ref g.J i

namespace ScaleData
variable {g : Graph p n D} (a : ScaleData g d v z)

theorem weight (hv : 1 ≤ v) (i : g.I) : 0 < a.ref.w i :=
  pos_of_mul_pos_right ((pow_pos (mesh_pos n) 3).trans_le (a.cells i)) (by linarith)

theorem coupling (hz : 0 < z) (i : g.I) : 0 < a.ref.lam i :=
  pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (a.lower i)) hz.le

theorem b_lower (hz : 0 < z) (i : g.I) : -d ≤ a.ref.b i := by
  have hD : 0 ≤ a.ref.D i :=
    sub_nonneg.mpr (hasSum_le (fun k => a.heat.le k i i) (a.heat.sumK i i) (a.heat.sumC i i))
  have h := (abs_le.mp (a.heat.sizes.beta i)).1
  rw [Scale.Graph.beta] at h
  exact h.trans (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (a.coupling hz i).le) hD))

theorem cube_nonneg (hv : 1 ≤ v) (hz : 0 < z) (i : g.I) :
    0 ≤ Scale.single a.ref.w (fun j => a.ref.lam j * a.ref.C i j ^ 3) := by
  refine Finset.sum_nonneg fun j _ => mul_nonneg (a.weight hv j).le
    (mul_nonneg (a.coupling hz j).le (pow_nonneg ?_ _))
  exact a.resolvent.nonneg a.ferro.2 (a.weight hv) i j

include a in
theorem row_lower (hv : 1 ≤ v) (hz : 0 < z) (i : g.I) :
    a.ref.w i + ∑ j, g.J i j ≤ g.r i + 4*g.l i*((7*(v*d)+d*z/2) / mesh n) := by
  have hc := heat_diagonal a.heat hv (a.cells i)
  have hd := a.heat.sizes.nonneg
  have hp := mesh_pos n
  have hs : mesh n ≤ 1 := by rw [← mesh_radius]; exact Scale.radius_le_one _
  have hb : d ≤ d * z * a.ref.lam i / mesh n := by
    rw [le_div_iff₀ hp,mul_assoc d z]
    exact mul_le_mul_of_nonneg_left (hs.trans (a.lower i)) hd
  have hq := a.coupling hz i
  have hw := a.weight hv i
  rw [a.quadratic,bare,a.quartic]
  have hy : 1 ≤ (1 - 12 * a.ref.lam i * a.ref.C i i +
      96 * a.ref.lam i * Scale.single a.ref.w (fun j => a.ref.lam j * a.ref.C i j ^ 3) +
      2 * a.ref.b i) + 4 * a.ref.lam i * ((7*(v*d)+d*z/2) / mesh n) := by
    linear_combination 12 * a.ref.lam i * hc + 96 * a.ref.lam i * (a.cube_nonneg hv hz i)
      + 2 * a.b_lower hz i + 2 * hb
  linear_combination a.ref.w i * hy

include a in
theorem diagonal (hv : 1 ≤ v) (hz : 0 < z) :
    g.Diagonal (2 * (7/3*(v*d)) + (7*(v*d)+d*z/2)) := by
  intro i _
  have hd := a.heat.sizes.nonneg
  have hp := mesh_pos n
  have hv' : 0 ≤ v := by linarith
  have h := Pair.diagonal g.sym a.ferro.2 g.pos (a.weight hv) a.resolvent
    (by positivity : 0 ≤ (7*(v*d)+d*z/2) / mesh n) (a.row_lower hv hz) i
  have he : g.law.toMeasure = LatticeGibbs.Quartic.gibbsMeasure g.J 0 g.r g.l := by
    change LatticeGibbs.Quartic.gibbsMeasure g.J g.h g.r g.l = _
    rw [a.ferro.1]
  rw [he]
  simp_rw [sq]
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (heat_diagonal a.heat hv (a.cells i)) (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans_eq (by ring))

end ScaleData

/-- The sequence input for of_common_limits from the finite graph
coefficients and free kernel. No limit or rate on the interacting diagonal
is assumed. -/
theorem Sequence.diagonal_of_scale (a : Sequence p R) (hv : 1 ≤ v) (hz : 0 < z)
    (h : ∀ᶠ j in atTop, Nonempty (ScaleData (a.graph j) d v z)) :
    a.Diagonal := by
  refine ⟨2 * (7/3*(v*d)) + (7*(v*d)+d*z/2),?_⟩
  filter_upwards [h] with j hj
  obtain ⟨u⟩ := hj
  exact ⟨u.ferro,u.diagonal hv hz⟩

end Ordered.Bulk
end
