-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltTorusSites

/-! The limits of the four row differences between the torus and the lattice, for a torus of any side. The majorants and the passage from sums to integrals are those of the dyadic files. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology Classical
namespace Ordered.Profile.Built.Short
open Thermal Rectangular Dyadic
open Flat (X Z cell SiteBound major)

variable {ε : ℕ → ℝ}

def perPoint {H : ℝ} (hH : 0 < H) (v : X) : ℝ :=
  if h : Regular H v then (per_limit hH h).choose else 0
def innerPoint {H : ℝ} (hH : 0 < H) (v : X) : ℝ :=
  if h : Regular H v then (inner_limit hH h).choose else 0

section Points
variable {H : ℝ} (hH : 0 < H) {N : ℕ → ℕ} [∀ i, NeZero (N i)] (h : Refining H N ε)
include h

theorem per_point {v : X} (hv : Good H v) {z : ℕ → Z}
    (hz : Tendsto (fun i => Flat.pos (ε i) (z i)) atTop (𝓝 v)) :
    Tendsto (fun i => per (N i) (ε i) (z i)) atTop (𝓝 (perPoint hH v)) := by
  rw [perPoint,dif_pos hv.1]
  exact (per_limit hH hv.1).choose_spec h hz hv.2

theorem inner_point {v : X} (hv : Good H v) {z : ℕ → Z}
    (hz : Tendsto (fun i => Flat.pos (ε i) (z i)) atTop (𝓝 v)) :
    Tendsto (fun i => inner (N i) (ε i) (z i)) atTop (𝓝 (innerPoint hH v)) := by
  rw [innerPoint,dif_pos hv.1]
  exact (inner_limit hH hv.1).choose_spec h hz hv.2

include hH in
theorem corner_point : Tendsto (fun i => gap (ε i) (0 : Cell (N i) (N i) (N i))) atTop
    (𝓝 (gapLimit H 0)) := by
  have hz : Tendsto (fun i => Flat.pos (ε i) (0 : Z)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun i => by funext d; simp [Flat.pos]
  have hc := (central_limit hH (v := 0) (fun d => by simp; linarith) h hz).2
  exact hc.congr fun i => by congr 1; simp [cls]

end Points

theorem rows_limit {H : ℝ} (hH : 0 < H) : ∃ c₃ c₄ : ℝ, ∀ {N : ℕ → ℕ} [∀ i, NeZero (N i)] {ε : ℕ → ℝ},
    Refining H N ε →
    Tendsto (fun i => ε i^3 * ∑ x : Cell (N i) (N i) (N i), periodic (ε i) x^3 -
      ε i^3 * ∑' z, lat (ε i) z^3) atTop (𝓝 c₃) ∧
    Tendsto (fun i => ε i^3 * ∑ x : Cell (N i) (N i) (N i), periodic (ε i) x^4 -
      ε i^3 * ∑' z, lat (ε i) z^4 - 4*gap (ε i) (0 : Cell (N i) (N i) (N i)) *
        (ε i^3 * ∑' z, lat (ε i) z^3)) atTop (𝓝 c₄) := by
  obtain ⟨C,hC⟩ := site_bound hH
  refine ⟨∫ v, (innerPoint hH v^3 - Flat.field 1 v^3),
    ∫ v, (innerPoint hH v^4 - Flat.field 1 v^4 - 4*gapLimit H 0*Flat.field 1 v^3),
    fun {N} _ {ε} h => ?_⟩
  have he := fun i => (h.sides i).2.1
  have hS (i) := hC (N i) (ε i) (h.sides i)
  have s3 (i) := box_sum (N := N i) (fun x => x^3) (by norm_num) (ε i)
  have s4 (i) := box_sum (N := N i) (fun x => x^4) (by norm_num) (ε i)
  have l3 (i) : Summable fun z => lat (ε i) z^3 := lat_summable (he i) 2
  have l4 (i) : Summable fun z => lat (ε i) z^4 := lat_summable (he i) 3
  constructor
  · have ht := one_limit (ε := ε) (c := 3*C^3) (f := fun i z => inner (N i) (ε i) z^3 - lat (ε i) z^3)
      (φ := fun v => innerPoint hH v^3 - Flat.field 1 v^3) he
      (fun i z r hr hR => cube_bound (hS i z).1 hr hR) (by
        filter_upwards [good_ae H] with v hv
        exact ((inner_point hH h hv (cell_point h v)).pow 3).sub ((lat_point h hv (cell_point h v)).pow 3))
    refine ht.congr fun i => ?_
    rw [(s3 i).summable.tsum_sub (l3 i),(s3 i).tsum_eq,mul_sub]
  · have ht := one_limit (ε := ε) (c := 15*C^4) (f := fun i z => inner (N i) (ε i) z^4 - lat (ε i) z^4 -
        4*gap (ε i) (0 : Cell (N i) (N i) (N i))*lat (ε i) z^3)
      (φ := fun v => innerPoint hH v^4 - Flat.field 1 v^4 - 4*gapLimit H 0*Flat.field 1 v^3) he
      (fun i z r hr hR => (hS i z).1.fourth hr hR) (by
        filter_upwards [good_ae H] with v hv
        have hl := lat_point h hv (cell_point h v)
        exact (((inner_point hH h hv (cell_point h v)).pow 4).sub (hl.pow 4)).sub
          (((corner_point hH h).const_mul 4).mul (hl.pow 3)))
    refine ht.congr fun i => ?_
    rw [((s4 i).summable.sub (l4 i)).tsum_sub ((l3 i).mul_left _),(s4 i).summable.tsum_sub (l4 i),
      (s4 i).tsum_eq,tsum_mul_left]
    ring

theorem triangle_limit {H : ℝ} (hH : 0 < H) : ∃ t : ℝ, ∀ {N : ℕ → ℕ} [∀ i, NeZero (N i)] {ε : ℕ → ℝ},
    Refining H N ε →
    Tendsto (fun i => ε i^6 * (∑' z, ∑' y, lat (ε i) z^2*lat (ε i) (y-z)^2*lat (ε i) y^2) -
      ε i^6 * ∑ x : Cell (N i) (N i) (N i), ∑ y : Cell (N i) (N i) (N i),
        periodic (ε i) x^2*periodic (ε i) (y-x)^2*periodic (ε i) y^2) atTop (𝓝 t) := by
  obtain ⟨C,hC⟩ := site_bound hH
  let φ (p : X × X) := Flat.field 1 p.1^2*Flat.field 1 (p.2-p.1)^2*Flat.field 1 p.2^2 -
    innerPoint hH p.1^2*perPoint hH (p.2-p.1)^2*innerPoint hH p.2^2
  refine ⟨∫ p, φ p ∂((volume : Measure X).prod volume),fun {N} _ {ε} h => ?_⟩
  have he := fun i => (h.sides i).2.1
  have hM : Integrable (fun p => 6*(2*C^2)^3*boxMajor H p) ((volume : Measure X).prod volume) :=
    (integrable_finsetSum _ fun n _ => Dyadic.shift_integrable _).const_mul _
  have ht := two_limit (ε := ε) (f := fun i => tri (N i) (ε i)) (φ := φ) he hM (fun i => by
      filter_upwards [good_pair H] with p hp
      exact tri_bound (h.sides i) (hC (N i) (ε i) (h.sides i)) hp.1.ne_zero hp.2.1.ne_zero hp.2.2.2)
    (by
      filter_upwards [good_pair H] with p hp
      have a := cell_point h p.1
      have b := cell_point h p.2
      have c := pair_point h p.1 p.2
      exact ((((lat_point h hp.1 a).pow 2).mul ((lat_point h hp.2.2 c).pow 2)).mul
        ((lat_point h hp.2.1 b).pow 2)).sub ((((inner_point hH h hp.1 a).pow 2).mul
          ((per_point hH h hp.2.2 c).pow 2)).mul ((inner_point hH h hp.2.1 b).pow 2)))
  refine ht.congr fun i => ?_
  rw [tri_sum (he i),mul_sub]

end Ordered.Profile.Built.Short
end
