-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingCubeAlgebra

/-! Uniform bounds for one ring grid. The nearest image in the volume of the second point differs from the resolvent by a constant, so the difference of cube rows is controlled by the two square rows. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (g : Grid b R) [NeZero g.N]

/-- The bound for the sum of all images except the nearest one. -/
def imageCost : ℝ := Fold.allowance 6 spatialConstant

theorem imageCost_nonneg : 0 ≤ imageCost := by
  have h := spatial_pos
  unfold imageCost Fold.allowance
  positivity

def nonzero (y z : IndexAt n g) (m : ℤ) := if m = 0 then 0 else P.wrap g y z m

theorem nonzero_nonneg (y z : IndexAt n g) (m : ℤ) : 0 ≤ P.nonzero g y z m := by
  unfold nonzero
  split
  · exact le_rfl
  · exact P.wrap_nonneg g y z m

theorem nonzero_le (y z : IndexAt n g) (m : ℤ) : P.nonzero g y z m ≤ P.wrap g y z m := by
  unfold nonzero
  split
  · exact P.wrap_nonneg g y z m
  · exact le_rfl

theorem nonzero_summable (y z : IndexAt n g) : Summable (P.nonzero g y z) :=
  .of_nonneg_of_le (P.nonzero_nonneg g y z) (P.nonzero_le g y z) (P.wrap_sum g y z).summable

theorem nonzero_total (hb : 1 ≤ b) (y z : IndexAt n g) : ∑' m, P.nonzero g y z m ≤ imageCost := by
  have hp : 1 ≤ (g.N:ℝ)*g.e := hb.trans_eq g.period.symm
  exact (LineWalk.fold g.he (P.space g (le_refl spatialConstant)).heat hp).omitted hp y.2 z.2
    (Winding.nearest y.1 z.1)

theorem nonzero_bound (hb : 1 ≤ b) (y z : IndexAt n g) (m : ℤ) : P.nonzero g y z m ≤ imageCost :=
  ((P.nonzero_summable g y z).le_tsum m fun k _ => P.nonzero_nonneg g y z k).trans
    (P.nonzero_total g hb y z)

theorem beyond_eq (y z : IndexAt n g) : P.beyond g y z = ∑' m, P.nonzero g y z m ^ 3 := by
  refine tsum_congr fun m => ?_
  unfold nonzero
  split <;> simp

theorem nonzero_cube (hb : 1 ≤ b) (y z : IndexAt n g) (m : ℤ) :
    P.nonzero g y z m ^ 3 ≤ imageCost^2 * P.nonzero g y z m := by
  have h0 := P.nonzero_nonneg g y z m
  have h := pow_le_pow_left₀ h0 (P.nonzero_bound g hb y z m) 2
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right h h0

theorem nonzero_cube_summable (hb : 1 ≤ b) (y z : IndexAt n g) :
    Summable (fun m => P.nonzero g y z m ^ 3) :=
  .of_nonneg_of_le (fun m => pow_nonneg (P.nonzero_nonneg g y z m) 3) (P.nonzero_cube g hb y z)
    ((P.nonzero_summable g y z).mul_left _)

theorem beyond_range (hb : 1 ≤ b) (y z : IndexAt n g) :
    0 ≤ P.beyond g y z ∧ P.beyond g y z ≤ imageCost^3 := by
  rw [P.beyond_eq]
  refine ⟨tsum_nonneg fun m => pow_nonneg (P.nonzero_nonneg g y z m) 3,?_⟩
  refine ((P.nonzero_cube_summable g hb y z).tsum_le_tsum (P.nonzero_cube g hb y z)
    ((P.nonzero_summable g y z).mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (P.nonzero_total g hb y z) (sq_nonneg _)).trans_eq (by ring)

theorem wrap_split (y z : IndexAt n g) :
    freeResolvent (P.time g) 1 y z = P.wrap g y z 0 + ∑' m, P.nonzero g y z m := by
  rw [← (P.wrap_sum g y z).tsum_eq]
  exact (P.wrap_sum g y z).summable.tsum_eq_add_tsum_ite 0

/-- The separation of two times along the shorter arc. -/
def gap (y z : IndexAt n g) : ℝ := |(Winding.delta y.1 z.1 : ℝ) * g.e|

omit [NeZero g.N] in
theorem gap_le (y z : IndexAt n g) : gap g y z ≤ b/2 := by
  have h : 2 * |(Winding.delta y.1 z.1 : ℝ)| ≤ g.N := by exact_mod_cast Winding.nearest y.1 z.1
  have he := mul_le_mul_of_nonneg_right h g.he.le
  rw [g.period] at he
  rw [gap,abs_mul,abs_of_pos g.he]
  linarith

/-- The constant for the nearest image times the time separation. -/
def gapCost (b : ℝ) : ℝ := 81*spatialConstant*(b/2 + π)

theorem wrap_gap (y z : IndexAt n g) : P.wrap g y z 0 * gap g y z ≤ gapCost b := by
  have h := LineWalk.green_displacement g.he (P.space g (le_refl spatialConstant)).heat y.2 z.2
    (Winding.delta y.1 z.1)
  have he : P.wrap g y z 0 = (LineWalk.productHeatData g.he
      (P.space g (le_refl spatialConstant)).heat).lineGreen 1 y.2 z.2 (Winding.delta y.1 z.1) := by
    simp only [wrap,Winding.image,zero_mul,add_zero]
    rfl
  rw [he,mul_comm]
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_left (gap_le g y z) _) ?_)
  have := spatial_pos
  positivity

variable {f : IndexAt n g → ℝ} (hf : ∀ i, 1 ≤ f i ∧ f i ≤ 25)

include hf

theorem near_bound (hb : 1 ≤ b) {S : ℝ} (hS : 0 ≤ S)
    (hr : ∀ y z, |√(f y) - √(f z)| ≤ S * gap g y z) (C : IndexAt n g → IndexAt n g → ℝ) {c : ℝ}
    (hC : ∀ y z, |C y z - freeResolvent (P.time g) 1 y z / √(f y * f z)| ≤ c)
    (y z : IndexAt n g) : |P.near g f y z - C y z| ≤ S*gapCost b + imageCost + c := by
  have h1 : 1 ≤ √(f y) := one_le_sqrt.mpr (hf y).1
  have h2 : 1 ≤ √(f z) := one_le_sqrt.mpr (hf z).1
  have hz := sq_sqrt (zero_le_one.trans (hf z).1)
  have hh := hC y z
  rw [sqrt_mul (zero_le_one.trans (hf y).1),P.wrap_split] at hh
  have h3 := hr y z
  have h4 := P.wrap_gap g y z
  have h5 := P.wrap_nonneg g y z 0
  have h6 := P.nonzero_total g hb y z
  have h7 : 0 ≤ ∑' m, P.nonzero g y z m := tsum_nonneg (P.nonzero_nonneg g y z)
  rw [near,← hz]
  generalize √(f y) = u at *
  generalize √(f z) = v at *
  generalize P.wrap g y z 0 = F at *
  generalize (∑' m, P.nonzero g y z m) = T at *
  have hu := zero_lt_one.trans_le h1
  have hv := zero_lt_one.trans_le h2
  have hp : 1 ≤ u*v := one_le_mul_of_one_le_of_one_le h1 h2
  have hp' : 1 ≤ u*v^2 := one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ h2)
  have he : F/v^2 - C y z = F*(u-v)/(u*v^2) - T/(u*v) - (C y z - (F+T)/(u*v)) := by
    field_simp
    ring
  have e1 : |F*(u-v)/(u*v^2)| ≤ S*gapCost b := by
    rw [abs_div,abs_of_pos (by positivity : 0 < u*v^2),abs_mul,abs_of_nonneg h5]
    refine (div_le_self (by positivity) hp').trans ?_
    calc
      _ ≤ F*(S*gap g y z) := mul_le_mul_of_nonneg_left h3 h5
      _ = S*(F*gap g y z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hS
  have e2 : |T/(u*v)| ≤ imageCost := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_self h7 hp).trans h6
  rw [he]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add e1 e2)) hh)

/-- The square row of the nearest image. -/
def lineRow : ℝ := 25*(7*(4*16*spatialConstant))

theorem near_row (hn : 2 ≤ g.N) (hb : 1 ≤ b) (y : IndexAt n g) :
    ∑ z, ((P.native g).change f).w z * P.near g f y z ^ 2 ≤ lineRow := by
  have h := freeResolvent_row_L2 (P.heat g hn hb) (v := 1) le_rfl y
  rw [sqrt_one,inv_one,mul_one] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 25))
  rw [wL2Sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have h0 := zero_lt_one.trans_le (hf z).1
  have hw := P.volume_positive g z
  have h1 := P.wrap_nonneg g y z 0
  have h2 : P.wrap g y z 0 ≤ freeResolvent (P.time g) 1 y z := by
    have h3 : 0 ≤ ∑' m, P.nonzero g y z m := tsum_nonneg (P.nonzero_nonneg g y z)
    rw [P.wrap_split]
    linarith
  have he : ((P.native g).change f).w z * P.near g f y z ^ 2 =
      f z * (P.volumeCell g z * P.wrap g y z 0 ^ 2) := by
    change f z ^ 3 * P.volumeCell g z * (P.wrap g y z 0 / f z)^2 = _
    field_simp
  rw [he]
  exact mul_le_mul (hf z).2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 2) hw.le)
    (by positivity) (by norm_num)

theorem cube_row {C : IndexAt n g → IndexAt n g → ℝ} {c E₁ E₂ : ℝ} (y : IndexAt n g)
    (hd : ∀ z, |P.near g f y z - C y z| ≤ c)
    (h₁ : ∑ z, ((P.native g).change f).w z * P.near g f y z ^ 2 ≤ E₁)
    (h₂ : ∑ z, ((P.native g).change f).w z * C y z ^ 2 ≤ E₂) :
    |((P.native g).change f).row (P.near g f) 1 y - ((P.native g).change f).row C 1 y| ≤
      c*(2*(E₁+E₂)) := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hd y)
  have hw (z) : 0 < ((P.native g).change f).w z :=
    mul_pos (pow_pos (zero_lt_one.trans_le (hf z).1) 3) (P.volume_positive g z)
  rw [Charts.Mesh.row,Charts.Mesh.row,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hs := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (mul_nonneg hc zero_le_two)
  refine le_trans ?_ (hs.trans_eq (by ring))
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have h3 := hd z
  generalize P.near g f y z = s at *
  generalize C y z = t at *
  rw [Pi.one_apply,mul_one,← mul_sub,abs_mul,abs_of_pos (hw z),
    show s^3-t^3 = (s-t)*(s^2+s*t+t^2) by ring,abs_mul]
  have h4 : |s^2+s*t+t^2| ≤ 2*(s^2+t^2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s+t),sq_nonneg (s-t)]
  calc
    _ ≤ ((P.native g).change f).w z * (c*(2*(s^2+t^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 (abs_nonneg _) hc) (hw z).le
    _ = _ := by ring

theorem cube_bound (hb : 1 ≤ b) {C : IndexAt n g → IndexAt n g → ℝ} {c E₁ E₂ : ℝ}
    (y : IndexAt n g) (hd : ∀ z, |P.near g f y z - C y z| ≤ c)
    (h₁ : ∑ z, ((P.native g).change f).w z * P.near g f y z ^ 2 ≤ E₁)
    (h₂ : ∑ z, ((P.native g).change f).w z * C y z ^ 2 ≤ E₂) :
    |P.Jg g unitWeight y.2.1 0 - ((P.native g).change f).row C 1 y| ≤
      c*(2*(E₁+E₂)) + P.data.vol * imageCost^3 := by
  have h0 (z) : 0 < f z := zero_lt_one.trans_le (hf z).1
  rw [P.cube_split g h0]
  refine (abs_add_le _ _).trans (add_le_add (P.cube_row g hf y hd h₁ h₂) ?_)
  have he (z) : ((P.native g).change f).w z * (P.beyond g y z / f z ^ 3) =
      (P.native g).w z * P.beyond g y z := by
    have := h0 z
    change f z ^ 3 * (P.native g).w z * _ = _
    field_simp
  have hw (z) : 0 < (P.native g).w z := P.volume_positive g z
  simp only [he]
  rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => mul_nonneg (hw z).le (P.beyond_range g hb y z).1),
    ← P.native_total g,Finset.sum_mul]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (P.beyond_range g hb y z).2 (hw z).le

end Ordered.RingModes.Model
end
