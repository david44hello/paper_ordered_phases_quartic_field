-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoZoneWalk
public import Ordered.Proofs.LatitudeGeoRingCubeProfileLimit

/-! The cube rows of all ring graphs, for arbitrary counts of rings, angles and times. No relation between the time step and the angular step is used. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.Charts.Physical

/-- Split a nonnegative series and the series of its cubes at the index zero. -/
theorem cube_rest {G : ℤ → ℝ} (h0 : ∀ i, 0 ≤ G i) (hs : Summable G) {B : ℝ}
    (hI : (∑' i, if i = 0 then 0 else G i) ≤ B) :
    (∑' i, G i = G 0 + ∑' i, if i = 0 then 0 else G i) ∧
    (∑' i, G i ^ 3 = G 0 ^ 3 + ∑' i, if i = 0 then 0 else G i ^ 3) ∧
    0 ≤ (∑' i, if i = 0 then 0 else G i) ∧
    0 ≤ (∑' i, if i = 0 then 0 else G i ^ 3) ∧ (∑' i, if i = 0 then 0 else G i ^ 3) ≤ B^3 := by
  let q (i : ℤ) := if i = 0 then 0 else G i
  have hq (i : ℤ) : 0 ≤ q i := by
    unfold q
    split
    · exact le_rfl
    · exact h0 i
  have hq' (i : ℤ) : q i ≤ G i := by
    unfold q
    split
    · exact h0 i
    · exact le_rfl
  have hqs : Summable q := .of_nonneg_of_le hq hq' hs
  have hqI (i : ℤ) : q i ≤ B := (hqs.le_tsum i fun j _ => hq j).trans hI
  have hI0 : 0 ≤ B := (hq 0).trans (hqI 0)
  have hc (i : ℤ) : q i ^ 3 ≤ B^2 * q i := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hq i) (hqI i) 2) (hq i)
  have hcs : Summable (fun i => q i ^ 3) :=
    .of_nonneg_of_le (fun i => pow_nonneg (hq i) 3) hc (hqs.mul_left _)
  have he : (fun i => if i = 0 then 0 else G i ^ 3) = fun i => q i ^ 3 := by
    funext i
    unfold q
    split <;> simp
  have h3 : Summable (fun i => G i ^ 3) :=
    (FiniteParts.cube_tsum_sub_tsum_cube_le 0 h0 hs).1
  refine ⟨hs.tsum_eq_add_tsum_ite 0,h3.tsum_eq_add_tsum_ite 0,tsum_nonneg hq,?_,?_⟩
  · rw [he]
    exact tsum_nonneg fun i => pow_nonneg (hq i) 3
  · rw [he]
    refine (hcs.tsum_le_tsum hc (hqs.mul_left _)).trans ?_
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hI (sq_nonneg _)).trans_eq (by ring)

/-- The nearest image in the volume of the second point against the resolvent. -/
theorem nearest_scalar {F T C u v c S B g J : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hF : 0 ≤ F)
    (hT : 0 ≤ T) (hTI : T ≤ B) (hS : 0 ≤ S) (hd : |u-v| ≤ S*g) (hg : g*F ≤ J)
    (hC : |C - (F+T)/(u*v)| ≤ c) : |F/v^2 - C| ≤ S*J + B + c := by
  have hu0 := zero_lt_one.trans_le hu
  have hv0 := zero_lt_one.trans_le hv
  have hp : 1 ≤ u*v := one_le_mul_of_one_le_of_one_le hu hv
  have hp' : 1 ≤ u*v^2 := one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ hv)
  have he : F/v^2 - C = F*(u-v)/(u*v^2) - T/(u*v) - (C - (F+T)/(u*v)) := by
    field_simp
    ring
  have e1 : |F*(u-v)/(u*v^2)| ≤ S*J := by
    rw [abs_div,abs_of_pos (by positivity : 0 < u*v^2),abs_mul,abs_of_nonneg hF]
    refine (div_le_self (by positivity) hp').trans ?_
    calc
      _ ≤ F*(S*g) := mul_le_mul_of_nonneg_left hd hF
      _ = S*(g*F) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hS
  have e2 : |T/(u*v)| ≤ B := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_self hT hp).trans hTI
  rw [he]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add e1 e2)) hC)

variable (P : Physical)

theorem ring_images_nonneg {n : ℕ} (hn : 2 ≤ n) (m N : ℕ) [NeZero m] [NeZero N] (l : ℤ)
    (x y : RingSites n m N) : 0 ≤ P.ringImage n m N l x y :=
  Thermal.Varying.Fold.line_nonneg (P.lineData hn m N) x.2 y.2 (raw x y l)

/-- The images sum to the resolvent of the product graph. -/
theorem ring_images_sum {n : ℕ} (hn : 2 ≤ n) (m : ℕ) {N : ℕ} [NeZero m] [NeZero N] (hN : 3 ≤ N)
    (x y : RingSites n m N) :
    HasSum (fun l => P.ringImage n m N l x y) ((P.ring_valid n m N).C x y) := by
  have hs := (P.ring_valid n m N).summable_image TimeLift.edges x y
  have hp := congrFun (congrFun ((P.ring_valid n m N).periodized TimeLift.edges fun _ _ => 0) x) y
  have he : (P.ring_valid n m N).C x y =
      ∑' l, (P.ring_valid n m N).image TimeLift.edges x y l := by
    rw [← hp]
    exact tsum_congr fun l => by
      change (P.ring_valid n m N).image TimeLift.edges x y (l+0) = _
      rw [add_zero]
  rw [he]
  exact hs.hasSum.congr_fun fun l => (P.walk_image hn m hN x y l).symm

theorem ring_time_gap {N : ℕ} [NeZero N] (t u : ZMod N) :
    |(TimeLift.displacement t u : ℝ) * (P.period/N)| = CircleHeat.distance (P.dt N) t u := by
  have hp : 0 < P.period/N := P.dt_pos N
  rw [abs_mul,abs_of_pos hp,CircleHeat.distance,← TimeLift.length,mul_comm]
  congr 1
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

/-- The cube difference is bounded by the square of the resolvent, for all counts. -/
theorem ring_gap_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 3 ≤ N →
    ∀ s t : RingSites n m N, |RingModes.Model.profileGap P hℓ hT n m N s t| ≤
      c * ((P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).C s t ^ 2 + 1) := by
  let F := P.smoothFactor ℓ hℓ hT
  obtain ⟨c,hc⟩ := P.ring_difference hℓ hT
  obtain ⟨S,hS,hr⟩ := F.uniform_lipschitz
  let B := RingModes.Model.imageCost
  let J := 81*Latitude.spatialConstant*(P.period/2 + π)
  let κ := |S*J + B + c|
  have hI : 0 ≤ B := RingModes.Model.imageCost_nonneg
  refine ⟨6*κ + 4*κ^3 + B^3,by positivity,fun n m N _ _ hn hN s t => ?_⟩
  have hε : 0 < P.period/N := P.dt_pos N
  have hP : 1 ≤ (N:ℝ)*(P.period/N) := P.period_lower.trans_eq (P.full_period N).symm
  let A := Latitude.spatial P.hR hn m
  let l₀ := TimeLift.winding s.1 t.1
  let G := fun i : ℤ => P.ringImage n m N (l₀+i) s t
  have hraw (i : ℤ) : raw s t (l₀+i) = TimeLift.displacement s.1 t.1 + i*N := by
    unfold raw TimeLift.displacement l₀
    ring
  have hG (i : ℤ) : G i = (P.lineData hn m N).lineGreen 1 s.2 t.2
      (TimeLift.displacement s.1 t.1 + i*N) := by
    rw [← hraw]
    rfl
  have hsum := P.ring_images_sum hn m hN s t
  have hs : HasSum G ((P.ring_valid n m N).C s t) := (Equiv.addLeft l₀).hasSum_iff.mpr hsum
  have ho : (∑' i, if i = 0 then 0 else G i) ≤ B := by
    simp only [hG]
    exact (LineWalk.fold hε A hP).omitted hP s.2 t.2 (TimeLift.nearest s.1 t.1)
  obtain ⟨e1,e2,e3,e4,e5⟩ := cube_rest (fun i => P.ring_images_nonneg hn m N (l₀+i) s t) hs.summable ho
  have hcube : ∑' l, P.ringImage n m N l s t ^ 3 = ∑' i, G i ^ 3 :=
    ((Equiv.addLeft l₀).tsum_eq (fun l => P.ringImage n m N l s t ^ 3)).symm
  have hgap : CircleHeat.distance (P.dt N) s.1 t.1 * G 0 ≤ J := by
    have h := LineWalk.green_displacement hε A s.2 t.2 (TimeLift.displacement s.1 t.1)
    rw [P.ring_time_gap] at h
    have h0 : G 0 = (LineWalk.productHeatData hε A).lineGreen 1 s.2 t.2
        (TimeLift.displacement s.1 t.1) := by
      rw [hG,zero_mul,add_zero]
      rfl
    rw [h0]
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_left (P.distance_bound _ _) _) ?_)
    have := Latitude.spatial_pos
    positivity
  have hu := P.root_bounds hℓ hT (P.instant s.1)
  have hv := P.root_bounds hℓ hT (P.instant t.1)
  have hroot : |F.u (P.instant s.1) - F.u (P.instant t.1)| ≤
      S * CircleHeat.distance (P.dt N) s.1 t.1 := by
    rw [abs_sub_comm]
    exact hr N s.1 t.1
  have hd := hc n m N hn (by omega) s t
  have hKT : (P.ringModel F n m N).KT s t =
      (G 0 + ∑' i, if i = 0 then 0 else G i) / (F.u (P.instant s.1) * F.u (P.instant t.1)) := by
    change (P.ring_valid n m N).C s t / √(F.f (P.instant s.1) * F.f (P.instant t.1)) = _
    rw [sqrt_mul (F.positive _).le,F.root,F.root,← e1,hs.tsum_eq]
  rw [hKT] at hd
  have hn' := (nearest_scalar hu.1 hv.1 (P.ring_images_nonneg hn m N (l₀+0) s t) e3 ho hS hroot
    hgap hd).trans (le_abs_self _)
  have hf : 1 ≤ F.f (P.instant t.1) := (P.smooth_bounds hℓ hT _).1
  have hsplit : RingModes.Model.profileGap P hℓ hT n m N s t =
      (G 0 / F.u (P.instant t.1)^2)^3 +
        (∑' i, if i = 0 then 0 else G i ^ 3) / F.f (P.instant t.1)^3 -
        (P.ringModel F n m N).C s t ^ 3 := by
    rw [RingModes.Model.profileGap,hcube,e2]
    change (_ + _) / F.f (P.instant t.1)^3 - _ = _
    rw [add_div,div_pow]
    rfl
  rw [hsplit]
  exact RingModes.Model.gap_square (abs_nonneg _) (by positivity) hn'
    (div_nonneg e4 (by have := F.positive (P.instant t.1); positivity))
    ((div_le_self e4 (one_le_pow₀ hf)).trans e5)

end Ordered.Charts.Physical
end
