-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingTriBound

/-! Triangle row on the ring grids. A power 16/15 of the difference of the triangles has uniformly bounded rows. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal
namespace Ordered.Profile.Built.TriGrid
open Charts Charts.Physical

theorem missing_large {u v w : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (h₁ : w ≤ u) (h₂ : w ≤ v) :
    missing u v w ^ (16/15:ℝ) ≤ 3^(16/15:ℝ)*(u^(8/3:ℝ)*v^(8/3:ℝ)) := by
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hw0 : 0 ≤ w := by linarith
  have h0 : 0 ≤ u*v := by positivity
  have hs : w ≤ (u*v)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have h3 : missing u v w ≤ 3*(u*v)^(5/2:ℝ) := by
    have h4 : missing u v w ≤ 3*((u*v)^2*w) := by
      have e1 : u*v^2*w^2 ≤ u^2*v^2*w := by
        have : 0 ≤ u*v^2*w := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h₁ this]
      have e2 : u^2*v*w^2 ≤ u^2*v^2*w := by
        have : 0 ≤ u^2*v*w := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h₂ this]
      unfold missing
      nlinarith
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
    rw [← Real.rpow_natCast (u*v) 2,← Real.rpow_add (by positivity)]
    norm_num
  refine (Real.rpow_le_rpow (missing_nonneg hu0 hv0 hw0) h3 (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul h0,← Real.mul_rpow hu0 hv0]
  norm_num

theorem missing_power {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    missing p q r ^ (16/15:ℝ) ≤ 3^(16/15:ℝ)*(p^(8/3:ℝ)*q^(8/3:ℝ) + r^(8/3:ℝ)*p^(8/3:ℝ) +
      q^(8/3:ℝ)*r^(8/3:ℝ)) := by
  have hp0 := Real.rpow_nonneg (by linarith : 0 ≤ p) (8/3:ℝ)
  have hq0 := Real.rpow_nonneg (by linarith : 0 ≤ q) (8/3:ℝ)
  have hr0 := Real.rpow_nonneg (by linarith : 0 ≤ r) (8/3:ℝ)
  have h3 : 0 ≤ (3:ℝ)^(16/15:ℝ) := by positivity
  have a := mul_nonneg hp0 hq0
  have b := mul_nonneg hr0 hp0
  have c := mul_nonneg hq0 hr0
  by_cases h₁ : r ≤ p ∧ r ≤ q
  · exact (missing_large hp hq hr h₁.1 h₁.2).trans (mul_le_mul_of_nonneg_left (by linarith) h3)
  by_cases h₂ : q ≤ r ∧ q ≤ p
  · rw [show missing p q r = missing r p q by unfold missing; ring]
    exact (missing_large hr hp hq h₂.1 h₂.2).trans (mul_le_mul_of_nonneg_left (by linarith) h3)
  · have h₃ : p ≤ q ∧ p ≤ r := by
      constructor
      · by_contra h
        rcases le_total q r with h' | h'
        · exact h₂ ⟨h',(not_le.mp h).le⟩
        · exact h₁ ⟨h'.trans (not_le.mp h).le,h'⟩
      · by_contra h
        rcases le_total q r with h' | h'
        · exact h₂ ⟨h',h'.trans (not_le.mp h).le⟩
        · exact h₁ ⟨(not_le.mp h).le,h'⟩
    rw [show missing p q r = missing q r p by unfold missing; ring]
    exact (missing_large hq hr hp h₃.1 h₃.2).trans (mul_le_mul_of_nonneg_left (by linarith) h3)

variable (P : Charts.Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

/-- The periodic kernel in the volume of the second point against the resolvent. -/
theorem periodic_near : ∃ c : ℝ, 0 ≤ c ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    ∀ s t : RingSites n m N, |(P.ring_valid n m N).C s t / (P.smoothFactor ℓ hℓ hT).f (P.instant t.1) -
      (P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).C s t| ≤ c := by
  let F := P.smoothFactor ℓ hℓ hT
  obtain ⟨c,hc⟩ := P.ring_difference hℓ hT
  obtain ⟨S,hS,hr⟩ := F.uniform_lipschitz
  let I := RingModes.Model.imageCost
  let J := 81*Latitude.spatialConstant*(P.period/2 + π)
  have hI : 0 ≤ I := RingModes.Model.imageCost_nonneg
  refine ⟨|S*(J+P.period/2*I) + 0 + c|,abs_nonneg _,fun n m N _ _ hn hN s t => ?_⟩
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
  have hs : HasSum G ((P.ring_valid n m N).C s t) :=
    (Equiv.addLeft l₀).hasSum_iff.mpr (P.image_periodic hn hN m s t)
  have ho : (∑' i, if i = 0 then 0 else G i) ≤ I := by
    simp only [hG]
    exact (LineWalk.fold hε A hP).omitted hP s.2 t.2 (TimeLift.nearest s.1 t.1)
  have h0 (i) : 0 ≤ G i := P.image_nonneg hn m N (l₀+i) s t
  have hsplit : (P.ring_valid n m N).C s t = G 0 + ∑' i, if i = 0 then 0 else G i := by
    rw [← hs.tsum_eq]
    exact hs.summable.tsum_eq_add_tsum_ite 0
  have hd0 : 0 ≤ CircleHeat.distance (P.dt N) s.1 t.1 := CircleHeat.distance_nn (P.dt_pos N) _ _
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
  have hC0 : 0 ≤ (P.ring_valid n m N).C s t := (h0 0).trans (le_hasSum hs 0 fun j _ => h0 j)
  have hgap' : CircleHeat.distance (P.dt N) s.1 t.1 * (P.ring_valid n m N).C s t ≤ J + P.period/2*I := by
    rw [hsplit,mul_add]
    exact add_le_add hgap (mul_le_mul (P.distance_bound _ _) ho
      (tsum_nonneg fun i => by split_ifs; exacts [le_rfl,h0 i]) (by have := P.period_pos; positivity))
  have hu := P.root_bounds hℓ hT (P.instant s.1)
  have hv := P.root_bounds hℓ hT (P.instant t.1)
  have hroot : |F.u (P.instant s.1) - F.u (P.instant t.1)| ≤
      S * CircleHeat.distance (P.dt N) s.1 t.1 := by
    rw [abs_sub_comm]
    exact hr N s.1 t.1
  have hd := hc n m N hn hN s t
  have hKT : (P.ringModel F n m N).KT s t =
      ((P.ring_valid n m N).C s t + 0) / (F.u (P.instant s.1) * F.u (P.instant t.1)) := by
    change (P.ring_valid n m N).C s t / √(F.f (P.instant s.1) * F.f (P.instant t.1)) = _
    rw [sqrt_mul (F.positive _).le,F.root,F.root,add_zero]
  rw [hKT] at hd
  exact (nearest_scalar hu.1 hv.1 hC0 le_rfl le_rfl hS hroot hgap' hd).trans (le_abs_self _)

/-- The local triangle difference on all ring grids. -/
theorem srTri_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    ∀ x y z : RingSites n m N, |P.srTri (P.smoothFactor ℓ hℓ hT) x y z| ≤
      c * missing ((P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).C x y + 1)
        ((P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).C y z + 1)
        ((P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).C z x + 1) := by
  let F := P.smoothFactor ℓ hℓ hT
  obtain ⟨J,hJ,h₁⟩ := image_triangle P
  obtain ⟨a,ha,h₂⟩ := periodic_near P hℓ hT
  obtain ⟨b,h₃⟩ := P.ring_difference hℓ hT
  let k := a + |b|
  have hk : 0 ≤ k := by positivity
  refine ⟨2*J*(25*(1+k))^5 + ((1+k)^2)^3,by positivity,fun n m N _ _ hn hN x y z => ?_⟩
  let R := P.ringModel F n m N
  let V := (P.ring_valid n m N).C
  have hG := P.chart_heat hℓ hT hn m N
  have hC (s t : RingSites n m N) : 0 ≤ R.C s t := by
    have h := Thermal.freeResolvent_nonneg hG (v := 1) s t
    rw [R.ok.free_eq hG] at h
    exact h
  have hV (s t : RingSites n m N) : 0 ≤ V s t := by
    have h := P.image_periodic hn hN m s t
    exact (P.image_nonneg hn m N 0 s t).trans (le_hasSum h 0 fun j _ => P.image_nonneg hn m N j s t)
  have hf (s : RingSites n m N) := P.smooth_bounds hℓ hT (P.instant s.1)
  let fy := F.f (P.instant y.1)
  let fz := F.f (P.instant z.1)
  have hy : 1 ≤ fy ∧ fy ≤ 25 := hf y
  have hz : 1 ≤ fz ∧ fz ≤ 25 := hf z
  have hy0 : 0 < fy := by linarith
  have hz0 : 0 < fz := by linarith
  have hsq : 0 < √(fy*fz) := Real.sqrt_pos.mpr (by positivity)
  have hsq' : √(fy*fz) ≤ 25 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
  have hsqq : √(fy*fz)^2 = fy*fz := Real.sq_sqrt (by positivity)
  have e₁ : |V x y/fy - R.C x y| ≤ k := (h₂ n m N hn hN x y).trans (by linarith [abs_nonneg b])
  have e₂ : |V y z/√(fy*fz) - R.C y z| ≤ k := by
    have h := h₃ n m N hn hN y z
    rw [abs_sub_comm] at h
    exact h.trans (by linarith [le_abs_self b])
  have e₃ : |V z x/fz - R.C z x| ≤ k := by
    have h := h₂ n m N hn hN x z
    rw [show (P.ring_valid n m N).C x z = V z x from (P.ring_valid n m N).C_symm z x,
      show R.C x z = R.C z x from R.ok.C_symm z x] at h
    exact h.trans (by linarith [abs_nonneg b])
  have s₁ := h₁ n m N hn hN x y z
  have s₂ := edges_three (div_nonneg (hV x y) hy0.le) (div_nonneg (hV y z) hsq.le)
    (div_nonneg (hV z x) hz0.le) (hC x y) (hC y z) (hC z x) e₁ e₂ e₃
  have big {V' g C' : ℝ} (hg : 0 < g) (hg' : g ≤ 25) (hC' : 0 ≤ C') (hV' : 0 ≤ V') (h : |V'/g - C'| ≤ k) :
      V' ≤ 25*(1+k)*(C'+1) := by
    have h1 : V'/g ≤ (1+k)*(C'+1) := by nlinarith [(abs_le.mp h).2]
    have h2 : V' = g*(V'/g) := by field_simp
    rw [h2,mul_assoc]
    exact mul_le_mul hg' h1 (by positivity) (by norm_num)
  have m₁ := missing_mono (hV x y) (hV y z) (hV z x) (big hy0 hy.2 (hC x y) (hV x y) e₁)
    (big hsq hsq' (hC y z) (hV y z) e₂) (big hz0 hz.2 (hC z x) (hV z x) e₃)
  rw [missing_scale] at m₁
  let T := ∑' l, triTerm (fun i => P.ringImage n m N i x y)
      (fun i => P.ringImage n m N i y z) (fun i => P.ringImage n m N i z x) l
  have hd : 1 ≤ fy^3*fz^3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hy.1) (one_le_pow₀ hz.1)
  have hsr : P.srTri F x y z = (T - V x y^2*V y z^2*V z x^2)/(fy^3*fz^3) +
      ((V x y/fy)^2*(V y z/√(fy*fz))^2*(V z x/fz)^2 - R.C x y^2*R.C y z^2*R.C z x^2) := by
    have h : (V x y/fy)^2*(V y z/√(fy*fz))^2*(V z x/fz)^2 =
        V x y^2*V y z^2*V z x^2/(fy^3*fz^3) := by
      rw [div_pow (V y z),hsqq]
      field_simp
    rw [h]
    change T/(fy^3*fz^3) - R.C x y^2*R.C y z^2*R.C z x^2 = _
    ring
  rw [hsr]
  refine (abs_add_le _ _).trans ?_
  have t₁ : |(T - V x y^2*V y z^2*V z x^2)/(fy^3*fz^3)| ≤ 2*J*((25*(1+k))^5*
      missing (R.C x y+1) (R.C y z+1) (R.C z x+1)) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < fy^3*fz^3)]
    exact (div_le_self (abs_nonneg _) hd).trans (s₁.trans (mul_le_mul_of_nonneg_left m₁ (by positivity)))
  exact (add_le_add t₁ s₂).trans_eq (by ring)

theorem row_power : ∃ s : ℝ, 0 ≤ s ∧ ∀ (n m N : ℕ) [NeZero n] [NeZero m] [NeZero N], 2 ≤ n →
    ∀ x, ∑ y, (P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).mesh.w y *
      ((P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).C x y + 1)^(8/3:ℝ) ≤ s := by
  let F := P.smoothFactor ℓ hℓ hT
  let ν := P.coordMeasure F
  let a := 24*(3*heatConstant)^((5:ℝ)/3)
  let w := 25^3*ν.real univ
  have ha : 0 ≤ a := by have := heatConstant_pos; unfold a; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  refine ⟨2^(8/3:ℝ)*(a+w),by positivity,fun n m N _ _ _ hn x => ?_⟩
  let R := P.ringModel F n m N
  let Q := P.partition hℓ hT n m N
  have hG := P.chart_heat hℓ hT hn m N
  have h₁ := Thermal.freeResolvent_row_L8_3 hG (v := 1) le_rfl x
  rw [R.ok.free_eq hG] at h₁
  have h₂ : ∑ y, R.mesh.w y ≤ w := by
    have h := Q.sum_eq (fun _ => 1)
    simp only [mul_one] at h
    rw [← h]
    have hi : (∫ _y : Coordinates, (25^3:ℝ) ∂ν) = w := by
      rw [integral_const,smul_eq_mul,mul_comm]
    rw [← hi]
    exact integral_mono (Q.integrable_step Q.density) (integrable_const _)
      fun y => (P.partition_bounds hℓ hT _).2
  have hC (s t : RingSites n m N) : 0 ≤ R.C s t := by
    have h := Thermal.freeResolvent_nonneg hG (v := 1) s t
    rw [R.ok.free_eq hG] at h
    exact h
  have hp (y) : R.mesh.w y*(R.C x y+1)^(8/3:ℝ) ≤
      2^(8/3:ℝ)*(R.mesh.w y*R.C x y^(8/3:ℝ) + R.mesh.w y) := by
    have hy := hC x y
    have h : (R.C x y+1)^(8/3:ℝ) ≤ 2^(8/3:ℝ)*(R.C x y^(8/3:ℝ)+1) := by
      let k := max (R.C x y) 1
      have hk : 0 ≤ k := zero_le_one.trans (le_max_right _ _)
      refine (Real.rpow_le_rpow (by linarith) (show R.C x y+1 ≤ 2*k by
        linarith [le_max_left (R.C x y) 1,le_max_right (R.C x y) 1]) (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num) hk]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h0 := Real.rpow_nonneg hy (8/3:ℝ)
      rcases max_choice (R.C x y) 1 with h | h <;> rw [show k = _ from h]
      · linarith
      · rw [Real.one_rpow]; linarith
    calc _ ≤ R.mesh.w y*(2^(8/3:ℝ)*(R.C x y^(8/3:ℝ)+1)) :=
          mul_le_mul_of_nonneg_left h (R.ok.pos y).le
      _ = _ := by ring
  refine (Finset.sum_le_sum fun y _ => hp y).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)

/-- The rows of the power 16/15, uniformly in all counts and in the base site. -/
theorem srTri_power : ∃ s : ℝ, 0 ≤ s ∧ ∀ (n m N : ℕ) [NeZero n] [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    ∀ x, ∑ y, ∑ z, (P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).mesh.w y *
      (P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).mesh.w z *
        |P.srTri (P.smoothFactor ℓ hℓ hT) x y z|^(16/15:ℝ) ≤ s := by
  obtain ⟨c,hc,h₁⟩ := srTri_bound P hℓ hT
  obtain ⟨s,hs,h₂⟩ := row_power P hℓ hT
  let k := c^(16/15:ℝ)*3^(16/15:ℝ)
  have hk : 0 ≤ k := by positivity
  refine ⟨k*(3*s^2),by positivity,fun n m N _ _ _ hn hN x => ?_⟩
  let R := P.ringModel (P.smoothFactor ℓ hℓ hT) n m N
  have hG := P.chart_heat hℓ hT hn m N
  have hC (s t : RingSites n m N) : 1 ≤ R.C s t + 1 := by
    have h := Thermal.freeResolvent_nonneg hG (v := 1) s t
    rw [R.ok.free_eq hG] at h
    change 0 ≤ R.C s t at h
    linarith
  let p := fun s t : RingSites n m N => (R.C s t+1)^(8/3:ℝ)
  have hp (s t) : 0 ≤ p s t := Real.rpow_nonneg (zero_le_one.trans (hC s t)) _
  have hsym (s t) : p s t = p t s := by
    unfold p
    rw [show R.C s t = R.C t s from R.ok.C_symm t s]
  have hw (y) : 0 ≤ R.mesh.w y := (R.ok.pos y).le
  have hrow (x) : ∑ y, R.mesh.w y*p x y ≤ s := h₂ n m N hn x
  have hr0 (x) : 0 ≤ ∑ y, R.mesh.w y*p x y := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (hp x y)
  have hb (y z) : |P.srTri (P.smoothFactor ℓ hℓ hT) x y z|^(16/15:ℝ) ≤
      k*(p x y*p y z + p x y*p x z + p x z*p z y) := by
    have h := Real.rpow_le_rpow (abs_nonneg _) (h₁ n m N hn hN x y z) (by norm_num : (0:ℝ) ≤ 16/15)
    rw [Real.mul_rpow hc (missing_nonneg (by linarith [hC x y]) (by linarith [hC y z])
      (by linarith [hC z x]))] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (missing_power (hC x y) (hC y z) (hC z x))
      (by positivity)).trans (le_of_eq ?_))
    change c^(16/15:ℝ)*(3^(16/15:ℝ)*(p x y*p y z + p z x*p x y + p y z*p z x)) = _
    rw [hsym z x,hsym z y]
    unfold k
    ring
  have h3 : ∑ y, ∑ z, R.mesh.w y*R.mesh.w z*(p x y*p x z) ≤ s*s := by
    have he : ∑ y, ∑ z, R.mesh.w y*R.mesh.w z*(p x y*p x z) =
        (∑ y, R.mesh.w y*p x y)*(∑ z, R.mesh.w z*p x z) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    rw [he]
    exact mul_le_mul (hrow x) (hrow x) (hr0 x) hs
  have h4 : ∑ y, ∑ z, R.mesh.w y*R.mesh.w z*(p x y*p y z) ≤ s*s := by
    calc _ = ∑ y, (R.mesh.w y*p x y)*∑ z, R.mesh.w z*p y z := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ∑ y, (R.mesh.w y*p x y)*s := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hrow y) (mul_nonneg (hw y) (hp x y))
      _ = (∑ y, R.mesh.w y*p x y)*s := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow x) hs
  have h5 : ∑ y, ∑ z, R.mesh.w y*R.mesh.w z*(p x z*p z y) ≤ s*s := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) h4
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  have h6 : ∑ y, ∑ z, R.mesh.w y*R.mesh.w z*|P.srTri (P.smoothFactor ℓ hℓ hT) x y z|^(16/15:ℝ) ≤
      ∑ y, ∑ z, k*(R.mesh.w y*R.mesh.w z*(p x y*p y z) + R.mesh.w y*R.mesh.w z*(p x y*p x z) +
        R.mesh.w y*R.mesh.w z*(p x z*p z y)) := by
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
    refine (mul_le_mul_of_nonneg_left (hb y z) (mul_nonneg (hw y) (hw z))).trans_eq ?_
    ring
  refine h6.trans ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hk
  linarith

end Ordered.Profile.Built.TriGrid
end
