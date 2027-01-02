-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingImages
public import Ordered.Proofs.LineSource
public import Ordered.Proofs.ChartsUnique

/-! The images of the killed walk on the time cover of the ring graph are the images of the line kernel. Both solve the same equation on the cover and are bounded. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.Charts

namespace Mesh

/-- One row of the product with the time circle, with an arbitrary function of the neighbor. -/
theorem ring_row {I : Type*} [Fintype I] {N : ℕ} [NeZero N] (G : Mesh I) (ε : ℝ) (t : ZMod N) (i : I)
    (A : ℝ) (Φ : ZMod N → I → ℝ) :
    (∑ d : ZMod N × I, (G.product (Equiv.addRight (1:ZMod N)) ε).c (t,i) d * (A - Φ d.1 d.2)) =
      ε * (∑ j, G.c i j * (A - Φ t j)) +
        G.w i / ε * ((A - Φ (t+1) i) + (A - Φ (t-1) i)) := by
  have he (s : ZMod N) (j : I) : (G.product (Equiv.addRight (1:ZMod N)) ε).c (t,i) (s,j) *
      (A - Φ s j) = (if s = t then ε * (G.c i j * (A - Φ t j)) else 0) +
      (if j = i then (if s = t+1 then G.w i / ε * (A - Φ (t+1) i) else 0) +
        (if s = t-1 then G.w i / ε * (A - Φ (t-1) i) else 0) else 0) := by
    have h1 : (t = s+1) ↔ s = t-1 := by rw [eq_comm,eq_sub_iff_add_eq]
    simp only [product,Equiv.coe_addRight,add_mul,ite_mul,zero_mul,h1,
      show (t+1 = s) ↔ s = t+1 from eq_comm,show (t = s) ↔ s = t from eq_comm,
      show (i = j) ↔ j = i from eq_comm]
    congr 1
    · split_ifs with hs
      · rw [hs]; ring
      · rfl
    · by_cases hj : j = i
      · simp only [hj,ite_true]
        congr 1 <;> split_ifs with hs <;> first | rfl | rw [hs]
      · simp only [hj,ite_false]
  rw [Fintype.sum_prod_type]
  simp only [he,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.mul_sum]
  ring

end Mesh

namespace Physical
variable (P : Physical)

theorem walk_image {n : ℕ} (hn : 2 ≤ n) (m : ℕ) {N : ℕ} [NeZero m] [NeZero N] (hN : 3 ≤ N)
    (x y : RingSites n m N) (l : ℤ) :
    (P.ring_valid n m N).image TimeLift.edges x y l = P.ringImage n m N l x y := by
  let ε := P.period/N
  have hε : 0 < ε := div_pos P.period_pos (Nat.cast_pos.mpr (NeZero.pos N))
  let G := Latitude.sphere P.R n m
  have hG : G.Valid := Latitude.sphere_valid P.radius_pos n m
  let A := Latitude.spatial P.hR hn m
  let L := fun (i : Latitude.Sites n m) (p : ℤ) => (P.lineData hn m N).lineGreen 1 y.2 i p
  let g := P.ring_valid n m N
  let δ := fun q : RingSites n m N × ℤ => (y.1.val:ℤ) - q.1.1.val - q.2*N
  let v := fun q : RingSites n m N × ℤ => (P.ring n m N).w y * L q.1.2 (δ q)
  have hw : (P.ring n m N).w y = ε * G.w y.2 := rfl
  have hwy : 0 < (P.ring n m N).w y := g.pos y
  have hb : ∃ b, ∀ q, |v q| ≤ b := by
    refine ⟨(P.ring n m N).w y * ∑ i, (LineWalk.bounded hε A y.2 i).choose,fun q => ?_⟩
    have h0 (i) : 0 ≤ (LineWalk.bounded hε A y.2 i).choose :=
      (abs_nonneg _).trans ((LineWalk.bounded hε A y.2 i).choose_spec 0)
    rw [abs_mul,abs_of_pos hwy]
    exact mul_le_mul_of_nonneg_left (((LineWalk.bounded hε A y.2 q.1.2).choose_spec _).trans
      (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ q.1.2))) hwy.le
  have hs (q : RingSites n m N × ℤ) : v q + (∑ d, (g.cover TimeLift.edges).rate q d *
      (v q - v ((g.cover TimeLift.edges).jump q d))) = Walk.hit q (y,0) := by
    obtain ⟨⟨t,i⟩,k⟩ := q
    let D := (y.1.val:ℤ) - t.val - k*N
    have hi := hG.pos i
    have hj := hG.pos y.2
    have hstep (s : ZMod N) (j : Latitude.Sites n m) :
        v ((g.cover TimeLift.edges).jump ((t,i),k) (s,j)) =
          (P.ring n m N).w y * L j (D - TimeLift.displacement t s) := by
      change (P.ring n m N).w y * L j ((y.1.val:ℤ) - s.val - (k + TimeLift.winding t s)*N) = _
      congr 2
      unfold TimeLift.displacement D
      ring
    have hsum : (∑ d, (g.cover TimeLift.edges).rate ((t,i),k) d *
        (v ((t,i),k) - v ((g.cover TimeLift.edges).jump ((t,i),k) d))) =
        (∑ d : ZMod N × Latitude.Sites n m, (P.ring n m N).c (t,i) d *
          ((P.ring n m N).w y * L i D -
            (P.ring n m N).w y * L d.2 (D - TimeLift.displacement t d.1))) / (ε * G.w i) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hstep]
      change (P.ring n m N).c (t,i) d / (ε * G.w i) * _ = _
      rw [div_mul_eq_mul_div]
    have hrow := G.ring_row ε t i ((P.ring n m N).w y * L i D)
      (fun s j => (P.ring n m N).w y * L j (D - TimeLift.displacement t s))
    have h0 : TimeLift.displacement t t = 0 := by simp [TimeLift.displacement,TimeLift.self]
    rw [TimeLift.forward hN,TimeLift.backward hN,h0,sub_zero,sub_neg_eq_add] at hrow
    rw [hsum]
    change v ((t,i),k) + (∑ d : ZMod N × Latitude.Sites n m,
      (G.product (Equiv.addRight (1:ZMod N)) ε).c (t,i) d * _) / _ = _
    rw [hrow]
    have hsrc := LineWalk.source hε A D y.2 i
    dsimp only at hsrc
    have hlap : Thermal.matAct G.matrix (fun z => (P.lineData hn m N).lineGreen 1 y.2 z D) i =
        (∑ j, G.c i j * (L i D - L j D)) / G.w i := G.matrix_action _ _
    change L i D + Thermal.matAct G.matrix (fun z => (P.lineData hn m N).lineGreen 1 y.2 z D) i +
      (2 * L i D - L i (D+1) - L i (D-1))/ε^2 = _ at hsrc
    rw [hlap] at hsrc
    have hhit : Walk.hit (((t,i),k) : RingSites n m N × ℤ) (y,0) =
        (P.ring n m N).w y * (if y.2 = i ∧ D = 0 then (ε * G.w y.2)⁻¹ else 0) := by
      have hiff : ((((t,i),k) : RingSites n m N × ℤ) = (y,0)) ↔ y.2 = i ∧ D = 0 := by
        constructor
        · intro h
          obtain ⟨h1,h2⟩ := Prod.mk.inj h
          subst h2
          rw [← h1]
          exact ⟨rfl,by simp [D,← h1]⟩
        · rintro ⟨h1,h2⟩
          have ht := ZMod.val_lt t
          have hu := ZMod.val_lt y.1
          have hk : k = 0 := by
            have h3 : (y.1.val:ℤ) - t.val = k*N := by unfold D at h2; linarith
            by_contra hk
            have h4 : (N:ℤ) ≤ |k*N| := by
              rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg N)]
              exact le_mul_of_one_le_left (Int.natCast_nonneg N) (Int.one_le_abs hk)
            rw [← h3] at h4
            have h5 : |(y.1.val:ℤ) - t.val| < N := by
              rw [abs_lt]; constructor <;> omega
            omega
          subst hk
          have h6 : t.val = y.1.val := by unfold D at h2; push_cast at h2; omega
          rw [show t = y.1 from ZMod.val_injective N h6,← h1]
      unfold Walk.hit
      by_cases hh : y.2 = i ∧ D = 0
      · rw [ite_eq_left (hiff.mpr hh),ite_eq_left hh,hw,mul_inv_cancel₀ (hw ▸ hwy).ne']
      · rw [ite_eq_right (fun h => hh (hiff.mp h)),ite_eq_right hh,mul_zero]
    rw [hhit,← hsrc]
    change (P.ring n m N).w y * L i D + _ = _
    simp only [← mul_sub,mul_left_comm (G.c i _) ((P.ring n m N).w y),← Finset.mul_sum]
    generalize (∑ j, G.c i j * (L i D - L j D)) = T
    generalize (P.ring n m N).w y = W
    field_simp
    ring
  have h := congrFun ((g.cover TimeLift.edges).green_unique (g.cover_bounded TimeLift.edges)
    (y,0) hb hs) (x,-l)
  have ht := g.translate TimeLift.edges x y 0 (-l)
  rw [zero_sub,neg_neg] at ht
  have hv : g.image TimeLift.edges x y l = L x.2 (δ (x,-l)) := by
    change (g.cover TimeLift.edges).prob (x,0) (y,l) / _ = _
    rw [← ht,← h]
    exact mul_div_cancel_left₀ _ hwy.ne'
  have hd : δ (x,-l) = raw x y l := by
    unfold δ raw
    ring
  rw [hv,hd]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  change _ * (_ * (Latitude.sphere P.R n m).kernel u y.2 x.2) = _
  rw [hG.kernel_symm]
  rfl

end Physical
end Ordered.Charts
end
