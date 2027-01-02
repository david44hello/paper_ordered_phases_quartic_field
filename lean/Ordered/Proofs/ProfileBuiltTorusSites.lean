-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltTorusHolder
public import Ordered.Proofs.ProfileBuiltDyadicSums

/-! The periodic Green function read on the infinite lattice, for a torus of any side: one bound for all meshes of a side, and the limit at almost every point. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology Classical
namespace Ordered.Profile.Built.Short
open Thermal Rectangular Dyadic
open Flat (X Z cell SiteBound)

variable {N : ℕ} [NeZero N] {ε : ℝ}

omit [NeZero N] in
theorem site_bound {H : ℝ} (hH : 0 < H) : ∃ C : ℝ, ∀ (N : ℕ) [NeZero N] (ε : ℝ), side H N ε → ∀ z : Z,
    SiteBound C (ε + ‖Flat.pos ε z‖) (inner N ε z) (lat ε z) (gap ε (0 : Cell N N N)) ∧
    SiteBound C (ε + ‖Flat.pos ε z‖) (inner N ε z) (inner N ε z) 0 ∧
    (H/4 ≤ ε + ‖Flat.pos ε z‖ → SiteBound C (ε + ‖Flat.pos ε z‖) 0 (inner N ε z) 0) := by
  let c1 := 2*(74*(2+(1:ℝ)⁻¹)*π)
  let c2 := 2*(74*∫ s in Ioi (0:ℝ), Flat.weight 1 s)
  let g := ∫ u in Ioi (0:ℝ), gapSide H*(u^(-(1/2):ℝ)*exp (-(1/2)*u))
  let k := 4*gapSide H+1000*cost H^3
  have hK : 0 < gapSide H := gapSide_pos hH
  have hc3 : 0 < cost H^3 := pow_pos (zero_lt_one.trans_le (cost_one hH)) 3
  have hg0 : 0 ≤ g := setIntegral_nonneg measurableSet_Ioi fun u hu =>
    mul_nonneg hK.le (mul_nonneg (rpow_nonneg (le_of_lt hu) _) (exp_pos _).le)
  have hc1 : 0 ≤ c1 := by have := pi_pos; positivity
  have hc2 : 0 ≤ c2 := by
    have : 0 ≤ ∫ s in Ioi (0:ℝ), Flat.weight 1 s :=
      setIntegral_nonneg measurableSet_Ioi fun s _ => Flat.weight_nonneg 1
    positivity
  let C := c1 + c2 + g*(1+2*H+(2*H)^2) + k
  have hk : 0 ≤ k := by positivity
  have hC : 0 ≤ C := by positivity
  let h := H/4
  have hh : 0 < h := by positivity
  let c := C + C/h + (C/h+C)/√h
  have hs : 0 < √h := Real.sqrt_pos.mpr hh
  have q1 : C ≤ c := by unfold c; linarith [div_nonneg hC hh.le,div_nonneg (add_nonneg (div_nonneg hC hh.le) hC) hs.le]
  have q2 : C/h ≤ c := by unfold c; linarith [div_nonneg (add_nonneg (div_nonneg hC hh.le) hC) hs.le]
  have q3 : (C/h+C)/√h ≤ c := by unfold c; linarith [div_nonneg hC hh.le]
  refine ⟨c,fun N _ ε hN z => ?_⟩
  have he := hN.2.1
  let R := ε + ‖Flat.pos ε z‖
  have hR : 0 < R := by have := norm_nonneg (Flat.pos ε z); positivity
  have hm0 : 0 ≤ lat ε z := Flat.kernel_nonneg 1 he z
  have hm1 : lat ε z*R ≤ c1 := Flat.kernel_near one_pos he le_rfl z
  have hm2 : lat ε z*R^2 ≤ c2 := Flat.kernel_far one_pos he le_rfl z
  have hg (x : Cell N N N) : 0 ≤ gap ε x ∧ gap ε x ≤ g := gap_bound hH hN x
  have hgC : g ≤ C := by unfold C; nlinarith [mul_nonneg hg0 hH.le,mul_nonneg hg0 (sq_nonneg (2*H))]
  have hgR : g*(2*H) ≤ g*(1+2*H+(2*H)^2) := by gcongr; nlinarith [sq_nonneg (2*H)]
  have hgR2 : g*(2*H)^2 ≤ g*(1+2*H+(2*H)^2) := by gcongr; nlinarith
  have hgn : 0 ≤ g*(1+2*H+(2*H)^2) := by positivity
  have hd : |gap ε (0 : Cell N N N)| ≤ C := by rw [abs_of_nonneg (hg _).1]; exact (hg _).2.trans hgC
  have hi : 0 ≤ inner N ε z ∧ inner N ε z*R ≤ C ∧ inner N ε z*R^2 ≤ C := by
    by_cases hz : Central N z
    · have hr : R ≤ 2*H := by
        have h1 := central_norm he hz
        rw [hN.2.2] at h1
        have h2 := hN.mesh_le
        change ε + ‖Flat.pos ε z‖ ≤ _
        linarith
      rw [inner_central hz]
      obtain ⟨g1,g2⟩ := hg (cls N z)
      refine ⟨by positivity,?_,?_⟩
      · have h3 : gap ε (cls N z)*R ≤ g*(2*H) := by gcongr
        rw [add_mul]; unfold C; linarith
      · have h3 : gap ε (cls N z)*R^2 ≤ g*(2*H)^2 := by gcongr
        rw [add_mul]; unfold C; linarith
    · rw [Dyadic.inner,ite_eq_right hz,zero_mul,zero_mul]
      exact ⟨le_rfl,hC,hC⟩
  have hl1 : lat ε z*R ≤ C := by unfold C; linarith
  have hl2 : lat ε z*R^2 ≤ C := by unfold C; linarith
  refine ⟨?_,?_,fun hf => ?_⟩
  · by_cases hz : Central N z
    · refine ⟨hi.1,hm0,hi.2.1.trans q1,hl1.trans q1,hi.2.2.trans q1,hl2.trans q1,?_,hd.trans q1,?_⟩
      · rw [inner_central hz,add_sub_cancel_left,abs_of_nonneg (hg _).1]
        exact (hg _).2.trans (hgC.trans q1)
      · rw [inner_central hz,add_sub_cancel_left]
        have hb (d : Fin 3) : |(((z d : ZMod N)).valMinAbs:ℝ)*ε| ≤ R := by
          rw [central_val hz]
          exact (coordinate ε z d).trans (by change _ ≤ ε + _; linarith)
        refine (gap_holder hH hN (cls N z) hR (hb 0) (hb 1) (hb 2)).trans ?_
        rw [← Real.sqrt_eq_rpow]
        have : k ≤ c := by unfold C at q1; linarith
        gcongr
    · have hf : h ≤ R := by
        have h1 := outer_norm he hz
        rw [hN.2.2] at h1
        change H/4 ≤ ε + ‖Flat.pos ε z‖
        linarith
      exact far_site hh hf hi.1 hm0 hi.2.1 hl1 hi.2.2 hl2 hd q1 q2 q3
  · refine ⟨hi.1,hi.1,hi.2.1.trans q1,hi.2.1.trans q1,hi.2.2.trans q1,hi.2.2.trans q1,?_,?_,?_⟩
    · rw [sub_self,abs_zero]; exact hC.trans q1
    · rw [abs_zero]; exact hC.trans q1
    · rw [sub_self,sub_self,abs_zero]; exact mul_nonneg (hC.trans q1) (Real.sqrt_nonneg _)
  · exact far_site hh hf le_rfl hi.1 (by rw [zero_mul]; exact hC) hi.2.1 (by rw [zero_mul]; exact hC)
      hi.2.2 (by rw [abs_zero]; exact hC) q1 q2 q3

omit [NeZero N] in
theorem central_limit {H : ℝ} (hH : 0 < H) {v : X} (hv : ∀ d, |v d| < H/2) {N : ℕ → ℕ} [∀ i, NeZero (N i)]
    {ε : ℕ → ℝ} (h : Refining H N ε) {z : ℕ → Z} (hz : Tendsto (fun i => Flat.pos (ε i) (z i)) atTop (𝓝 v)) :
    (∀ᶠ i in atTop, Central (N i) (z i)) ∧
      Tendsto (fun i => gap (ε i) (cls (N i) (z i))) atTop (𝓝 (gapLimit H v)) := by
  have hc : ∀ᶠ i in atTop, Central (N i) (z i) := by
    have hd (d : Fin 3) : ∀ᶠ i in atTop, -(N i:ℤ) < z i d*2 ∧ z i d*2 ≤ N i := by
      have h1 := ((tendsto_pi_nhds.mp hz) d).abs.eventually (gt_mem_nhds (hv d))
      filter_upwards [h1] with i hi
      have he := (h.sides i).2.1
      have hs := (h.sides i).2.2
      change |(z i d:ℝ)*ε i| < _ at hi
      rw [abs_lt] at hi
      have h2 : -(N i:ℝ) < (z i d:ℝ)*2 := by
        by_contra! hn; nlinarith
      have h3 : (z i d:ℝ)*2 < N i := by
        by_contra! hn; nlinarith
      exact ⟨by exact_mod_cast h2,by exact_mod_cast h3.le⟩
    exact (eventually_all.mpr hd)
  refine ⟨hc,?_⟩
  have hl (d : Fin 3) : Tendsto (fun i => (((z i d : ZMod (N i))).valMinAbs:ℝ)*ε i) atTop (𝓝 (v d)) := by
    refine ((tendsto_pi_nhds.mp hz) d).congr' ?_
    filter_upwards [hc] with i hi
    rw [central_val hi]; rfl
  exact gap_limit hH (fun d => (hv d).le.trans (by linarith)) h.sides h.limit (hl 0) (hl 1) (hl 2)

omit [NeZero N] in
theorem per_limit {H : ℝ} (hH : 0 < H) {v : X} (hv : Regular H v) : ∃ L : ℝ,
    ∀ {N : ℕ → ℕ} [∀ i, NeZero (N i)] {ε : ℕ → ℝ}, Refining H N ε → ∀ {z : ℕ → Z},
      Tendsto (fun i => Flat.pos (ε i) (z i)) atTop (𝓝 v) → (∀ n : Z, v ≠ fun d => n d*H) →
      Tendsto (fun i => per (N i) (ε i) (z i)) atTop (𝓝 L) := by
  let n : Z := fun d => -round (v d/H)
  let w : X := fun d => v d + n d*H
  have hw (d : Fin 3) : |w d| < H/2 := by
    have h1 := abs_sub_round (v d/H)
    have h2 : w d = (v d/H - round (v d/H))*H := by
      simp only [w,n]; push_cast; field_simp; ring
    have h3 : |w d| ≤ H/2 := by
      rw [h2,abs_mul,abs_of_pos hH]; nlinarith
    refine lt_of_le_of_ne h3 fun he => ?_
    rcases (abs_eq (by positivity)).mp he with h4 | h4
    · refine hv d (round (v d/H)) ?_
      simp only [w,n] at h4; push_cast at h4; linarith
    · refine hv d (round (v d/H)-1) ?_
      simp only [w,n] at h4; push_cast at h4 ⊢; linarith
  refine ⟨Flat.field 1 w + gapLimit H w,fun {N} _ {ε} h {z} hz hne => ?_⟩
  let y (i : ℕ) : Z := fun d => z i d + n d*N i
  have hy : Tendsto (fun i => Flat.pos (ε i) (y i)) atTop (𝓝 w) := by
    refine tendsto_pi_nhds.mpr fun d => ?_
    have h1 := ((tendsto_pi_nhds.mp hz) d).add_const ((n d:ℝ)*H)
    refine h1.congr fun i => ?_
    rw [pos_shift,(h.sides i).2.2]
  obtain ⟨hc,hg⟩ := central_limit hH hw h hy
  have hw0 : w ≠ 0 := by
    intro h0
    refine hne (fun d => round (v d/H)) (funext fun d => ?_)
    have h1 := congrFun h0 d
    simp only [w,n,Pi.zero_apply] at h1
    push_cast at h1
    linarith
  have hk := Flat.kernel_limit (q := fun _ => 1) (Eventually.of_forall fun i => (h.sides i).2.1) h.limit
    one_pos tendsto_const_nhds hy hw0
  refine (hk.add hg).congr' ?_
  filter_upwards [hc] with i hi
  rw [← per_shift (ε i) (z i) n]
  exact (per_central hi).symm

omit [NeZero N] in
theorem inner_limit {H : ℝ} (hH : 0 < H) {v : X} (hv : Regular H v) : ∃ L : ℝ,
    ∀ {N : ℕ → ℕ} [∀ i, NeZero (N i)] {ε : ℕ → ℝ}, Refining H N ε → ∀ {z : ℕ → Z},
      Tendsto (fun i => Flat.pos (ε i) (z i)) atTop (𝓝 v) → (∀ n : Z, v ≠ fun d => n d*H) →
      Tendsto (fun i => inner (N i) (ε i) (z i)) atTop (𝓝 L) := by
  by_cases hc : ∀ d, |v d| < H/2
  · obtain ⟨L,hL⟩ := per_limit hH hv
    refine ⟨L,fun {N} _ {ε} h {z} hz hne => ?_⟩
    refine (hL h hz hne).congr' ?_
    filter_upwards [(central_limit hH hc h hz).1] with i hi
    exact (ite_eq_left hi).symm
  · push Not at hc
    obtain ⟨d,hd⟩ := hc
    have hd' : H/2 < |v d| := by
      refine lt_of_le_of_ne hd fun he => ?_
      rcases (abs_eq (by positivity)).mp he.symm with h4 | h4
      · exact hv d 0 (by rw [h4]; simp)
      · exact hv d (-1) (by rw [h4]; push_cast; ring)
    refine ⟨0,fun {N} _ {ε} h {z} hz _ => ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [((tendsto_pi_nhds.mp hz) d).abs.eventually (lt_mem_nhds hd')] with i hi
    refine (ite_eq_right fun hn => ?_).symm
    have h1 := (coordinate (ε i) (z i) d).trans (central_norm (h.sides i).2.1 hn)
    rw [(h.sides i).2.2] at h1
    exact absurd h1 (not_le.mpr hi)

end Ordered.Profile.Built.Short
end
