-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltDyadicGap
public import Ordered.Proofs.ProfileBuiltFlatRowsLimit

/-! The periodic Green function read on the infinite lattice. In the central cell it obeys the bounds of the flat rows against the lattice function, and it has a limit at almost every point. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology Classical
namespace Ordered.Profile.Built.Dyadic
open Thermal Rectangular
open Flat (X Z cell SiteBound)

variable {N : ℕ} [NeZero N] {ε : ℝ}

def cls (N : ℕ) (z : Z) : Cell N N N := ((z 0 : ZMod N),(z 1 : ZMod N),(z 2 : ZMod N))
def rep (x : Cell N N N) : Z := ![x.1.valMinAbs,x.2.1.valMinAbs,x.2.2.valMinAbs]
def Central (N : ℕ) (z : Z) : Prop := ∀ d, -(N:ℤ) < z d*2 ∧ z d*2 ≤ N

def lat (ε : ℝ) (z : Z) : ℝ := Flat.kernel 1 ε z
def per (N : ℕ) [NeZero N] (ε : ℝ) (z : Z) : ℝ := periodic ε (cls N z)
def inner (N : ℕ) [NeZero N] (ε : ℝ) (z : Z) : ℝ := if Central N z then per N ε z else 0

theorem cls_rep (x : Cell N N N) : cls N (rep x) = x := by
  simp [cls,rep]

theorem rep_central (x : Cell N N N) : Central N (rep x) := by
  have h (y : ZMod N) : -(N:ℤ) < y.valMinAbs*2 ∧ y.valMinAbs*2 ≤ N :=
    ((ZMod.valMinAbs_spec y _).mp rfl).2
  intro d
  fin_cases d
  · exact h x.1
  · exact h x.2.1
  · exact h x.2.2

theorem central_val {z : Z} (h : Central N z) (d : Fin 3) : ((z d : ZMod N)).valMinAbs = z d :=
  (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,h d⟩

theorem rep_cls {z : Z} (h : Central N z) : rep (cls N z) = z := by
  funext d
  fin_cases d
  · exact central_val h 0
  · exact central_val h 1
  · exact central_val h 2

theorem lat_eq (ε : ℝ) (z : Z) : green ε (z 0,z 1,z 2) = lat ε z := by
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [small,Flat.layer,Flat.box]
  ring

theorem per_central {z : Z} (h : Central N z) : per N ε z = lat ε z + gap ε (cls N z) := by
  have h' : lift (cls N z) 0 = (z 0,z 1,z 2) := by
    simp only [lift,axis,cls,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,central_val h]
  rw [gap,h',lat_eq]
  unfold per; ring

theorem inner_central {z : Z} (h : Central N z) : inner N ε z = lat ε z + gap ε (cls N z) :=
  (ite_eq_left h).trans (per_central h)

theorem not_central_zero : Central N (0 : Z) := by
  intro d
  have := NeZero.pos N
  simp only [Pi.zero_apply,zero_mul]
  constructor <;> omega

/-- Sums over the box as sums over the lattice. -/
theorem box_sum (F : ℝ → ℝ) (h0 : F 0 = 0) (ε : ℝ) :
    HasSum (fun z => F (inner N ε z)) (∑ x : Cell N N N, F (periodic ε x)) := by
  have hi : Function.Injective (rep : Cell N N N → Z) := fun x y h => by
    rw [← cls_rep x,← cls_rep y,h]
  refine (hi.hasSum_iff ?_).mp ?_
  · intro z hz
    have hc : ¬ Central N z := fun h => hz ⟨cls N z,rep_cls h⟩
    rw [inner,ite_eq_right hc,h0]
  · refine (hasSum_fintype _).congr_fun fun x => ?_
    simp only [Function.comp_apply,inner,rep_central,ite_true,per,cls_rep]

theorem coordinate (ε : ℝ) (z : Z) (d : Fin 3) : |(z d:ℝ)*ε| ≤ ‖Flat.pos ε z‖ := norm_le_pi_norm (Flat.pos ε z) d

theorem central_norm (he : 0 < ε) {z : Z} (h : Central N z) : ‖Flat.pos ε z‖ ≤ (N:ℝ)*ε/2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun d => ?_
  change |(z d:ℝ)*ε| ≤ _
  obtain ⟨h1,h2⟩ := h d
  have h1' : -(N:ℝ) ≤ (z d:ℝ)*2 := by exact_mod_cast h1.le
  have h2' : (z d:ℝ)*2 ≤ N := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> nlinarith

theorem outer_norm (he : 0 < ε) {z : Z} (h : ¬ Central N z) : (N:ℝ)*ε/2 ≤ ‖Flat.pos ε z‖ := by
  unfold Central at h
  push Not at h
  obtain ⟨d,hd⟩ := h
  refine le_trans ?_ (coordinate ε z d)
  by_cases h1 : -(N:ℤ) < z d*2
  · have h2 : (N:ℝ) ≤ (z d:ℝ)*2 := by exact_mod_cast (hd h1).le
    exact le_trans (by nlinarith) (le_abs_self _)
  · have h2 : (z d:ℝ)*2 ≤ -(N:ℝ) := by exact_mod_cast not_lt.mp h1
    exact le_trans (by nlinarith) (neg_le_abs _)

def side (H : ℝ) (N : ℕ) (ε : ℝ) : Prop := 2 ≤ N ∧ 0 < ε ∧ (N:ℝ)*ε = H

theorem side.shape {H : ℝ} (hH : 1 ≤ H) (h : side H N ε) : Shape N N N ε :=
  have hp : 1 ≤ (N:ℝ)*ε := by rw [h.2.2]; exact hH
  ⟨h.1,h.1,h.1,h.2.1,hp,hp,hp⟩

theorem side.mesh_le {H : ℝ} (h : side H N ε) : ε ≤ H := by
  have h1 : (2:ℝ) ≤ N := by exact_mod_cast h.1
  have := h.2.1
  rw [← h.2.2]
  nlinarith

/-- A far site obeys the bounds with either value set to zero. -/
theorem far_site {C c h R e m d : ℝ} (hh : 0 < h) (hR : h ≤ R) (he : 0 ≤ e) (hm : 0 ≤ m)
    (e1 : e*R ≤ C) (m1 : m*R ≤ C) (e2 : e*R^2 ≤ C) (m2 : m*R^2 ≤ C) (hd : |d| ≤ C)
    (hc : C ≤ c) (h1 : C/h ≤ c) (h2 : (C/h+C)/√h ≤ c) : SiteBound c R e m d := by
  have hC := (abs_nonneg _).trans hd
  have hR' := hh.trans_le hR
  have ho {x : ℝ} (hx : 0 ≤ x) (hx1 : x*R ≤ C) : x ≤ C/h := by
    rw [le_div_iff₀ hh]
    exact (mul_le_mul_of_nonneg_left hR hx).trans hx1
  have g : |e-m| ≤ C/h := abs_le.mpr ⟨by linarith [ho hm m1],by linarith [ho he e1]⟩
  refine ⟨he,hm,e1.trans hc,m1.trans hc,e2.trans hc,m2.trans hc,g.trans h1,hd.trans hc,?_⟩
  have hs : 0 < √h := Real.sqrt_pos.mpr hh
  have hc0 : 0 ≤ c := hC.trans hc
  calc
    |e-m-d| ≤ C/h+C := (abs_sub _ _).trans (add_le_add g hd)
    _ ≤ c*√h := (div_le_iff₀ hs).mp h2
    _ ≤ c*√R := by gcongr

/-- One constant for all meshes of a given side. -/
theorem site_bound {H : ℝ} (hH : 1 ≤ H) : ∃ C : ℝ, ∀ (N : ℕ) [NeZero N] (ε : ℝ), side H N ε → ∀ z : Z,
    SiteBound C (ε + ‖Flat.pos ε z‖) (inner N ε z) (lat ε z) (gap ε (0 : Cell N N N)) ∧
    SiteBound C (ε + ‖Flat.pos ε z‖) (inner N ε z) (inner N ε z) 0 ∧
    (H/4 ≤ ε + ‖Flat.pos ε z‖ → SiteBound C (ε + ‖Flat.pos ε z‖) 0 (inner N ε z) 0) := by
  let c1 := 2*(74*(2+(1:ℝ)⁻¹)*π)
  let c2 := 2*(74*∫ s in Ioi (0:ℝ), Flat.weight 1 s)
  let g := ∫ u in Ioi (0:ℝ), gapCost*(u^(-(1/2):ℝ)*exp (-(1/2)*u))
  let k := 4*gapCost+1000
  have hK : 0 < gapCost := by norm_num [gapCost]
  have hH0 : 0 < H := zero_lt_one.trans_le hH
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
  have P := hN.shape hH
  have he := P.step
  let R := ε + ‖Flat.pos ε z‖
  have hR : 0 < R := by have := norm_nonneg (Flat.pos ε z); positivity
  have hm0 : 0 ≤ lat ε z := Flat.kernel_nonneg 1 he z
  have hm1 : lat ε z*R ≤ c1 := Flat.kernel_near one_pos he le_rfl z
  have hm2 : lat ε z*R^2 ≤ c2 := Flat.kernel_far one_pos he le_rfl z
  have hg (x : Cell N N N) : 0 ≤ gap ε x ∧ gap ε x ≤ g := gap_bound P x
  have hgC : g ≤ C := by unfold C; nlinarith [mul_nonneg hg0 hH0.le,mul_nonneg hg0 (sq_nonneg (2*H))]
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
    · rw [inner,ite_eq_right hz,zero_mul,zero_mul]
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
        refine (gap_holder P (cls N z) hR (hb 0) (hb 1) (hb 2)).trans ?_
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

/-! Limits. -/

/-- Points of the space at which no coordinate is on a face of a translate of the box. -/
def Regular (H : ℝ) (v : X) : Prop := ∀ d : Fin 3, ∀ n : ℤ, v d ≠ H/2 + n*H

theorem regular_ae {H : ℝ} : ∀ᵐ v : X, Regular H v := by
  refine ae_all_iff.mpr fun d => ae_all_iff.mpr fun n => ?_
  have h : volume {v : X | v d = H/2 + n*H} = 0 := by
    rw [volume_pi]
    exact Measure.pi_hyperplane _ d _
  exact measure_eq_zero_iff_ae_notMem.mp h

/-- The sequences of meshes of one side. -/
structure Refining (H : ℝ) (N : ℕ → ℕ) (ε : ℕ → ℝ) : Prop where
  sides : ∀ i, side H (N i) (ε i)
  limit : Tendsto ε atTop (𝓝 0)

theorem Refining.nonzero {H : ℝ} {N : ℕ → ℕ} {ε : ℕ → ℝ} (h : Refining H N ε) (i : ℕ) : NeZero (N i) :=
  ⟨by have := (h.sides i).1; omega⟩

/-- Convergence in the open central box. -/
theorem central_limit {H : ℝ} (hH : 1 ≤ H) {v : X} (hv : ∀ d, |v d| < H/2) {N : ℕ → ℕ} [∀ i, NeZero (N i)]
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
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hl (d : Fin 3) : Tendsto (fun i => (((z i d : ZMod (N i))).valMinAbs:ℝ)*ε i) atTop (𝓝 (v d)) := by
    refine ((tendsto_pi_nhds.mp hz) d).congr' ?_
    filter_upwards [hc] with i hi
    rw [central_val hi]; rfl
  exact gap_limit hH0 (fun d => (hv d).le.trans (by linarith)) (fun i => (h.sides i).shape hH) h.limit
    (fun i => (h.sides i).2.2) (hl 0) (hl 1) (hl 2)

theorem pos_shift (ε : ℝ) (N : ℕ) (z : Z) (n : Z) (d : Fin 3) :
    Flat.pos ε (fun d => z d + n d*N) d = Flat.pos ε z d + n d*((N:ℝ)*ε) := by
  simp only [Flat.pos]; push_cast; ring

theorem per_shift (ε : ℝ) (z n : Z) : per N ε (fun d => z d + n d*N) = per N ε z := by
  unfold per cls; simp

/-- The limit of the periodic function at any regular point, independent of the meshes. -/
theorem per_limit {H : ℝ} (hH : 1 ≤ H) {v : X} (hv : Regular H v) : ∃ L : ℝ,
    ∀ {N : ℕ → ℕ} [∀ i, NeZero (N i)] {ε : ℕ → ℝ}, Refining H N ε → ∀ {z : ℕ → Z},
      Tendsto (fun i => Flat.pos (ε i) (z i)) atTop (𝓝 v) → (∀ n : Z, v ≠ fun d => n d*H) →
      Tendsto (fun i => per (N i) (ε i) (z i)) atTop (𝓝 L) := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  let n : Z := fun d => -round (v d/H)
  let w : X := fun d => v d + n d*H
  have hw (d : Fin 3) : |w d| < H/2 := by
    have h1 := abs_sub_round (v d/H)
    have h2 : w d = (v d/H - round (v d/H))*H := by
      simp only [w,n]; push_cast; field_simp; ring
    have h3 : |w d| ≤ H/2 := by
      rw [h2,abs_mul,abs_of_pos hH0]; nlinarith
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

/-- The same for the function cut to the central box. -/
theorem inner_limit {H : ℝ} (hH : 1 ≤ H) {v : X} (hv : Regular H v) : ∃ L : ℝ,
    ∀ {N : ℕ → ℕ} [∀ i, NeZero (N i)] {ε : ℕ → ℝ}, Refining H N ε → ∀ {z : ℕ → Z},
      Tendsto (fun i => Flat.pos (ε i) (z i)) atTop (𝓝 v) → (∀ n : Z, v ≠ fun d => n d*H) →
      Tendsto (fun i => inner (N i) (ε i) (z i)) atTop (𝓝 L) := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH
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

end Ordered.Profile.Built.Dyadic
end
