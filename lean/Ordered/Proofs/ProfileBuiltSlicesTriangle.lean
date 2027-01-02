-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSlicesRows

/-! The triangle row of the line against the one on the cycle. One changed squared edge costs one power, and the remaining sum is bounded by three row norms. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.Profile.Built.SlicesTriangle
open Longitude Thermal Thermal.Varying Charts.Latitude RingModes SlicesImages

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (g : Longitude.Grid b R) [NeZero g.m] [NeZero g.N]

/-- Line kernel between two places. -/
abbrev line (p : ℤ) (x y : SlicesModes.Place n g) := P.lineKernel g p x y

omit [NeZero g.N] in
theorem line_nonneg (p : ℤ) (x y : SlicesModes.Place n g) : 0 ≤ line P g p x y :=
  (Fold.line_nonneg (P.H g) x y p).trans_eq (P.line_eq g x y p)

omit [NeZero g.N] in
theorem line_flip (p : ℤ) (x y : SlicesModes.Place n g) : line P g (-p) y x = line P g p x y := by
  change green P.pos P.rings g.e (-p) _ _ = green P.pos P.rings g.e p _ _
  rw [green_even]
  exact spectral_flip _ _ _ _ _

theorem line_lift (i j : Model.IndexAt n g) (m : ℤ) :
    line P g (Winding.delta i.1 j.1+m*g.N) i.2 j.2 = P.wrap g i j m := (P.line_eq g _ _ _).symm

/-- Any lag with the right residue is one of the images. -/
theorem line_cov (i j : Model.IndexAt n g) (p : ℤ) (hp : (p : ZMod g.N) = SlicesTime.clock j - SlicesTime.clock i) :
    line P g p i.2 j.2 ≤ cov P g i j := by
  have h : ((Winding.delta i.1 j.1 : ℤ) : ZMod g.N) = p := by rw [hp,LineWalk.delta_cast]; rfl
  obtain ⟨m,hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ g.N).mp h
  have : p = Winding.delta i.1 j.1+m*g.N := by linarith
  rw [this,line_lift]
  exact le_hasSum (P.wrap_sum g i j) m fun k _ => P.wrap_nonneg g i j k

theorem far_small (hb : 1 ≤ b) (p : ℤ) (x y : SlicesModes.Place n g) (hp : 1/2 ≤ |(p:ℝ)*g.e|) :
    line P g p x y ≤ Model.imageCost := by
  have hp' : 1 ≤ (g.N:ℝ)*g.e := hb.trans_eq g.period.symm
  have h := (LineWalk.fold g.he (P.space g (le_refl spatialConstant)).heat hp').images x y p {0}
    (fun i hi => by rw [Finset.mem_singleton.mp hi,zero_mul,add_zero]; exact hp)
  rw [Finset.sum_singleton,zero_mul,add_zero] at h
  exact (P.line_eq g x y p).symm.trans_le h

/-- Contribution of one pair of vertices on the cycle to the line triangle. -/
def cellTerm (i j l : Model.IndexAt n g) (q : ℤ × ℤ) : ℝ :=
  P.wrap g i j q.1^2*line P g ((Winding.delta i.1 l.1+q.2*g.N)-(Winding.delta i.1 j.1+q.1*g.N)) j.2 l.2^2*
    P.wrap g i l q.2^2

theorem middle_cov (i j l : Model.IndexAt n g) (q : ℤ × ℤ) :
    line P g ((Winding.delta i.1 l.1+q.2*g.N)-(Winding.delta i.1 j.1+q.1*g.N)) j.2 l.2 ≤ cov P g j l := by
  apply line_cov
  push_cast
  rw [LineWalk.delta_cast,LineWalk.delta_cast,ZMod.natCast_self]
  change _ = ((l.1.val:ZMod g.N)) - (j.1.val:ZMod g.N)
  ring

theorem cell_sum (i j l : Model.IndexAt n g) : Summable (cellTerm P g i j l) ∧
    (∑' q, cellTerm P g i j l q) ≤ cov P g i j^2*cov P g j l^2*cov P g i l^2 := by
  obtain ⟨s1,h1⟩ := power_sum (P.wrap_nonneg g i j) (P.wrap_sum g i j) 1
  obtain ⟨s2,h2⟩ := power_sum (P.wrap_nonneg g i l) (P.wrap_sum g i l) 1
  norm_num at s1 h1 s2 h2
  have hp := s1.mul_of_nonneg s2 (fun m => sq_nonneg _) (fun m => sq_nonneg _)
  have hle (q : ℤ × ℤ) : cellTerm P g i j l q ≤
      cov P g j l^2*(P.wrap g i j q.1^2*P.wrap g i l q.2^2) := by
    have := pow_le_pow_left₀ (line_nonneg P g _ _ _) (middle_cov P g i j l q) 2
    unfold cellTerm
    calc _ = line P g ((Winding.delta i.1 l.1+q.2*g.N)-(Winding.delta i.1 j.1+q.1*g.N)) j.2 l.2^2*
          (P.wrap g i j q.1^2*P.wrap g i l q.2^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  have hs := Summable.of_nonneg_of_le (fun q => by unfold cellTerm; positivity) hle (hp.mul_left _)
  refine ⟨hs,(hs.tsum_le_tsum hle (hp.mul_left _)).trans ?_⟩
  rw [tsum_mul_left,← s1.tsum_mul_tsum s2 hp]
  have h0 : 0 ≤ ∑' m, P.wrap g i l m^2 := tsum_nonneg fun m => sq_nonneg _
  calc _ ≤ cov P g j l^2*(cov P g i j^2*cov P g i l^2) := by gcongr
    _ = _ := by ring

/-- The triangle row of the line as a sum over the cycle. -/
theorem line_triangle (i : Model.IndexAt n g) :
    (∑' p : ℤ × ℤ, ∑ y, ∑ z, (g.e*(P.S g).weight y)*(g.e*(P.S g).weight z)*
      (P.lineKernel g p.1 i.2 y^2*P.lineKernel g (p.2-p.1) y z^2*P.lineKernel g (-p.2) z i.2^2)) =
    ∑ j, ∑ l, P.volumeCell g j*P.volumeCell g l*∑' q, cellTerm P g i j l q := by
  let F (p : ℤ × ℤ) := ∑ y, ∑ z, (g.e*(P.S g).weight y)*(g.e*(P.S g).weight z)*
      (P.lineKernel g p.1 i.2 y^2*P.lineKernel g (p.2-p.1) y z^2*P.lineKernel g (-p.2) z i.2^2)
  let e : (Fin g.N × Fin g.N) × (ℤ × ℤ) ≃ ℤ × ℤ :=
    (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr (lifts i.1) (lifts i.1))
  have hF (s r : Fin g.N) (q : ℤ × ℤ) : F (e ((s,r),q)) = ∑ y, ∑ z,
      P.volumeCell g (s,y)*P.volumeCell g (r,z)*cellTerm P g i (s,y) (r,z) q := by
    have he : e ((s,r),q) = (Winding.delta i.1 s+q.1*g.N,Winding.delta i.1 r+q.2*g.N) :=
      Prod.ext (lifts_apply _ _ _) (lifts_apply _ _ _)
    rw [he]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    unfold cellTerm
    rw [← line_lift P g i (s,y),← line_lift P g i (r,z)]
    have hf := line_flip P g (Winding.delta i.1 r+q.2*g.N) i.2 z
    unfold line at hf ⊢
    rw [hf]
    rfl
  have hc (s r : Fin g.N) : Summable fun q => F (e ((s,r),q)) := by
    simp only [hF]
    exact summable_sum fun y _ => summable_sum fun z _ => (cell_sum P g i (s,y) (r,z)).1.mul_left _
  have h0 (p : ℤ × ℤ) : 0 ≤ F p := by
    refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => ?_
    have h1 := ((SlicesModes.space_heat P g).hw y).le
    have h2 := ((SlicesModes.space_heat P g).hw z).le
    have := g.he.le
    positivity
  have hs : Summable fun q => F (e q) :=
    (summable_prod_of_nonneg fun q => h0 _).mpr ⟨fun a => hc a.1 a.2,(hasSum_fintype _).summable⟩
  change ∑' p, F p = _
  rw [← e.tsum_eq F,hs.tsum_prod,tsum_fintype,Fintype.sum_prod_type]
  simp only [hF]
  have hr (s r : Fin g.N) : (∑' q, ∑ y, ∑ z, P.volumeCell g (s,y)*P.volumeCell g (r,z)*
      cellTerm P g i (s,y) (r,z) q) = ∑ y, ∑ z, P.volumeCell g (s,y)*P.volumeCell g (r,z)*
        ∑' q, cellTerm P g i (s,y) (r,z) q := by
    rw [Summable.tsum_finsetSum fun y _ => summable_sum fun z _ =>
      (cell_sum P g i (s,y) (r,z)).1.mul_left _]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Summable.tsum_finsetSum fun z _ => (cell_sum P g i (s,y) (r,z)).1.mul_left _]
    exact Finset.sum_congr rfl fun z _ => tsum_mul_left
  simp only [hr]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]

/-- Lower bound at one pair of vertices. The missing part costs one power of one edge. -/
theorem cell_defect (hb : 1 ≤ b) (h16 : 16 ≤ (g.N:ℝ)*g.e) (i j l : Model.IndexAt n g) :
    cov P g i j^2*cov P g j l^2*cov P g i l^2 - (∑' q, cellTerm P g i j l q) ≤
      2*Model.imageCost*(cov P g i j*cov P g j l^2*cov P g i l^2+
        cov P g j l*cov P g i j^2*cov P g i l^2+cov P g i l*cov P g i j^2*cov P g j l^2) := by
  have hc := Model.imageCost_nonneg
  have w0 (a b : Model.IndexAt n g) : 0 ≤ P.wrap g a b 0 := P.wrap_nonneg g a b 0
  have hw (a b : Model.IndexAt n g) : P.wrap g a b 0 ≤ cov P g a b := by
    linarith [(omitted_range P g hb a b).1,show omitted P g a b = cov P g a b-P.wrap g a b 0 from rfl]
  have ho (a b : Model.IndexAt n g) : cov P g a b-P.wrap g a b 0 ≤ Model.imageCost :=
    (omitted_range P g hb a b).2
  have hC (a b : Model.IndexAt n g) : 0 ≤ cov P g a b := (w0 a b).trans (hw a b)
  have ht0 : 0 ≤ ∑' q, cellTerm P g i j l q :=
    tsum_nonneg fun q => by unfold cellTerm; positivity
  have h1 := hC i j
  have h2 := hC j l
  have h3 := hC i l
  have hgN : (0:ℤ) < g.N := by exact_mod_cast g.hN
  have big {a b : Model.IndexAt n g} (h : ¬4*|Winding.delta a.1 b.1| < (g.N:ℤ)) :
      cov P g a b ≤ 2*Model.imageCost := by
    have h' : (g.N:ℝ) ≤ 4*|(Winding.delta a.1 b.1:ℝ)| := by exact_mod_cast not_lt.mp h
    have hf := far_small P g hb (Winding.delta a.1 b.1) a.2 b.2 (by
      rw [abs_mul,abs_of_pos g.he]
      have := mul_le_mul_of_nonneg_right h' g.he.le
      linarith)
    have hl := line_lift P g a b 0
    rw [zero_mul,add_zero] at hl
    rw [hl] at hf
    linarith [ho a b]
  have drop {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx2 : x ≤ 2*Model.imageCost) :
      x^2*y ≤ 2*Model.imageCost*(x*y) := by
    calc _ = x*(x*y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hx2 (by positivity)
  by_cases k1 : 4*|Winding.delta i.1 j.1| < (g.N:ℤ)
  · by_cases k2 : 4*|Winding.delta i.1 l.1| < (g.N:ℤ)
    · have hd : Winding.delta i.1 l.1 - Winding.delta i.1 j.1 = Winding.delta j.1 l.1 := by
        have hcast : ((Winding.delta j.1 l.1 : ℤ) : ZMod g.N) =
            ((Winding.delta i.1 l.1-Winding.delta i.1 j.1 : ℤ) : ZMod g.N) := by
          push_cast
          rw [LineWalk.delta_cast,LineWalk.delta_cast,LineWalk.delta_cast]
          ring
        obtain ⟨m,hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ g.N).mp hcast
        have h5 := abs_lt.mp (show |Winding.delta i.1 j.1| < (g.N:ℤ) by linarith [abs_nonneg (Winding.delta i.1 j.1)])
        have h6 := Winding.nearest j.1 l.1
        have h7 := le_abs_self (Winding.delta i.1 j.1)
        have h8 := neg_abs_le (Winding.delta i.1 j.1)
        have h9 := le_abs_self (Winding.delta i.1 l.1)
        have h10 := neg_abs_le (Winding.delta i.1 l.1)
        have h11 := le_abs_self (Winding.delta j.1 l.1)
        have h12 := neg_abs_le (Winding.delta j.1 l.1)
        have hm1 : m < 1 := by
          by_contra! h
          have := mul_le_mul_of_nonneg_left h hgN.le
          linarith
        have hm2 : -1 < m := by
          by_contra! h
          have := mul_le_mul_of_nonneg_left h hgN.le
          linarith
        have : m = 0 := by omega
        rw [this,mul_zero] at hm
        linarith
      have hz : cellTerm P g i j l (0,0) =
          P.wrap g i j 0^2*P.wrap g j l 0^2*P.wrap g i l 0^2 := by
        unfold cellTerm
        dsimp only
        have hl := line_lift P g j l 0
        rw [zero_mul,add_zero] at hl
        rw [zero_mul,add_zero,add_zero,hd,hl]
      have hle := (cell_sum P g i j l).1.le_tsum (0,0) fun q _ => by unfold cellTerm; positivity
      rw [hz] at hle
      have := edges (w0 i j) (w0 j l) (w0 i l) (hw i j) (hw j l) (hw i l) (ho i j) (ho j l) (ho i l)
      linarith
    · have := drop (y := cov P g i j^2*cov P g j l^2) h3 (by positivity) (big k2)
      have p1 : 0 ≤ cov P g i j*cov P g j l^2*cov P g i l^2 := by positivity
      have p2 : 0 ≤ cov P g j l*cov P g i j^2*cov P g i l^2 := by positivity
      nlinarith [mul_nonneg hc p1,mul_nonneg hc p2]
  · have := drop (y := cov P g j l^2*cov P g i l^2) h1 (by positivity) (big k1)
    have p1 : 0 ≤ cov P g j l*cov P g i j^2*cov P g i l^2 := by positivity
    have p2 : 0 ≤ cov P g i l*cov P g i j^2*cov P g j l^2 := by positivity
    nlinarith [mul_nonneg hc p1,mul_nonneg hc p2]

/-- The triangle rows of the line and of the cycle differ by a constant. -/
theorem triangle_defect (hb : 1 ≤ b) (h16 : 16 ≤ (g.N:ℝ)*g.e) {S T : ℝ}
    (hS : ∀ i, ∑ j, P.volumeCell g j*cov P g i j^2 ≤ S)
    (hT : ∀ i, ∑ j, P.volumeCell g j*cov P g i j^((8:ℝ)/3) ≤ T)
    (hs : ∀ i j, cov P g j i = cov P g i j) (i : Model.IndexAt n g) :
    |(∑ j, ∑ l, P.volumeCell g j*P.volumeCell g l*∑' q, cellTerm P g i j l q) -
      ∑ j, ∑ l, P.volumeCell g j*P.volumeCell g l*Scale.triangle (cov P g) i j l| ≤
        2*Model.imageCost*(3*(S+T)*T) := by
  have hw (j : Model.IndexAt n g) := (P.volume_positive g j).le
  have hC (a b : Model.IndexAt n g) : 0 ≤ cov P g a b := by
    linarith [(omitted_range P g hb a b).1,P.wrap_nonneg g a b 0,
      show omitted P g a b = cov P g a b-P.wrap g a b 0 from rfl]
  have hr := rows_bound hw hC hs hS hT i
  have e (j l : Model.IndexAt n g) : Scale.triangle (cov P g) i j l =
      cov P g i j^2*cov P g j l^2*cov P g i l^2 := by unfold Scale.triangle; rw [hs i l]
  rw [abs_sub_comm,← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib,← mul_sub,e]
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (hw j) (hw l)) (sub_nonneg.mpr (cell_sum P g i j l).2))]
  refine le_trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (cell_defect P g hb h16 i j l) (mul_nonneg (hw j) (hw l))) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hr
    (mul_nonneg zero_le_two Model.imageCost_nonneg))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

end Ordered.Profile.Built.SlicesTriangle
end
