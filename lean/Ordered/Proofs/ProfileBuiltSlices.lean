-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSlicesStrips

/-! The dyadic heat windows of the ring covariance with the energy, translation, increment, diagonal, cube and strip estimates. One constant serves all radii at least eight and all ring counts. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Ordered.Profile.Built.SlicesFinal
open Collars Curvature Pressure Annular Thermal RingModes SlicesImages SlicesRing ScaleEvolution
open Charts.Latitude (spatial_pos)

variable {n : ℕ} {R lam mu b : ℝ}

section Final
variable (P : Model n R (period R)) (g : Longitude.Grid (period R) R) [NeZero g.m] [NeZero g.N]
  (hN : 16 ≤ g.N) (he1 : g.e ≤ 1) (hR : 8 ≤ R)

include hN he1 hR in
theorem estimate (hl : 0 < lam) (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 5) (d : ℝ → ℝ)
    (hd : ∀ t ∈ Icc (1:ℝ) 5, |d t| ≤ residualBound lam mu FiniteParts.Flux.Homogeneous.fp) :
    ∃ W : (P.graph g).Windows (total lam mu b), W.Inputs (collect fun i => P.lineRows g (at' g i).2)
      (fun _ => lam*x) (fun _ => d x/2) (fun i => lam*(ramp R hb).patch x (Model.timeAt g (at' g i)))
      (fun i => d ((ramp R hb).patch x (Model.timeAt g (at' g i)))/2) (area R) := by
  have hR0 : 0 < R := by linarith
  have h16 := period_large hR
  have hb1 : 1 ≤ period R := by linarith
  have hH := heatBound_pos
  have hB := spatial_pos
  have hS := squareRow_pos
  have hT := highRow_pos
  have hc := Model.imageCost_nonneg
  have hr : 0 ≤ residualBound lam mu FiniteParts.Flux.Homogeneous.fp := (abs_nonneg _).trans (hd 1 (by norm_num))
  have hV : 0 < swing lam b := by unfold swing; positivity
  have hL : 0 < slope lam b := by unfold slope; positivity
  have hM : 0 < strip b := by unfold strip; positivity
  have hI : 8*heatBound+4 ≤ inner b := by unfold inner; nlinarith [mul_pos hB hM]
  have hI0 : 0 < inner b := by linarith
  have hE : 0 ≤ envelope := by unfold envelope; positivity
  have hA := area_nonneg R
  have hA' : area R = 4*Real.pi*R^2 := rfl
  -- nonnegative summands of the total constant
  have p1 : 0 ≤ 32*slope lam b*swing lam b := by positivity
  have p2 : 0 ≤ 400*heatBound*lam*strip b+18*squareRow*swing lam b := by positivity
  have p3 : 0 ≤ 3*Model.imageCost*squareRow := by positivity
  have p4 : 0 ≤ envelope*strip b+96*inner b^3 := by positivity
  have hD : total lam mu b = 1+5*lam+residualBound lam mu FiniteParts.Flux.Homogeneous.fp+(8*heatBound+4)+
    32*slope lam b*swing lam b+18*swing lam b+18*slope lam b+
    (400*heatBound*lam*strip b+18*squareRow*swing lam b)+Model.imageCost+
    3*Model.imageCost*squareRow+strip b+(envelope*strip b+96*inner b^3) := rfl
  have hD0 : 8*heatBound+4 ≤ total lam mu b := by linarith
  let W := windows P g hN hb1 hD0
  -- the two profiles on the cycle
  let a (u : ZMod g.N) : ℝ := lam*SlicesRamp.masked (N := g.N) R hb x g.e u
  have ha1 (u : ZMod g.N) : |a (u+1)-a u| ≤ slope lam b*g.e := by
    rw [← mul_sub,abs_mul,abs_of_pos hl]
    refine (mul_le_mul_of_nonneg_left (SlicesRamp.masked_uniform g.he g.period (by linarith) hb hx u)
      hl.le).trans_eq ?_
    unfold slope; ring
  have ha2 : SlicesTime.variation a ≤ swing lam b := by
    have h := SlicesRamp.masked_variation (N := g.N) g.he g.period hR0 hb hx he1
    have e : SlicesTime.variation a = lam*SlicesTime.variation (SlicesRamp.masked (N := g.N) R hb x g.e) := by
      unfold SlicesTime.variation
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by rw [← mul_sub,abs_mul,abs_of_pos hl]
    rw [e]
    exact mul_le_mul_of_nonneg_left h hl.le
  have hlk (i : Fin (Model.Count n g)) : lam*(ramp R hb).patch x (Model.timeAt g (at' g i)) =
      a (hour g (at' g i)) := by
    change _ = lam*(ramp R hb).patch x ((hour g (at' g i)).val*g.e)
    rw [hour_time]
  let ρ := near (N := g.N) R b g.e
  have hρ (u) : 0 ≤ ρ u := by change 0 ≤ near R b g.e u; unfold near; split_ifs <;> norm_num
  have hρM : ∑ u, g.e*ρ u ≤ strip b := by
    refine (SlicesRamp.count_gap (N := g.N) (R := R) g.he (show 0 ≤ 2*b by positivity)).trans ?_
    unfold strip; linarith
  have hfar (t : ℝ) (h : ¬gap R t ≤ 2*b) : (ramp R hb).patch x t = x := by
    unfold Mask.patch
    rw [SlicesRamp.mask_one hb (not_le.mp h).le]; ring
  let f (u : ZMod g.N) := |lam*x-a u|
  have hf (u) : f u ≤ 4*lam*ρ u := by
    change |lam*x-lam*(ramp R hb).patch x (u.val*g.e)| ≤ 4*lam*near R b g.e u
    unfold near
    by_cases h : gap R (u.val*g.e) ≤ 2*b
    · rw [ite_eq_left h,← mul_sub,abs_mul,abs_of_pos hl]
      have hp := (ramp R hb).patch_mem hR0 hx (SlicesRamp.time_mem g.he g.period u)
      have : |x-(ramp R hb).patch x (u.val*g.e)| ≤ 4 := by
        rw [abs_le]; constructor <;> linarith [hp.1,hp.2,hx.1,hx.2]
      nlinarith
    · rw [ite_eq_right h,hfar _ h]; simp
  have hf2 : SlicesTime.variation f ≤ swing lam b := by
    refine le_trans (Finset.sum_le_sum fun u _ => ?_) ha2
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
  have hmem (i : Fin (Model.Count n g)) : Model.timeAt g (at' g i) ∈ Icc 0 (period R) := Model.timeRange g _
  have hpatch (i : Fin (Model.Count n g)) := (ramp R hb).patch_mem hR0 hx (hmem i)
  have hkb (y : ℝ) (hy : y ∈ Icc (1:ℝ) 5) : |lam*y| ≤ total lam mu b := by
    rw [abs_of_pos (mul_pos hl (by linarith [hy.1]))]
    nlinarith [hy.2]
  have hdb (y : ℝ) (hy : y ∈ Icc (1:ℝ) 5) : |d y/2| ≤ total lam mu b := by
    rw [abs_div,abs_two]
    linarith [hd y hy,abs_nonneg (d y)]
  have wH (k : ℕ) (i j : Fin (Model.Count n g)) : W.H k i j = Windows.slice (P.time g) k (at' g i) (at' g j) := rfl
  have pr (k : ℕ) (F : Model.IndexAt n g → Model.IndexAt n g → ℝ) :
      Scale.pair (P.graph g).w (fun i j => F (at' g i) (at' g j)*W.H k i j) =
        Scale.pair (P.volumeCell g) (fun y z => Windows.slice (P.time g) k y z*F y z) :=
    (pair_index P g fun y z => F y z*Windows.slice (P.time g) k y z).trans
      (Scale.pair_congr _ fun y z => mul_comm _ _)
  have rad (k : ℕ) := Scale.radius_pos k
  refine ⟨W,?_⟩
  refine {
    one := by linarith
    area := hA
    test := fun i => hkb x hx
    base := fun i => hkb _ (hpatch i)
    btest := fun i => hdb x hx
    bbase := fun i => hdb _ (hpatch i)
    energy₁ := fun k => ?_
    energy₂ := fun k => ?_
    translation₁ := fun k => ?_
    translation₂ := fun k => ?_
    first := fun i k => ?_
    increments := fun k => ?_
    diagonal := fun i => ?_
    cube := fun i => ?_
    strips := ?_ }
  · simp only [sub_self]
    have := rad k
    have hD1 : 0 ≤ total lam mu b := by linarith
    refine le_trans (le_of_eq ?_) (show 0 ≤ total lam mu b*area R*Scale.radius k^4 by positivity)
    simp [Scale.pair]
  · simp only [hlk]
    rw [pr k fun y z => (a (hour g y)-a (hour g z))^2]
    refine (time_second P g hN hb1 ha2 ha1 k).trans ?_
    rw [← hA']
    have : 32*slope lam b*swing lam b*(area R*Scale.radius k^4) ≤ total lam mu b*(area R*Scale.radius k^4) :=
      mul_le_mul_of_nonneg_right (by linarith) (by have := rad k; positivity)
    linarith
  · simp only [sub_self]
    have := rad k
    have hD1 : 0 ≤ total lam mu b := by linarith
    refine le_trans (le_of_eq ?_) (show 0 ≤ total lam mu b*area R*Scale.radius k^3 by positivity)
    simp [Scale.pair]
  · simp only [hlk]
    rw [pr k fun y z => |a (hour g y)-a (hour g z)|]
    refine (time_first P g hN hb1 ha2 k).trans ?_
    rw [← hA']
    have : 18*swing lam b*(area R*Scale.radius k^3) ≤ total lam mu b*(area R*Scale.radius k^3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by have := rad k; positivity)
    linarith
  · simp only [hlk]
    have e := single_index P g fun z => |a (hour g (at' g i))-a (hour g z)| *
      Windows.slice (P.time g) k (at' g i) z
    refine e.trans_le ?_
    have h := time_row P g hN hb1 ha1 k (at' g i)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => by dsimp only; ring)) (h.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by have := rad k; positivity)
  · have hfk (i : Fin (Model.Count n g)) : |((fun _ => lam*x) - (fun i => lam*(ramp R hb).patch x (Model.timeAt g (at' g i))) :
        Fin (Model.Count n g) → ℝ) i| = f (hour g (at' g i)) := by
      change |lam*x-lam*(ramp R hb).patch x (Model.timeAt g (at' g i))| = _
      rw [hlk]
    have hdist (i j : Fin (Model.Count n g)) : Collars.Grid.Windows.distance (P.graph g) i j =
        Scale.single (P.volumeCell g) (fun m =>
          (freeResolvent (P.time g) 1 m (at' g i)-freeResolvent (P.time g) 1 m (at' g j))^2) := by
      change (∑ m, (P.graph g).w m*((P.graph g).C m i-(P.graph g).C m j)^2) = _
      refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (single_index P g fun m =>
        (freeResolvent (P.time g) 1 m (at' g i)-freeResolvent (P.time g) 1 m (at' g j))^2)
      have e1 := graph_cov P g hN hb1 m i
      have e2 := graph_cov P g hN hb1 m j
      rw [e1,e2]
    simp only [hfk,hdist,wH]
    rw [pair_index P g fun y z => f (hour g y)*Scale.single (P.volumeCell g) (fun m =>
      (freeResolvent (P.time g) 1 m y-freeResolvent (P.time g) 1 m z)^2)*Windows.slice (P.time g) k y z]
    have h := SlicesHeat.increments (ring_heat P g hN hb1) k (f := fun y => f (hour g y))
      (fun y => abs_nonneg _) hS.le (square_row P g hN hb1) (time_first P g hN hb1 hf2 k)
    refine h.trans ?_
    have hm := time_mass P g hN hb1 (f := f) (by positivity : 0 ≤ 4*lam) hf hρM
    rw [← hA'] at hm ⊢
    have hq := rad k
    have k1 := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 100*heatBound*Scale.radius k^3 by positivity)
    have k2 : (400*heatBound*lam*strip b+18*squareRow*swing lam b)*(area R*Scale.radius k^3) ≤
        total lam mu b*(area R*Scale.radius k^3) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · have h := omitted_range P g hb1 (at' g i) (at' g i)
    have e := delta_eq P g hN hb1 i
    change |(P.graph g).delta (collect fun i => P.lineRows g (at' g i).2) i| ≤ total lam mu b
    rw [e,abs_of_nonneg h.1]
    linarith [h.2]
  · have h := cube_defect P g hN hb1 (at' g i)
    rw [← cube_eq P g i,← rows_cube P g hN hb1 i] at h
    exact h.trans (by linarith)
  · let r (i : Fin (Model.Count n g)) := ρ (hour g (at' g i))
    have hrM : Scale.single (P.graph g).w r ≤ area R*strip b := strip_mass P g hN hb1 hρM
    refine ⟨r,fun i => hρ _,fun i hi => ?_,hrM.trans ?_,?_⟩
    · have hg : ¬gap R (Model.timeAt g (at' g i)) ≤ 2*b := by
        intro h
        have : r i = 1 := by
          change near R b g.e (hour g (at' g i)) = 1
          unfold near
          rw [hour_time,ite_eq_left h]
        linarith
      have := hfar _ hg
      constructor
      · change lam*x = lam*(ramp R hb).patch x (Model.timeAt g (at' g i))
        rw [this]
      · change d x/2 = d ((ramp R hb).patch x (Model.timeAt g (at' g i)))/2
        rw [this]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) hA
    · exact (strip_images P g hN hb1 h16 hb hρ hρM).trans (mul_le_mul_of_nonneg_right (by linarith) hA)

end Final

/-- The heat windows of the ring covariance satisfy all window estimates with one constant for all radii at least eight and all ring counts. -/
theorem exists_ring_windows (hl : 0 < lam) (mu : ℝ) (hb : 0 < b) : ∃ d₀ : ℝ,
    ∀ (B : Budget), withConstants B = B → ∀ (R : ℝ) (K : Kernel R B), 8 ≤ R → ∀ (n : ℕ) (hn : 2 ≤ n),
      ∃ lower : ℕ, ∀ j ≥ lower, ∀ x ∈ Icc (1:ℝ) 5, let Q := graph K hn hl mu j
        ∃ W : Q.G.Windows d₀, W.Inputs (collect Q.F) (Q.k fun _ => x) (Q.b fun _ => x)
          (Q.k ((ramp R hb).patch x)) (Q.b ((ramp R hb).patch x)) (area R) := by
  refine ⟨total lam mu b,fun B hB R K hR n hn => ?_⟩
  refine ⟨max 6 ⌈period R⌉₊,fun j hj x hx => ?_⟩
  let P := model K hn hl mu
  let g := full P.pos j
  let _ : NeZero g.N := ⟨g.hN.ne'⟩
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  have hgN : g.N = 2*(j+2) := rfl
  have hj6 : 6 ≤ j := (le_max_left _ _).trans hj
  have hjp : period R ≤ j := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hj))
  have he1 : g.e ≤ 1 := by
    have h := g.period
    have h2 : (g.N:ℝ) = 2*(j+2) := by rw [hgN]; push_cast; ring
    have he := g.he
    by_contra! h3
    rw [h2] at h
    nlinarith
  have hfp : B.fp = FiniteParts.Flux.Homogeneous.fp := (congrArg Budget.fp hB).symm
  refine estimate P g (by omega) he1 hR hl hb hx (d K lam mu) fun t ht => ?_
  rw [← hfp]
  exact residual K ht

end Ordered.Profile.Built.SlicesFinal
end
