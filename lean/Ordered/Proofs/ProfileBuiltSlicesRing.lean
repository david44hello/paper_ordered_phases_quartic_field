-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSlicesHeat
public import Ordered.Proofs.ProfileBuiltSlicesRamp
public import Ordered.Proofs.ProfileBuiltSlicesTriangle

/-! The window estimates on the native labels of the ring graph, for functions of time and for the omitted images. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.Profile.Built.SlicesRing
open Longitude Thermal Thermal.Varying Charts.Latitude RingModes SlicesImages SlicesModes ScaleEvolution
open SlicesTime (variation)

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (g : Longitude.Grid b R) [NeZero g.m] [NeZero g.N]

/-- Time label of a site. -/
abbrev hour (x : Model.IndexAt n g) : ZMod g.N := SlicesTime.clock x

theorem weight_total : ∑ y, (P.S g).weight y = 4*Real.pi*R^2 := by
  have h := sphere_volume R (show 0 < n by have := P.rings; omega) g.m
  rw [← h,← (Model.enumeration n g).sum_comp]
  exact Finset.sum_congr rfl fun y _ => P.volume_site g y

/-- Numerical heat bound of the cycle times the sphere. -/
def heatBound : ℝ := 4*16*spatialConstant
def squareRow : ℝ := 7*heatBound
def highRow : ℝ := 24*(3*heatBound)^((5:ℝ)/3)

theorem heatBound_pos : 0 < heatBound := by have := spatial_pos; unfold heatBound; positivity
theorem squareRow_pos : 0 < squareRow := by have := heatBound_pos; unfold squareRow; positivity
theorem highRow_pos : 0 < highRow := by have := heatBound_pos; unfold highRow; positivity

section Long
variable (hN : 16 ≤ g.N) (hb : 1 ≤ b)
include hN hb

theorem ring_heat : MarkovHeatSemigroup (P.volumeCell g) (P.variableLap g) (P.time g) heatBound :=
  P.heat g (by omega) hb

theorem square_row (i : Model.IndexAt n g) : ∑ j, P.volumeCell g j*cov P g i j^2 ≤ squareRow := by
  have h := freeResolvent_row_L2 (ring_heat P g hN hb) (v := 1) le_rfl i
  rw [Real.sqrt_one,inv_one,mul_one] at h
  exact h

theorem high_row (i : Model.IndexAt n g) :
    ∑ j, P.volumeCell g j*cov P g i j^((8:ℝ)/3) ≤ highRow :=
  freeResolvent_row_L8_3 (ring_heat P g hN hb) le_rfl i

variable {a : ZMod g.N → ℝ} {V ℓ : ℝ}

theorem time_first (hV : variation a ≤ V) (k : ℕ) :
    Scale.pair (P.volumeCell g) (fun x y => Windows.slice (P.time g) k x y*|a (hour g x)-a (hour g y)|) ≤
      18*((4*Real.pi*R^2)*V)*Scale.radius k^3 := by
  have hV0 := (SlicesTime.variation_nonneg a).trans hV
  refine SlicesHeat.first (ring_heat P g hN hb) k (by positivity) fun t ht => ?_
  have h1 := SlicesTime.pair_time (N := g.N) (ε := g.e) (space_heat P g) ht.le (fun u v => |a u-a v|)
  refine h1.trans_le ?_
  rw [weight_total]
  exact (mul_le_mul_of_nonneg_left ((SlicesTime.translation (by omega) g.he ht.le).trans
    (mul_le_mul_of_nonneg_right hV (Real.sqrt_nonneg _)))
      (show 0 ≤ 4*Real.pi*R^2 by positivity)).trans_eq (by ring)

theorem time_second (hV : variation a ≤ V) (hl : ∀ u, |a (u+1)-a u| ≤ ℓ*g.e) (k : ℕ) :
    Scale.pair (P.volumeCell g) (fun x y => Windows.slice (P.time g) k x y*(a (hour g x)-a (hour g y))^2) ≤
      16*((4*Real.pi*R^2)*(2*ℓ*V))*Scale.radius k^4 := by
  have hV0 := (SlicesTime.variation_nonneg a).trans hV
  have hl0 : 0 ≤ ℓ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hl 0)) g.he
  refine SlicesHeat.second (ring_heat P g hN hb) k (by positivity) fun t ht => ?_
  have h1 := SlicesTime.pair_time (N := g.N) (ε := g.e) (space_heat P g) ht.le (fun u v => (a u-a v)^2)
  refine h1.trans_le ?_
  rw [weight_total]
  exact (mul_le_mul_of_nonneg_left ((SlicesTime.squares (by omega) g.he ht.le hl).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hl0) (show 0 ≤ 2*t by linarith)))
      (show 0 ≤ 4*Real.pi*R^2 by positivity)).trans_eq (by ring)

theorem time_row (hl : ∀ u, |a (u+1)-a u| ≤ ℓ*g.e) (k : ℕ) (x : Model.IndexAt n g) :
    Scale.single (P.volumeCell g) (fun y => Windows.slice (P.time g) k x y*|a (hour g x)-a (hour g y)|) ≤
      18*ℓ*Scale.radius k^3 := by
  have hl0 : 0 ≤ ℓ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hl 0)) g.he
  refine SlicesHeat.first_row (ring_heat P g hN hb) k x hl0 fun t ht => ?_
  have h1 := SlicesTime.row_time (N := g.N) (ε := g.e) (space_heat P g) ht.le
    (fun v => |a (hour g x)-a v|) x
  exact h1.trans_le (SlicesTime.one_row (by omega) g.he ht.le hl _)

/-- Mass of a function of time bounded on the strips. -/
theorem time_mass {f ρ : ZMod g.N → ℝ} {q M : ℝ} (hq : 0 ≤ q) (hf : ∀ u, f u ≤ q*ρ u)
    (hM : ∑ u, g.e*ρ u ≤ M) :
    Scale.single (P.volumeCell g) (fun x => f (hour g x)) ≤ (4*Real.pi*R^2)*(q*M) := by
  have h1 := SlicesTime.single_time (N := g.N) (ω := (P.S g).weight) (ε := g.e) f
  refine h1.trans_le ?_
  rw [weight_total]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ ∑ u, q*(g.e*ρ u) := Finset.sum_le_sum fun u _ => by
        have := mul_le_mul_of_nonneg_left (hf u) g.he.le
        linarith
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hM hq

/-- The increment of the omitted images on one window, localized in time. -/
theorem omitted_window (h16 : 16 ≤ b) {ρ : ZMod g.N → ℝ} (hρ : ∀ u, 0 ≤ ρ u) {M : ℝ}
    (hM : ∑ u, g.e*ρ u ≤ M) (k : ℕ) :
    Scale.pair (P.volumeCell g) (fun x y => Windows.slice (P.time g) k x y*
      (ρ (hour g x)*|omitted P g x y-omitted P g x x|)) ≤
      18*(14*spatialConstant*(4*Real.pi*R^2)*M)*Scale.radius k^3 := by
  have hB := spatial_pos
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun u _ => mul_nonneg g.he.le (hρ u)).trans hM
  have h := ring_heat P g hN hb
  have hNe : 16 ≤ (g.N:ℝ)*g.e := h16.trans_eq g.period.symm
  refine SlicesHeat.first h k (by positivity) fun t ht => ?_
  have hp x y := h.nonneg t ht.le x y
  have hs : Real.sqrt t ≤ Real.sqrt (2*t) := Real.sqrt_le_sqrt (by linarith)
  have e1 : Scale.pair (P.volumeCell g) (fun x y => P.time g t x y*
      (ρ (hour g x)*(2*spatialConstant*TimeWalk.circle g.e (hour g x) (hour g y)))) ≤
      2*spatialConstant*(4*Real.pi*R^2)*M*Real.sqrt (2*t) := by
    have h1 := SlicesTime.pair_time (N := g.N) (ε := g.e) (space_heat P g) ht.le
      (fun u v => ρ u*(2*spatialConstant*TimeWalk.circle g.e u v))
    refine h1.trans_le ?_
    rw [weight_total]
    have h2 (u : ZMod g.N) : ∑ v, g.e*g.e*(TimeWalk.heat g.e t u v*
        (ρ u*(2*spatialConstant*TimeWalk.circle g.e u v))) ≤
        g.e*ρ u*(2*spatialConstant*Real.sqrt (2*t)) := by
      calc _ = g.e*ρ u*(2*spatialConstant*∑ v, g.e*TimeWalk.heat g.e t u v*TimeWalk.circle g.e u v) := by
            rw [Finset.mul_sum,Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (TimeWalk.first_moment (by omega) g.he ht.le u) (by positivity)) (mul_nonneg g.he.le (hρ u))
    calc _ ≤ (4*Real.pi*R^2)*∑ u, g.e*ρ u*(2*spatialConstant*Real.sqrt (2*t)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => h2 u) (by positivity)
      _ ≤ (4*Real.pi*R^2)*(M*(2*spatialConstant*Real.sqrt (2*t))) := by
          rw [← Finset.sum_mul]
          gcongr
      _ = _ := by ring
  have e2 : Scale.pair (P.volumeCell g) (fun x y => P.time g t x y*
      (ρ (hour g x)*|drift P g (g.N*g.e) x.2 y.2|)) ≤
      12*spatialConstant*(4*Real.pi*R^2)*M*Real.sqrt (2*t) := by
    have h1 := SlicesTime.pair_space (N := g.N) (ε := g.e) (s := t) (ω := (P.S g).weight)
      (σ := space P g) (by omega) g.he ρ (fun x y => |drift P g (g.N*g.e) x y|)
    refine h1.trans_le ?_
    have h2 := drift_le P g hN rfl hNe ht
    rw [weight_total] at h2
    have h3 : 0 ≤ 12*spatialConstant*(4*Real.pi*R^2)*Real.sqrt t := by positivity
    calc _ ≤ (∑ u, g.e*ρ u)*(12*spatialConstant*(4*Real.pi*R^2)*Real.sqrt t) :=
          mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun u _ => mul_nonneg g.he.le (hρ u))
      _ ≤ M*(12*spatialConstant*(4*Real.pi*R^2)*Real.sqrt (2*t)) := by gcongr
      _ = _ := by ring
  calc _ ≤ Scale.pair (P.volumeCell g) (fun x y => P.time g t x y*
        (ρ (hour g x)*(2*spatialConstant*TimeWalk.circle g.e (hour g x) (hour g y)))+
          P.time g t x y*(ρ (hour g x)*|drift P g (g.N*g.e) x.2 y.2|)) := by
        refine Scale.pair_mono (fun x => (h.hω x).le) fun x y => ?_
        rw [← mul_add,← mul_add]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hρ _)) (hp x y)
        have := mul_le_mul_of_nonneg_left (lag_circle g x y) (show 0 ≤ 2*spatialConstant by positivity)
        linarith [omitted_step P g hN hNe x y]
    _ = _ + _ := Scale.pair_add _ _ _
    _ ≤ _ := add_le_add e1 e2
    _ = _ := by ring

/-- The cube row of the line against the one on the cycle. -/
theorem cube_defect (i : Model.IndexAt n g) :
    |(∑ j, P.volumeCell g j*∑' m, P.wrap g i j m^3)-∑ j, P.volumeCell g j*cov P g i j^3| ≤
      3*Model.imageCost*squareRow := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ j, 3*Model.imageCost*(P.volumeCell g j*cov P g i j^2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hw := (P.volume_positive g j).le
        have hW := P.wrap_sum g i j
        obtain ⟨-,a1,a2⟩ := tail_sum (P.wrap_nonneg g i j) hW 2
        norm_num at a1 a2
        have h0 := P.wrap_nonneg g i j 0
        have ho := omitted_range P g hb i j
        unfold omitted at ho
        have hC : 0 ≤ cov P g i j := by linarith [ho.1]
        have hup := (power_sum (P.wrap_nonneg g i j) hW 2).2
        norm_num at hup
        rw [← mul_sub,abs_mul,abs_of_nonneg hw,abs_sub_comm,abs_of_nonneg (by linarith)]
        have key : cov P g i j^3-(∑' m, P.wrap g i j m^3) ≤ 3*Model.imageCost*cov P g i j^2 := by
          have k1 : cov P g i j^3-P.wrap g i j 0^3 =
              (cov P g i j-P.wrap g i j 0)*(cov P g i j^2+cov P g i j*P.wrap g i j 0+P.wrap g i j 0^2) := by ring
          have k2 : cov P g i j^2+cov P g i j*P.wrap g i j 0+P.wrap g i j 0^2 ≤ 3*cov P g i j^2 := by
            nlinarith [ho.1]
          have k3 := mul_le_mul ho.2 k2 (by positivity) Model.imageCost_nonneg
          linarith
        calc _ ≤ P.volumeCell g j*(3*Model.imageCost*cov P g i j^2) := mul_le_mul_of_nonneg_left key hw
          _ = _ := by ring
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (square_row P g hN hb i)
          (mul_nonneg (by norm_num) Model.imageCost_nonneg)

/-- The combined fourth row at one site. -/
theorem fourth_defect (i : Model.IndexAt n g) :
    |(∑ j, P.volumeCell g j*cov P g i j^4)-(∑ j, P.volumeCell g j*∑' m, P.wrap g i j m^4)-
      4*omitted P g i i*∑ j, P.volumeCell g j*∑' m, P.wrap g i j m^3| ≤
      4*(∑ j, P.volumeCell g j*(cov P g i j^3*|omitted P g i j-omitted P g i i|))+
        16*Model.imageCost^2*squareRow := by
  have ho := omitted_range P g hb
  have e : (∑ j, P.volumeCell g j*cov P g i j^4)-(∑ j, P.volumeCell g j*∑' m, P.wrap g i j m^4)-
      4*omitted P g i i*(∑ j, P.volumeCell g j*∑' m, P.wrap g i j m^3) =
      ∑ j, P.volumeCell g j*(cov P g i j^4-(∑' m, P.wrap g i j m^4)-
        4*omitted P g i i*∑' m, P.wrap g i j m^3) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ j, (4*(P.volumeCell g j*(cov P g i j^3*|omitted P g i j-omitted P g i i|))+
        16*Model.imageCost^2*(P.volumeCell g j*cov P g i j^2)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hw := (P.volume_positive g j).le
        have h := fourth_pair (P.wrap_nonneg g i j) (P.wrap_sum g i j) (ho i j).2 (ho i i).1 (ho i i).2
        rw [abs_mul,abs_of_nonneg hw]
        refine (mul_le_mul_of_nonneg_left h hw).trans_eq ?_
        unfold omitted
        ring
    _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left (square_row P g hN hb i)
          (show 0 ≤ 16*Model.imageCost^2 by positivity)
        linarith

end Long

end Ordered.Profile.Built.SlicesRing
end
