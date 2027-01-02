-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSlicesSquare

/-! The omitted images of the covariance as a mode sum. Their increment is Lipschitz in time at every pair of places, and of order √t under the spatial heat after summation over the places. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.Profile.Built.SlicesModes
open Longitude Thermal Thermal.Varying Charts.Latitude RingModes SlicesScalar

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (g : Longitude.Grid b R) [NeZero g.m]

/-- The increment of the zero lag in the place. -/
def drift (T : ℝ) (x y : Place n g) :=
  ∑ α, P.mode g α x*rest g.e (P.freq g α) T 0*(P.mode g α y-P.mode g α x)

section Long
variable {T : ℝ} (hN : 16 ≤ g.N) (hT : (g.N:ℝ)*g.e = T) (h16 : 16 ≤ T)
include hN hT h16

theorem rests (α : Index n g.m) : 0 ≤ rest g.e (P.freq g α) T 0 ∧
    rest g.e (P.freq g α) T 0 ≤ 2/P.freq g α^4 ∧
      (P.freq g α^2-1)*rest g.e (P.freq g α) T 0 ≤ 2/P.freq g α^4 :=
  rest_zero g.he (freq_one P g α) hN hT h16

/-- Spatial Dirichlet form of one mode under the heat. -/
theorem mode_step {t : ℝ} (ht : 0 ≤ t) (α : Index n g.m) :
    Scale.pair (P.S g).weight (fun x y => space P g t x y*(P.mode g α y-P.mode g α x)^2) ≤
      2*t*(P.freq g α^2-1) := by
  have hh := space_heat P g
  let φ := P.mode g α
  let w := (P.S g).weight
  have hφ : ∑ x, w x*φ x^2 = 1 := by
    have := (P.mode_orthogonal g α α).trans (ite_eq_left rfl)
    rw [← this]
    exact Finset.sum_congr rfl fun x _ => by ring
  have ha (x : Place n g) : ∑ y, w y*space P g t x y*φ y =
      Real.exp (-(t*(P.freq g α^2-1)))*φ x := by
    have e (y : Place n g) : w y*space P g t x y*φ y = ∑ β,
        Real.exp (-(t*(P.freq g β^2-1)))*P.mode g β x*(w y*P.mode g β y*φ y) := by
      rw [space_formula,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun β _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have h (β : Index n g.m) : ∑ y, w y*P.mode g β y*φ y = if β = α then 1 else 0 :=
      P.mode_orthogonal g β α
    simp only [h,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rfl
  have e1 : Scale.pair w (fun x y => space P g t x y*(φ y-φ x)^2) =
      2-2*Real.exp (-(t*(P.freq g α^2-1))) := by
    have e (x y : Place n g) : w x*w y*(space P g t x y*(φ y-φ x)^2) =
        w y*φ y^2*(w x*space P g t y x)+w x*φ x^2*(w y*space P g t x y)-
          2*(w x*φ x*(w y*space P g t x y*φ y)) := by
      rw [hh.symm t ht y x]; ring
    unfold Scale.pair
    simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,ha]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have m (x : Place n g) : ∑ y, w y*space P g t x y = 1 := hh.markov t ht x
    simp only [m,mul_one,hφ]
    have : ∑ x, w x*φ x*(Real.exp (-(t*(P.freq g α^2-1)))*φ x) =
        Real.exp (-(t*(P.freq g α^2-1))) := by
      calc _ = Real.exp (-(t*(P.freq g α^2-1)))*∑ x, w x*φ x^2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        _ = _ := by rw [hφ,mul_one]
    rw [this]; ring
  rw [e1]
  have := Real.add_one_le_exp (-(t*(P.freq g α^2-1)))
  linarith

theorem drift_le {t : ℝ} (ht : 0 < t) :
    Scale.pair (P.S g).weight (fun x y => space P g t x y*|drift P g T x y|) ≤
      12*spatialConstant*(∑ x, (P.S g).weight x)*Real.sqrt t := by
  have hh := space_heat P g
  let w := (P.S g).weight
  let r (α : Index n g.m) := rest g.e (P.freq g α) T 0
  have hr (α : Index n g.m) := rests P g hN hT h16 α
  set κ := Real.sqrt t with hκ
  have hk : 0 < κ := Real.sqrt_pos.mpr ht
  have hk2 : κ*κ = t := Real.mul_self_sqrt ht.le
  have hp (x y : Place n g) : 0 ≤ w x*w y*space P g t x y :=
    mul_nonneg (mul_nonneg (hh.hw x).le (hh.hw y).le) (hh.nonneg t ht.le x y)
  have hsum (c : Index n g.m → ℝ) (hc : ∀ α, c α ≤ 2/P.freq g α^4) :
      ∑ α, c α ≤ 4*spatialConstant*∑ x, w x := by
    have h1 (α : Index n g.m) : c α = ∑ x, w x*(P.mode g α x^2*c α) := by
      have := (P.mode_orthogonal g α α).trans (ite_eq_left rfl)
      calc c α = (∑ x, w x*P.mode g α x*P.mode g α x)*c α := by rw [this,one_mul]
        _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    calc _ = ∑ x, w x*∑ α, P.mode g α x^2*c α := by
          rw [Finset.sum_congr rfl fun α _ => h1 α,Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
      _ ≤ ∑ x, w x*(4*spatialConstant) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hh.hw x).le
          calc _ ≤ ∑ α, 2*(P.mode g α x^2/P.freq g α^4) := Finset.sum_le_sum fun α _ => by
                calc _ ≤ P.mode g α x^2*(2/P.freq g α^4) :=
                      mul_le_mul_of_nonneg_left (hc α) (sq_nonneg _)
                  _ = _ := by ring
            _ = 2*square P g x := by rw [← Finset.mul_sum]; rfl
            _ ≤ _ := by linarith [square_le P g x]
      _ = _ := by rw [← Finset.sum_mul]; ring
  have h1 (x y : Place n g) : |drift P g T x y| ≤ ∑ α, r α*(κ/2*P.mode g α x^2+
      (P.mode g α y-P.mode g α x)^2/(2*κ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [mul_right_comm,abs_mul,abs_of_nonneg (hr α).1,mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hr α).1
    rw [abs_mul]
    have : (κ/2*P.mode g α x^2+(P.mode g α y-P.mode g α x)^2/(2*κ)) -
        |P.mode g α x| * |P.mode g α y-P.mode g α x| =
        (κ*|P.mode g α x|-|P.mode g α y-P.mode g α x|)^2/(2*κ) := by
      rw [← sq_abs (P.mode g α x),← sq_abs (P.mode g α y-P.mode g α x)]
      field_simp
      ring
    have h2 : 0 ≤ (κ*|P.mode g α x|-|P.mode g α y-P.mode g α x|)^2/(2*κ) := by positivity
    linarith
  have h2 (α : Index n g.m) : Scale.pair w (fun x y => space P g t x y*(r α*(κ/2*P.mode g α x^2+
      (P.mode g α y-P.mode g α x)^2/(2*κ)))) ≤ κ/2*r α+κ*((P.freq g α^2-1)*r α) := by
    have e : Scale.pair w (fun x y => space P g t x y*(r α*(κ/2*P.mode g α x^2+
        (P.mode g α y-P.mode g α x)^2/(2*κ)))) = r α*κ/2*(∑ x, w x*P.mode g α x^2)+
          r α/(2*κ)*Scale.pair w (fun x y => space P g t x y*(P.mode g α y-P.mode g α x)^2) := by
      have e1 (x y : Place n g) : w x*w y*(space P g t x y*(r α*(κ/2*P.mode g α x^2+
          (P.mode g α y-P.mode g α x)^2/(2*κ)))) =
          r α*κ/2*(w x*P.mode g α x^2)*(w y*space P g t x y)+
            r α/(2*κ)*(w x*w y*(space P g t x y*(P.mode g α y-P.mode g α x)^2)) := by
        field_simp
      unfold Scale.pair
      simp only [e1,Finset.sum_add_distrib,← Finset.mul_sum]
      have m (x : Place n g) : ∑ y, w y*space P g t x y = 1 := hh.markov t ht.le x
      simp only [m,mul_one,← Finset.mul_sum]
    have hφ : ∑ x, w x*P.mode g α x^2 = 1 := by
      have := (P.mode_orthogonal g α α).trans (ite_eq_left rfl)
      rw [← this]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e,hφ]
    have h3 := mul_le_mul_of_nonneg_left (mode_step P g hN hT h16 ht.le α)
      (div_nonneg (hr α).1 (by positivity : 0 ≤ 2*κ))
    have h4 : r α/(2*κ)*(2*t*(P.freq g α^2-1)) = κ*((P.freq g α^2-1)*r α) := by
      rw [← hk2]; field_simp
    rw [← h4]
    change _ ≤ _ + rest g.e (P.freq g α) T 0/(2*κ)*_
    linarith
  calc _ ≤ Scale.pair w (fun x y => ∑ α, space P g t x y*(r α*(κ/2*P.mode g α x^2+
        (P.mode g α y-P.mode g α x)^2/(2*κ)))) := by
        refine Scale.pair_mono (fun x => (hh.hw x).le) fun x y => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h1 x y) (hh.nonneg t ht.le x y)
    _ = ∑ α, Scale.pair w (fun x y => space P g t x y*(r α*(κ/2*P.mode g α x^2+
        (P.mode g α y-P.mode g α x)^2/(2*κ)))) := by
        unfold Scale.pair
        simp only [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm,Finset.sum_comm]
    _ ≤ ∑ α, (κ/2*r α+κ*((P.freq g α^2-1)*r α)) := Finset.sum_le_sum fun α _ => h2 α
    _ = κ/2*(∑ α, r α)+κ*∑ α, (P.freq g α^2-1)*r α := by
        rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _ ≤ κ/2*(4*spatialConstant*∑ x, w x)+κ*(4*spatialConstant*∑ x, w x) := by
        gcongr
        · exact hsum r fun α => (hr α).2.1
        · exact hsum _ fun α => (hr α).2.2
    _ ≤ _ := by
        have h5 : 0 ≤ κ*(spatialConstant*∑ x, w x) := mul_nonneg hk.le
          (mul_nonneg spatial_pos.le (Finset.sum_nonneg fun x _ => (hh.hw x).le))
        change _ ≤ 12*spatialConstant*(∑ x, w x)*κ
        linarith

end Long

end Ordered.Profile.Built.SlicesModes
end
