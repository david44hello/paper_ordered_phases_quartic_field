-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalField
public import Ordered.Proofs.ThermalAction
public import Ordered.Proofs.Thermal.MassInterpolation

/-! The interacting diagonal for varying site quartics. Changing the
mass does not require time stationarity. The comparison uses a single
high reference and a uniform positive-field interval on the full graph. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.Thermal
namespace Varying

variable {I : Type} [Fintype I] {w k : I → ℝ} {A K δ : ℝ}

/-- Row comparison for two cubic diagrams. The larger row controls
the discrepancy when changing the mass or omitting periodic images. -/
theorem weighted_difference (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, 0 ≤ k i)
    (hK : ∀ i, k i ≤ K) (hK' : 0 ≤ K) (hδ : 0 ≤ δ) (C U V : I → ℝ)
    (h : ∀ i, |U i - V i| ≤ 3 * δ * (C i)^2)
    (hrow : wL2Sq w C ≤ A) :
    |(∑ i, w i * k i * U i) - ∑ i, w i * k i * V i| ≤ K * (3*δ) * A := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hrow
    (show 0 ≤ K * (3*δ) from by positivity))
  unfold wL2Sq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg (hw i) (hk i))]
  calc
    _ ≤ w i * K * (3*δ*C i ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hK i) (hw i)) (h i)
        (abs_nonneg _) (mul_nonneg (hw i) hK')
    _ = _ := by ring

def coefficient (K A : ℝ) := 12*K + 96*K * (K*3*A)

def correction (k : I → ℝ) (x : I) (z u : ℝ) := -(12*k x)*z + 96*k x*u

omit [Fintype I] in
theorem correction_le {x : I} {z z' u u' : ℝ} (hk : 0 ≤ k x)
    (hK : k x ≤ K) (hz : |z-z'| ≤ δ) (hu : |u-u'| ≤ K * (3*δ) * A) :
    |correction k x z u - correction k x z' u'| ≤ coefficient K A * δ := by
  rw [show correction k x z u - correction k x z' u' =
    96 * k x * (u-u') - 12 * k x * (z-z') by unfold correction; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 96*k x by positivity),abs_mul,
    abs_of_nonneg (show 0 ≤ 12*k x by positivity)]
  have hK' := hk.trans hK
  calc
    _ ≤ 96*K*(K*(3*δ)*A) + 12*K*δ :=
      add_le_add (mul_le_mul (by gcongr) hu (abs_nonneg _) (by positivity))
        (mul_le_mul (by gcongr) hz (abs_nonneg _) (by positivity))
    _ = _ := by unfold coefficient; ring

variable [DecidableEq I] {p : ℝ → I → I → ℝ} {L : I → I → ℝ} {v : ℝ}

def bare (w k : I → ℝ) (p : ℝ → I → I → ℝ) (v : ℝ) :=
  refBareMass w (freeResolvent p v) v k (fun _ => 0)

theorem row_bound (hp : MarkovHeatSemigroup w L p A) (i : I) :
    wL2Sq w (freeResolvent p 1 i) ≤ 7*A := by
  simpa using freeResolvent_row_L2 hp le_rfl i

theorem shift (hp : MarkovHeatSemigroup w L p A) (hk : ∀ i, 0 ≤ k i)
    (hK : ∀ i, k i ≤ K) (hv : 1 ≤ v) (x : I) :
    |(bare w k p v x - bare w k p 1 x) - (v - 1)| ≤
      coefficient K (7*A) * (A*(1 + 4 * Real.sqrt v)) := by
  let r := freeResolvent p 1 x
  let t := freeResolvent p v x
  let e := A*(1 + 4 * Real.sqrt v)
  have he (i : I) : 0 ≤ r i - t i ∧ r i - t i ≤ e :=
    freeResolvent_mass_diff hp le_rfl hv x i
  have he' := (he x).1.trans (he x).2
  have h (i : I) : |t i ^ 3 - r i ^ 3| ≤ 3*e*r i ^ 2 := by
    have ht : 0 ≤ t i := freeResolvent_nonneg hp _ _
    have hr : t i ≤ r i := sub_nonneg.mp (he i).1
    have h₁ := ht.trans hr
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht hr 3))]
    calc
      _ = (r i - t i) * (r i ^ 2 + r i*t i + t i ^ 2) := by ring
      _ ≤ e * (r i ^ 2 + r i*r i + r i ^ 2) :=
        mul_le_mul (he i).2 (by gcongr) (by positivity) he'
      _ = _ := by ring
  have hc := weighted_difference (fun i => (hp.hω i).le) hk hK ((hk x).trans (hK x))
    he' r (fun i => t i ^ 3) (fun i => r i ^ 3) h (row_bound hp x)
  have hz : |t x - r x| ≤ e := by
    rw [abs_sub_comm,abs_of_nonneg (he x).1]
    exact (he x).2
  exact le_trans (le_of_eq (congrArg abs (show
    (bare w k p v x - bare w k p 1 x) - (v - 1) =
      correction k x (t x) (∑ i, w i * k i * t i ^ 3) -
      correction k x (r x) (∑ i, w i * k i * r i ^ 3) by
        unfold bare refBareMass correction t r; ring)))
    (correction_le (hk x) (hK x) hz hc)

def threshold (A K c : ℝ) := max (hmThreshold A K 0 c) (lowMassRefThreshold A K)
def mass (A K c D : ℝ) := (2 + |threshold A K c| + 5 * coefficient K (7*A) * A + D)^2
def span (A K c D : ℝ) := 2 * (mass A K c D - 1)

theorem choose {c D : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    let m := mass A K c D
    1 ≤ m ∧ threshold A K c ≤ m ∧
    coefficient K (7*A) * (A*(1+4*Real.sqrt m)) + D ≤ m - 1 := by
  let T := threshold A K c
  let U := coefficient K (7*A)
  let W := 2 + |T| + 5 * U * A + D
  have hu : 0 ≤ U := by unfold U coefficient; positivity
  have hw : 1 ≤ W := by unfold W; linarith [abs_nonneg T, mul_nonneg hu hA]
  have hw' : W ≤ W^2 := by nlinarith
  have ht : T ≤ W := by unfold W; linarith [le_abs_self T,mul_nonneg hu hA]
  change 1 ≤ W^2 ∧ T ≤ W^2 ∧ U * (A*(1+4*Real.sqrt (W^2))) + D ≤ W^2 - 1
  refine ⟨hw.trans hw',ht.trans hw',?_⟩
  rw [Real.sqrt_sq (zero_le_one.trans hw)]
  have hl : 2 + 5*U*A + D ≤ W := by unfold W; linarith [abs_nonneg T]
  have h₁ := mul_le_mul_of_nonneg_right hl (zero_le_one.trans hw)
  have h₂ := mul_le_mul_of_nonneg_left hw (mul_nonneg hu hA)
  have h₃ := mul_le_mul_of_nonneg_left hw hD
  linarith

theorem location {c D : ℝ} {r : I → ℝ} (hp : MarkovHeatSemigroup w L p A)
    (hk : ∀ i, 0 ≤ k i) (hK : ∀ i, k i ≤ K)
    (hd : ∀ i, |r i - bare w k p 1 i| ≤ D) (x : I) :
    bare w k p (mass A K c D) x - r x ∈ Icc 0 (span A K c D) := by
  have h := choose (c := c) hp.hA₀.le ((hk x).trans (hK x)) ((abs_nonneg _).trans (hd x))
  have hs := abs_le.mp (shift hp hk hK h.1 x)
  have hr := abs_le.mp (hd x)
  unfold span
  constructor <;> linarith [h.2.2]

end Varying
end Ordered.Thermal
end
