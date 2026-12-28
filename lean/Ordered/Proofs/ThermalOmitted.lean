-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalTorus

/-! Section 21. On each axis bound the sum outside the central cell.
Multiplying by both other circular densities keeps the estimate
integrable in heat time uniformly over the lattice spacing. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace Ordered.Thermal.Rectangular
open Varying Ordered.LineWalk Ordered.FiniteParts

variable {N M L : ℕ} [NeZero N] [NeZero M] [NeZero L] {ε u : ℝ}

def rem (ε u : ℝ) (x : ZMod N) :=
  TimeWalk.heat ε u 0 x - LineWalk.heat ε u x.valMinAbs

theorem folded (he : 0 < ε) (hu : 0 < u) (x : ZMod N) :
    HasSum (fun j : ℤ => LineWalk.heat ε u (x.valMinAbs + j*N))
      (TimeWalk.heat ε u 0 x) := by
  simpa only [ZMod.coe_valMinAbs] using periodization N he hu.le x.valMinAbs

theorem rem_bound (hn : 2 ≤ N) (he : 0 < ε) (hp : 1 ≤ (N:ℝ)*ε)
    (hu : 0 < u) (x : ZMod N) :
    rem ε u x ∈ Icc 0 (16*u*(6*(1+(√u)⁻¹))) := by
  let a (i : ℤ) := LineWalk.heat ε u (x.valMinAbs + i*N)
  let f (i : ℤ) := if i = 0 then 0 else a i
  have hs : HasSum f (rem ε u x) := by
    apply ((folded he hu x).sub (hasSum_ite_eq (0:ℤ)
      (LineWalk.heat ε u x.valMinAbs))).congr_fun
    intro j
    by_cases hj : j = 0 <;> simp [f,a,hj]
  have hf (i : ℤ) : 0 ≤ f i := by
    unfold f; split
    · exact le_rfl
    exact LineWalk.nonneg he hu.le _
  have H := Spatial.circle hn he hp
  have W := LineWalk.fold he H hp
  have hm : 2*|x.valMinAbs| ≤ (N:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show 2*x.valMinAbs.natAbs ≤ N by
      have := x.natAbs_valMinAbs_le
      omega)
  rw [← hs.tsum_eq]
  refine ⟨tsum_nonneg hf,Real.tsum_le_of_sum_le hf ?_⟩
  intro F
  have hF : F.erase 0 = F.filter (fun i => i ≠ 0) := by ext i; simp [and_comm]
  have hv : ∑ i ∈ F, f i = ∑ i ∈ F.erase 0, a i := by
    rw [hF,Finset.sum_filter]
    simp only [f,ne_eq,ite_not]
  rw [hv]
  exact W.far_sum hu _ _ (fun _ hi => Fold.away (H := productHeatData he H)
    hp hm (Finset.mem_erase.mp hi).1)

theorem two_axes (hm : 2 ≤ M) (hl : 2 ≤ L) (he : 0 < ε)
    (hq : 1 ≤ (M:ℝ)*ε) (hr : 1 ≤ (L:ℝ)*ε)
    (hu : 0 < u) (y : ZMod M) (z : ZMod L) :
    TimeWalk.heat ε u 0 y * TimeWalk.heat ε u 0 z ≤ 512 * (1+u⁻¹) :=
  (Spatial.rectangle hm hl he hq hr).heat.heat_bound u hu (0,0) (y,z)

def big (ε u : ℝ) (x : ZMod N) (y : ZMod M) (z : ZMod L) :=
  TimeWalk.heat ε u 0 x * (TimeWalk.heat ε u 0 y * TimeWalk.heat ε u 0 z)

def small (ε u : ℝ) (x y z : ℤ) :=
  LineWalk.heat ε u x * (LineWalk.heat ε u y * LineWalk.heat ε u z)

theorem algebra {a b c A B C D E : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : A-a ∈ Icc 0 D) (hB : B-b ∈ Icc 0 D) (hC : C-c ∈ Icc 0 D)
    (h1 : B*C ≤ E) (h2 : A*C ≤ E) (h3 : A*B ≤ E) :
    A*(B*C) - a*(b*c) ∈ Icc 0 (3*(D*E)) := by
  have ua := sub_nonneg.mp hA.1
  have ub := sub_nonneg.mp hB.1
  have uc := sub_nonneg.mp hC.1
  have nc := hc.trans uc
  have hD := hA.1.trans hA.2
  refine ⟨sub_nonneg.mpr (mul_le_mul ua (mul_le_mul ub uc hc (hb.trans ub))
    (mul_nonneg hb hc) (ha.trans ua)),?_⟩
  have u1 := mul_le_mul hA.2 h1 (mul_nonneg (hb.trans ub) nc) hD
  have u2 := mul_le_mul hB.2 ((mul_le_mul_of_nonneg_right ua nc).trans h2)
    (mul_nonneg ha nc) hD
  have u3 := mul_le_mul hC.2 ((mul_le_mul ua ub hb (ha.trans ua)).trans h3)
    (mul_nonneg ha hb) hD
  linarith only [u1,u2,u3]

end Ordered.Thermal.Rectangular
end
