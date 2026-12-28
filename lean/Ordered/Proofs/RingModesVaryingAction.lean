-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesChanging

/-! Exact identification of the finite interactions. The cutoff
integrals stabilize at the untruncated Wick polynomial, on every
sample, when all basic longitude indices have been retained. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set Finset
open scoped Topology
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal) (w : Bool)
    (g : Grid b R)

abbrev IndexAt (n : ℕ) (g : Grid b R) := Cell n g.m g.N

def timeAt (g : Grid b R) (i : IndexAt n g) := (i.1.val:ℝ)*g.e

def coefficient (i : IndexAt n g) := V.a.k (timeAt g i)

def residual (j : ℤ) (_ : Site n g.m) := V.d (j*g.e)

def fixedMass (i : IndexAt n g) :=
  Longitude.mass (V.a.k (timeAt g i)) ((P.S g).v i.2)
    (P.profileGrid g V w i.2.1 (timeAt g i)) (V.d (timeAt g i))

theorem line_mass (i : IndexAt n g) :
    P.fixedMass V true g i = weightedMass (P.H g) V.a.k (residual V g) i := by
  rw [P.weighted_match]
  simp [fixedMass,profileGrid,timeAt,residual]

theorem frozen_mass (i : IndexAt n g) :
    P.fixedMass V false g i = localMass (P.H g) V.a.k (residual V g) i := by
  simp only [fixedMass,profileGrid,Bool.false_eq_true,ite_false,timeAt]
  rw [P.Jg_line,P.variance,← P.line_eq]
  unfold localMass massR0 cubicRowSum varianceLine Longitude.mass
  have he : (P.H g).ε = g.e := rfl
  simp only [he,residual,Int.cast_natCast,unitWeight,mul_one]
  ring

variable [NeZero g.N]

def wickSum (X : Field g n g.N) :=
  ∑ i : IndexAt n g, (g.e*(P.S g).weight i.2) *
    site (V.a.k (timeAt g i)) ((P.S g).v i.2)
      (P.profileGrid g V w i.2.1 (timeAt g i)) (V.d (timeAt g i)) (X (location g g.N i))

theorem stable (X : Field g n g.N) {l : ℕ} (hl : basic g.m ⊆ low l) :
    (P.varying V w g).integral P.labels (P.sites g g.N 1) l X = P.wickSum V w g X := by
  let f (i : IndexAt n g) := site (V.a.k (timeAt g i)) ((P.S g).v i.2)
    (P.profileGrid g V w i.2.1 (timeAt g i)) (V.d (timeAt g i)) (X (location g g.N i))
  have hv (i : Site n g.m) : P.M.gridVariance g l (probe R i.1) = (P.S g).v i := by
    change (P.cutSlice g l).v i = _
    rw [P.cutSlice_full g hl]
  have hx (i : IndexAt n g) :
      P.truncated g l (location g g.N i) X = X (location g g.N i) :=
    congrFun (congrFun (P.cut_full g hl X) i.1) i.2
  have he (t : Labels n b) :
      (P.varying V w g).point (P.sites g g.N 1) l X t = P.data.vol * f (label g g.N t) := by
    let i := label g g.N t
    change site (P.data.vol * V.a.k (timeAt g i)) (P.M.gridVariance g l (probe R i.2.1))
      (P.profileGrid g V w i.2.1 (timeAt g i)) (P.data.vol * V.d (timeAt g i))
      (P.truncated g l (location g g.N i) X) = _
    rw [hv i.2,hx i,scale_site]
  unfold Coefficients.integral
  simp_rw [he]
  rw [P.quadrature g (fun i => P.data.vol * f i)]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  have hh := P.scaled_mass g one_pos (g.period.trans (one_mul b).symm) i
  rw [P.scaled_one] at hh
  exact congrArg (· * f i) hh

variable {u : ℕ → Grid b R}
theorem grid_value (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N) (i : ℕ) (X : Field (u i) n (u i).N) :
    letI : NeZero (u i).N := ⟨(u i).hN.ne'⟩
    ((P.changing V w hu hn).gridLaw i).V X = P.wickSum V w (u i) X := by
  let _ : NeZero (u i).N := ⟨(u i).hN.ne'⟩
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (u i).m] with l hl
  have hs : basic (u i).m ⊆ low l := by
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_basic.mp hk
    have hh : l < 16^l := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by norm_num : 2 ≤ 16) l)
    rw [mem_low, abs_le]
    omega
  exact (P.stable V w (u i) X hs).symm

end Ordered.RingModes.Model
end
