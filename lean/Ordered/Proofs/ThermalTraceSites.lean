-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop

/-! The site permutation puts the antipodes first and follows them
by the two independent lists of interior vertices. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalTrace


variable {I : Type} [Fintype I] {N m : ℕ} [NeZero N]

/-- Group the independent Lebesgue variables by their time label. -/
theorem slices_volume (T I : Type) [Fintype T] [Fintype I] :
    MeasurePreserving (MeasurableEquiv.curry T I ℝ) volume volume := by
  apply MeasurePreserving.symm (MeasurableEquiv.curry T I ℝ).symm
  refine ⟨(MeasurableEquiv.curry T I ℝ).symm.measurable, ?_⟩
  rw [volume_pi]
  refine (Measure.pi_eq ?_).symm
  intro s hs
  rw [Measure.map_apply (MeasurableEquiv.curry T I ℝ).symm.measurable
    (MeasurableSet.univ_pi hs)]
  have he : (MeasurableEquiv.curry T I ℝ).symm ⁻¹' univ.pi s =
      univ.pi (fun t => univ.pi (fun i => s (t,i))) := by
    ext x
    simp only [mem_preimage,mem_univ_pi]
    exact ⟨fun h t i => h (t,i),fun h p => h p.1 p.2⟩
  rw [he,Measure.pi_pi,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun t _ => volume_pi_pi _

abbrev Labels (m : ℕ) := Fin 2 ⊕ (Fin m ⊕ Fin m)

def index (m : ℕ) : Labels m → ℕ
  | .inl b => if b = 0 then 0 else m+1
  | .inr (.inl j) => j.val+1
  | .inr (.inr j) => (m+1)+(j.val+1)

theorem index_lt (p : Labels m) : index m p < m+1 + (m+1) := by
  rcases p with i | (i | i) <;> simp only [index] <;> first | omega | split <;> omega

theorem index_inj (m : ℕ) : Function.Injective (index m) := by
  rintro (i | (i | i)) (j | (j | j)) h <;> simp only [index] at h <;>
    (try split_ifs at h) <;> first | omega | (congr 2; omega)

def order (hN : N = (m+1)+(m+1)) : Labels m ≃ ZMod N :=
  Equiv.ofBijective (fun p => (index m p : ZMod N)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p q hp => index_inj m ?_,by simp [Labels,ZMod.card]; omega⟩
    exact (Nat.mod_eq_of_lt (show index m p < N from hN.symm ▸ index_lt p)).symm.trans
      (((ZMod.natCast_eq_natCast_iff' _ _ _).mp hp).trans
        (Nat.mod_eq_of_lt (show index m q < N from hN.symm ▸ index_lt q))))

def endpoints (k : ℕ) (X : ZMod N × I → ℝ) : (I → ℝ) × (I → ℝ) :=
  (fun i => X (0,i),fun i => X ((k:ZMod N),i))

def inside (m a : ℕ) (X : ZMod N × I → ℝ) (j : Fin m) (i : I) :=
  X (((a+(j.val+1):ℕ):ZMod N),i)

def split (m : ℕ) (X : ZMod N × I → ℝ) :=
  (endpoints (m+1) X, inside m 0 X, inside m (m+1) X)

/-- Exact site relabeling for the two arcs. -/
theorem split_volume (hN : N = (m+1)+(m+1)) :
    MeasurePreserving (split (I := I) (N := N) m) volume volume := by
  have hrel : MeasurePreserving (fun x : ZMod N → I → ℝ => fun p => x (order hN p))
      volume volume := by
    let e := MeasurableEquiv.piCongrLeft (fun _ => I → ℝ) (order hN)
    have he := (volume_measurePreserving_piCongrLeft (fun _ => I → ℝ) (order hN)).symm
    have hid : (fun x : ZMod N → I → ℝ => fun p => x (order hN p)) = ⇑e.symm := by
      funext x p
      simpa [e] using (MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ => I → ℝ) (order hN) (e.symm x) p)
    rw [hid]
    exact he
  have hsum := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin 2 ⊕ (Fin m ⊕ Fin m) => I → ℝ)
  have hhead := volume_preserving_piFinTwo (fun _ => I → ℝ)
  have htail := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin m ⊕ Fin m => I → ℝ)
  have h := (hhead.prod htail).comp (hsum.comp (hrel.comp (slices_volume (ZMod N) I)))
  have he : split (I := I) (N := N) m = (fun X =>
      ((fun i => X (order hN (.inl 0),i),fun i => X (order hN (.inl 1),i)),
        (fun j i => X (order hN (.inr (.inl j)),i)),
        (fun j i => X (order hN (.inr (.inr j)),i)))) := by
    funext X
    simp [split,endpoints,order,index]
    constructor <;> funext j i <;> simp [inside]
  rw [he]
  exact h

end Ordered.ThermalTrace
end
