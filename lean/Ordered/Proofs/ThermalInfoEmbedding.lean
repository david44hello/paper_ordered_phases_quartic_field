-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalInfoPin
public import Ordered.Proofs.ThermalInfoMixed
public import Ordered.Proofs.ThermalInfoStrip

/-! The open strip as a pinned subgraph of the original circle.
This realizes each conditional bridge as an external-field quartic law. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalInfo
open Thermal FiniteParts ThermalTrace

namespace Strip
open Real

variable {I : Type} {N m : ℕ} [NeZero N] (hn : N = (m+2)+(m+2))

abbrev Site (I : Type) (m : ℕ) := Fin (m+1) × I

def embed (I : Type) (hn : N = (m+2)+(m+2)) : Site I m ↪ ZMod N × I where
  toFun p := (order hn (.inr (.inl p.1)),p.2)
  inj' := by
    intro p q h
    exact Prod.ext (Sum.inl.inj (Sum.inr.inj ((order hn).injective (congrArg Prod.fst h))))
      (congrArg (fun p : ZMod N × I => p.2) h)

def unroll (I : Type) (m : ℕ) : Path I m ≃ᵐ Spin (Site I m) :=
  (MeasurableEquiv.curry (Fin (m+1)) I ℝ).symm

def pinned (hn : N = (m+2)+(m+2)) (u : Path I m) :=
  Model.pad (embed I hn) (unroll I m u)

theorem pinned_left (u : Path I m) : inside (m+1) 0 (pinned hn u) = u := by
  funext k i
  have he := Model.pad_at (embed I hn) (unroll I m u) (k,i)
  simpa only [pinned,inside,Nat.zero_add,embed,Function.Embedding.coeFn_mk,
    order, Equiv.ofBijective_apply,index] using! he

theorem pinned_right (u : Path I m) : inside (m+1) (m+2) (pinned hn u) = 0 := by
  funext k i
  change Model.pad (embed I hn) (unroll I m u) (order hn (.inr (.inr k)),i) = 0
  apply Model.pad_off
  rintro ⟨p,h⟩
  have he : Sum.inr (Sum.inl p.1) = (Sum.inr (Sum.inr k) : Labels (m+1)) :=
    (order hn).injective (congrArg Prod.fst h)
  cases he

theorem pinned_boundary (u : Path I m) : endpoints (m+2) (pinned hn u) = (0,0) := by
  have he (a : Fin 2) (i : I) : pinned hn u (order hn (.inl a),i) = 0 := by
    apply Model.pad_off
    rintro ⟨p,h⟩
    have hh : Sum.inr (Sum.inl p.1) = (Sum.inl a : Labels (m+1)) :=
      (order hn).injective (congrArg Prod.fst h)
    cases hh
  apply Prod.ext <;> funext i
  · simpa [endpoints,order,index] using he 0 i
  · simpa [endpoints,order,index,add_assoc] using he 1 i

variable [Fintype I] [DecidableEq I] {ε : ℝ} {w lam : I → ℝ} {L : I → I → ℝ}
    (a : TimeAction N ε w lam L) (d r : I → ℝ) (s : ℝ)

def graph (hn : N = (m+2)+(m+2)) := (Gibbs.model a d r s).restrict (embed I hn)

theorem base_pinned (u : Path I m) :
    (graph a d r s hn).base (unroll I m u) =
      (ofTime a d r s).arc (m+1) 0 0 u *
      (ofTime a d r s).arc (m+1) 0 0 0 := by
  rw [graph,Model.restrict_base,Gibbs.base_eq,factor,arc_split _ hn]
  change (ofTime a d r s).joined (m+1) (split (m+1) (pinned hn u)) = _
  simp only [Action.joined,split,pinned_left,pinned_right,pinned_boundary]

section External
variable (D : Action I)

def external (m : ℕ) (x y : Slice I) (p : Site I m) :=
  (if p.1 = 0 then D.w p.2 / D.ε * x p.2 else 0) +
  (if p.1 = Fin.last m then D.w p.2 / D.ε * y p.2 else 0)

omit [DecidableEq I] in
theorem force (x y : Slice I) (u : Path I m) :
    Model.force (external D m x y) (unroll I m u) = left D x u + right D y u := by
  unfold Model.force
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  unfold left right field
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [external,add_mul,ite_mul,Finset.sum_add_distrib]
  rfl

omit [DecidableEq I] in
theorem external_zero : external D m 0 0 = 0 := by ext; simp [external]

def spins (m : ℕ) (x y : Slice I) : Measure (Spin (Site I m)) :=
  (D.bridge (m+1) (x,y)).map (unroll I m)

instance (x y : Slice I) : IsProbabilityMeasure (spins D m x y) :=
  (Measure.isProbabilityMeasure_map_iff (unroll I m).measurable.aemeasurable).mpr inferInstance

end External

theorem bridge_model (x y : Slice I) :
    (graph a d r s hn).law (external (ofTime a d r s) m x y)
      (spins (ofTime a d r s) m x y) := by
  let D := ofTime a d r s
  let c := D.arc (m+1) 0 0 0
  have hc : 0 < c := D.arc_pos _ _ _ _
  have hz := mass_pos D m x y
  refine ⟨inferInstance,(mass D m x y * c)⁻¹,by positivity,?_⟩
  let f := fun v => ENNReal.ofReal ((mass D m x y * c)⁻¹ *
    (exp (Model.force (external D m x y) v) * (graph a d r s hn).base v))
  have hf : Measurable f := by unfold f Model.force Model.base; fun_prop
  have hvol : MeasurePreserving (unroll I m) volume volume :=
    (slices_volume (Fin (m+1)) I).symm
  apply Measure.ext
  intro E hE
  change (D.bridge (m+1) (x,y)).map (unroll I m) E = volume.withDensity f E
  rw [Measure.map_apply (unroll I m).measurable hE,D.bridge_apply,
    withDensity_apply _ ((unroll I m).measurable hE),withDensity_apply _ hE]
  have he := setLIntegral_map (μ := volume) hE hf (unroll I m).measurable
  rw [hvol.map_eq] at he
  refine Eq.trans ?_ he.symm
  apply lintegral_congr
  intro u
  rw [conditional]
  unfold f
  rw [force,base_pinned]
  change ENNReal.ofReal (tilt D x y u / mass D m x y) = ENNReal.ofReal
    ((mass D m x y * c)⁻¹ * (exp (left D x u + right D y u) * (D.arc (m+1) 0 0 u * c)))
  congr 1
  unfold tilt
  field_simp

end Strip
end Ordered.ThermalInfo
end
