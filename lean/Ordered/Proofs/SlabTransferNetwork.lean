-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTransferMass

/-! Section 24. Assembling the Section 23 inputs over a finite subdivision. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SlabTransfer
open Angular PairEntropy

variable {X Y S T Ω : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure X} {ν : Measure Y} {σ : Measure S} {τ : Measure T}

section OneSite

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A slab after the change of base. In particular both legs use the same
probability. The raw measure σ still contains all internal bridge variables. -/
structure Site (n : ℕ) (σ : Measure S) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] where
  prob : ProbabilityMeasure S
  rot : SlabRotation prob.toMeasure
  left : SlabRotation μ
  right : SlabRotation ν
  enter : Leg prob.toMeasure μ
  leave : Leg prob.toMeasure ν
  eqIn : enter.Equivariant rot left
  eqOut : leave.Equivariant rot right
  change : S → ℝ
  meas : Measurable change
  pos : ∀ s, 0 < change s
  law : prob.toMeasure = density σ change
  cancel : ∀ s, enter.c s * leave.c s * change s = (q n)⁻¹

/-- Use w = B.scaling n for the Neumann solution. Only continuity of
the rotation on the normalized path space is needed in addition to A. -/
def Bridge.site {n : ℕ} {R : SlabRotation μ} {U : SlabRotation ν} {B : Blocks R U}
    (d : Bridge σ B) (w : Scaling B n) (A : Action d)
    (hc : ∀ g : H (base (d.scaled w)).toMeasure, Continuous
      (fun θ => Lp.compMeasurePreserving (A.U θ) (A.preserves_prob w θ) g)) :
    Site n σ μ ν where
  prob := base (d.scaled w)
  rot := A.rotation w hc
  left := R
  right := U
  enter := d.enter w
  leave := d.leave w
  eqIn := A.enter_equiv w hc
  eqOut := A.leave_equiv w hc
  change := d.factor w
  meas := d.factor_meas w
  pos := d.factor_pos w
  law := d.factor_base w
  cancel := d.balance w

/-- A gap on the *slice* spaces. Bounds.ofPaired constructs its bounds. -/
structure Gap (α : ℝ) (R : SlabRotation μ) (U : SlabRotation ν) where
  K : X × Y → ℝ
  G : H ν →L[ℂ] H μ
  rep : Represents K G
  bound : Bounds R U α G

end OneSite

section Network

variable {n : ℕ} {α : ℝ}
  {E F Z : Fin (n+1) → Type}
  [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (F i)] [∀ i, MeasurableSpace (Z i)]
  {initial : ∀ i, Measure (E i)} {terminal : ∀ i, Measure (F i)} {raw : ∀ i, Measure (Z i)}
  [∀ i, IsProbabilityMeasure (initial i)] [∀ i, IsProbabilityMeasure (terminal i)]

/-- The slice spaces and the retained path spaces can all vary along the chain. -/
structure Network (α : ℝ) (initial : ∀ i, Measure (E i)) (terminal : ∀ i, Measure (F i))
    (raw : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (initial i)]
    [∀ i, IsProbabilityMeasure (terminal i)] where
  site : ∀ i, Site n (raw i) (initial i) (terminal i)
  first : H (initial 0)
  last : H (terminal (Fin.last n))
  hfirst : ‖first‖ ≤ 1
  hlast : ‖last‖ ≤ 1
  gap : ∀ i : Fin n, Gap α (site i.castSucc).right (site i.succ).left

namespace Network

variable (N : Network α initial terminal raw)

def baseAt (j) := (N.site j).prob.toMeasure
instance probAt (j) : IsProbabilityMeasure (N.baseAt j) := (N.site j).prob.property

def A := (N.site 0).enter.endpoint N.first
def B := (N.site (Fin.last n)).leave.endpoint N.last
def L (i : Fin n) := kernel (N.site i.castSucc).leave (N.site i.succ).enter (N.gap i).K
def op (i : Fin n) := compress (N.site i.castSucc).leave (N.site i.succ).enter (N.gap i).G

theorem A_bounds : Integrable (fun x => N.A x ^ 2) (N.baseAt 0) ∧
    (∫ x, N.A x ^ 2 ∂N.baseAt 0) ≤ 1 :=
  (N.site 0).enter.endpoint_bounds _ N.hfirst

theorem B_bounds : Integrable (fun x => N.B x ^ 2) (N.baseAt (Fin.last n)) ∧
    (∫ x, N.B x ^ 2 ∂N.baseAt (Fin.last n)) ≤ 1 :=
  (N.site _).leave.endpoint_bounds _ N.hlast

theorem rep (i : Fin n) : Represents (N.L i) (N.op i) :=
  (N.gap i).rep.compress _ _

theorem bounds (i : Fin n) :
    Bounds (N.site i.castSucc).rot (N.site i.succ).rot α (N.op i) :=
  (N.gap i).bound.compress (N.site _).eqOut (N.site _).eqIn

def old (z : ∀ i, Z i) :=
  ‖N.first ((N.site 0).enter.π (z 0))‖ *
    (∏ i : Fin n, (N.gap i).K ((N.site i.castSucc).leave.π (z i.castSucc),
      (N.site i.succ).enter.π (z i.succ))) *
    ‖N.last ((N.site (Fin.last n)).leave.π (z (Fin.last n)))‖

def joint (z : ∀ i, Z i) :=
  N.A (z 0) * (∏ i : Fin n, N.L i (z i.castSucc,z i.succ)) * N.B (z (Fin.last n))

theorem joint_meas : Measurable N.joint := by
  have hf := (N.site 0).enter.endpoint_meas N.first
  have hl := (N.site (Fin.last n)).leave.endpoint_meas N.last
  exact ((hf.comp (measurable_pi_apply 0)).mul (Finset.measurable_prod _ fun i _ =>
    (N.rep i).meas.comp ((measurable_pi_apply i.castSucc).prodMk
      (measurable_pi_apply i.succ)))).mul (hl.comp (measurable_pi_apply _))

theorem joint_nonneg (z) : 0 ≤ N.joint z :=
  mul_nonneg (mul_nonneg ((N.site _).enter.endpoint_nonneg _ _)
    (Finset.prod_nonneg fun i _ => (N.rep i).nonneg _)) ((N.site _).leave.endpoint_nonneg _ _)

theorem cancel_joint (z : ∀ i, Z i) :
    (∏ i, (N.site i).change (z i)) * N.joint z = Real.exp (-1) * N.old z :=
  cancel ‖N.first ((N.site 0).enter.π (z 0))‖
    ‖N.last ((N.site (Fin.last n)).leave.π (z (Fin.last n)))‖
    (fun i => (N.gap i).K ((N.site i.castSucc).leave.π (z i.castSucc),
      (N.site i.succ).enter.π (z i.succ)))
    (fun i => (N.site i).enter.c (z i)) (fun i => (N.site i).leave.c (z i))
    (fun i => (N.site i).change (z i)) (fun i => (N.site i).cancel _)

variable [∀ i, SigmaFinite (raw i)]

theorem laws (m : ℝ) :
    density (Measure.pi N.baseAt) N.joint =
      ENNReal.ofReal (Real.exp (-1)) • density (Measure.pi raw) N.old ∧
    density (Measure.pi N.baseAt) (fun z => N.joint z / (Real.exp (-1) * m)) =
      density (Measure.pi raw) (fun z => N.old z / m) :=
  rescale raw N.baseAt (fun i => (N.site i).change) (fun i => (N.site i).meas)
    (fun i x => ((N.site i).pos x).le) (fun i => (N.site i).law) _ _ N.joint_meas
    N.cancel_joint m

theorem mass {m C : ℝ} (hz : density (Measure.pi raw) N.old univ = ENNReal.ofReal m)
    (hb : m ∈ Icc (Real.exp (-C)) 1) :
    density (Measure.pi N.baseAt) N.joint univ = ENNReal.ofReal (Real.exp (-1) * m) ∧
    0 < Real.exp (-1) * m ∧ Real.exp (-1) * m ∈ Icc (Real.exp (-(C+1))) 1 ∧
    -Real.log (Real.exp (-1) * m) ≤ C + 1 :=
  sewn_mass (N.laws m).1 hz hb

end Network

end Network

end Ordered.SlabTransfer
end
