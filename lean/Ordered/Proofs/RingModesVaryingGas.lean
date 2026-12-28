-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesVaryingAction
public import Ordered.Proofs.ThermalWindow

/-! Section 11. In physical volume coordinates the two varying
potentials have the same kinetic term and linear pressure correction
apart from the displayed change of quadratic coefficient. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set Finset
open scoped Topology
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (g : Grid b R) [NeZero g.N]
    (V : Temporal) (w : Bool)

def reindex (n : ℕ) (g : Grid b R) [NeZero g.N] : IndexAt n g ≃ Point g n g.N :=
  Equiv.prodCongr (cyclicIndex g.N) (Equiv.refl _)

def samples (n : ℕ) (g : Grid b R) [NeZero g.N] :
    Field g n g.N ≃ᵐ (IndexAt n g → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (reindex n g).symm

theorem samples_apply (X : Field g n g.N) (i : IndexAt n g) :
    samples n g X i = X (location g g.N i) := by
  have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ)
    (reindex n g).symm X (reindex n g i)
  rw [Equiv.symm_apply_apply] at he
  refine he.trans (congrArg X (Prod.ext ?_ rfl))
  change (i.1.val : ZMod g.N) = ZMod.finEquiv g.N i.1
  rw [← fin_val i.1,ZMod.natCast_zmod_val]

def spatialLap := (P.space g (le_refl spatialConstant)).lap

def volumeCell (i : IndexAt n g) := g.e * (P.S g).weight i.2

def variableLap := Varying.lattice g.N g.e (P.spatialLap g)

theorem volume_positive (i : IndexAt n g) : 0 < P.volumeCell g i :=
  mul_pos g.he ((P.space g (le_refl spatialConstant)).heat.hw i.2)

theorem coefficient_pos (i : IndexAt n g) : 0 < coefficient V g i :=
  V.positive.trans_le (V.lower _)

theorem heat (hn : 2 ≤ g.N) (hb : 1 ≤ b) :
    MarkovHeatSemigroup (P.volumeCell g) (P.variableLap g) (P.time g)
      (4*16*spatialConstant) :=
  long_product hn g.he (hb.trans_eq g.period.symm) (P.space g (le_refl spatialConstant)).heat

def gas (hn : 2 ≤ g.N) (hb : 1 ≤ b) : QuarticGibbsModel (IndexAt n g) :=
  { Kinetic.gas (P.volume_positive g) (P.heat g hn hb).hL (coefficient_pos g V) with
    γ := fun i => (P.S g).v i.2 }

theorem kinetic_eq (X : Field g n g.N) :
    Kinetic.energy (P.volumeCell g) (P.variableLap g) (samples n g X) =
    Kinetic.energy (prodWeight g.N g.e (P.S g).weight)
      (prodLapMat g.N g.e (P.spatialLap g)) X := by
  let e := reindex n g
  unfold Kinetic.energy
  conv_rhs => rw [← e.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← e.sum_comp]
  have hx (i) : samples n g X i = X (e i) := by
    have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e.symm X (e i)
    rw [Equiv.symm_apply_apply] at he
    exact he
  exact sum_congr rfl fun j _ => by rw [hx,hx]; rfl

def shift (V : Temporal) (w : Bool) :=
  ∑ i : IndexAt n g, P.volumeCell g i *
    site (V.a.k (timeAt g i)) ((P.S g).v i.2)
      (P.profileGrid g V w i.2.1 (timeAt g i)) (V.d (timeAt g i)) 0

def freeZ := normalizer (prodWeight g.N g.e (P.S g).weight)
  (prodLapMat g.N g.e (P.spatialLap g))

theorem pointwise (hn : 2 ≤ g.N) (hb : 1 ≤ b) (X : Field g n g.N) :
    freeDensity (prodWeight g.N g.e (P.S g).weight)
      (prodLapMat g.N g.e (P.spatialLap g)) X * exp (-P.wickSum V w g X) =
    exp (-P.shift g V w) * (P.gas g V hn hb).weight (P.fixedMass V w g) (samples n g X) := by
  let ω := prodWeight g.N g.e (P.S g).weight
  let L := prodLapMat g.N g.e (P.spatialLap g)
  have hl : GraphLaplacian ω L := prodLapMat_is_GraphLaplacian (ε := g.e) hn
    (P.space g (le_refl spatialConstant)).heat.hLx
  change exp (-freeEnergy ω L X) * _ = _ *
    exp (-Kinetic.energy (P.volumeCell g) (P.variableLap g) (samples n g X) -
      ∑ i, P.volumeCell g i * (coefficient V g i * (samples n g X i)^4 +
        P.fixedMass V w g i * (samples n g X i)^2 / 2))
  rw [P.kinetic_eq,← exp_add,← exp_add,freeEnergy]
  change _ = exp (-P.shift g V w + (-Kinetic.energy ω L X - _))
  rw [Kinetic.quadratic hl]
  have hh : (∑ i, ω i * X i * (X i + matAct L X i)) =
      (∑ i, ω i * X i * matAct L X i) +
      ∑ i : IndexAt n g, P.volumeCell g i * (X (location g g.N i))^2 := by
    rw [← (reindex n g).sum_comp (fun i => ω i * X i * (X i + matAct L X i)),
      ← (reindex n g).sum_comp (fun i => ω i * X i * matAct L X i),
      ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have he : location g g.N i = reindex n g i := by
      refine Prod.ext ?_ rfl
      change ZMod.finEquiv g.N i.1 = (i.1.val : ZMod g.N)
      rw [← fin_val i.1,ZMod.natCast_zmod_val]
    rw [he,mul_add,mul_assoc _ (X _),sq,add_comm]
    rfl
  rw [hh]
  have hx : P.wickSum V w g X =
      P.shift g V w +
      (∑ i, P.volumeCell g i * (coefficient V g i * (samples n g X i)^4 +
        P.fixedMass V w g i * (samples n g X i)^2/2)) -
      (∑ i : IndexAt n g, P.volumeCell g i * (X (location g g.N i))^2)/2 := by
    rw [wickSum,shift,← sum_add_distrib,sum_div,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [samples_apply,Longitude.mass_match]
    unfold coefficient fixedMass Longitude.bare volumeCell
    ring
  rw [hx]
  unfold ω L spatialLap
  ring

end Ordered.RingModes.Model
end
