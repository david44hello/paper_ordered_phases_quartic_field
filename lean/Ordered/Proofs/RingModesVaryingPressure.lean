-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesVaryingGas

/-! The two line prescriptions differ by precisely the centered
quadratic tilt. The Gaussian partition and the constant part of
the on-site Wick quartic cancel on subtraction. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set Finset
open scoped Topology
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal)
    {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N)

theorem partition_match (w : Bool) (hb : 1 ≤ b) (i : ℕ) :
    let g := u i
    let _ : NeZero g.N := ⟨g.hN.ne'⟩
    P.freeZ g * ((P.changing V w hu hn).gridLaw i).weight =
      exp (-P.shift g V w) * (P.gas g V (hn i) hb).partitionZ (P.fixedMass V w g) := by
  intro g inst
  let T := samples n g
  let M := P.gas g V (hn i) hb
  let r := P.fixedMass V w g
  have hT : MeasurePreserving T volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) (reindex n g).symm
  have he : ((P.changing V w hu hn).gridLaw i).weight =
      ∫ X, exp (-P.wickSum V w g X) ∂P.law g g.N :=
    integral_congr_ae (ae_of_all _ fun X =>
      congrArg (fun v => exp (-v)) (P.grid_value V w hu hn i X))
  rw [he,freeZ,law,spatialLap,normalized_integral (P.normalizer_pos g (le_refl spatialConstant) g.N),
    QuarticGibbsModel.partitionZ,← hT.integral_comp' (M.weight r),← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (P.pointwise g V w (hn i) hb))

theorem log_match (w : Bool) (hb : 1 ≤ b) (i : ℕ) :
    let g := u i
    let _ : NeZero g.N := ⟨g.hN.ne'⟩
    log ((P.changing V w hu hn).gridLaw i).weight =
      log ((P.gas g V (hn i) hb).partitionZ (P.fixedMass V w g)) -
        P.shift g V w - log (P.freeZ g) := by
  intro g inst
  have he := P.partition_match V hu hn w hb i
  have hz : 0 < P.freeZ g := P.normalizer_pos g (le_refl spatialConstant) _
  have hv := (P.gas g V (hn i) hb).partitionZ_pos (P.fixedMass V w g)
  have he' := congrArg log he
  have hp : 0 < ((P.changing V w hu hn).gridLaw i).weight :=
    pos_of_mul_pos_right (he.symm ▸ mul_pos (exp_pos _) hv) hz.le
  rw [log_mul hz.ne' hp.ne',log_mul (exp_pos _).ne' hv.ne',log_exp] at he'
  linarith

variable (g : Grid b R) [NeZero g.N]

theorem shift_balance (hl : 2 ≤ g.N) (hb : 1 ≤ b) :
    let M := P.gas g V hl hb
    let r := P.fixedMass V true g
    let s := P.fixedMass V false g
    P.shift g V false - P.shift g V true =
      1/2 * (∑ i, M.ω i * r i * M.γ i) - 1/2 * (∑ i, M.ω i * s i * M.γ i) := by
  intro M r s
  rw [shift,shift,← sum_sub_distrib,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  change _ = 1/2 * (P.volumeCell g i * r i * (P.S g).v i.2) -
    1/2 * (P.volumeCell g i * s i * (P.S g).v i.2)
  unfold r s fixedMass site quadratic wick₄ wick₂ Longitude.mass
  ring

theorem contrast (hb : 1 ≤ b) (i : ℕ) :
    let g := u i
    let _ : NeZero g.N := ⟨g.hN.ne'⟩
    let M := P.gas g V (hn i) hb
    log ((P.changing V true hu hn).gridLaw i).weight -
      log ((P.changing V false hu hn).gridLaw i).weight =
      M.centeredPressure (weightedMass (P.H g) V.a.k (residual V g)) -
      M.centeredPressure (localMass (P.H g) V.a.k (residual V g)) := by
  intro g inst M
  have he := funext (P.line_mass V g)
  have he' := funext (P.frozen_mass V g)
  rw [← he,← he',QuarticGibbsModel.centeredPressure,QuarticGibbsModel.centeredPressure]
  have h1 := P.log_match V hu hn true hb i
  have h2 := P.log_match V hu hn false hb i
  have hs := P.shift_balance V g (hn i) hb
  dsimp only at h1 h2 hs
  unfold M g
  linarith only [h1,h2,hs]

def pressureDiff (g : Grid b R) (h : 2 ≤ g.N) (hb : 1 ≤ b) :=
  let _ : NeZero g.N := ⟨g.hN.ne'⟩
  let M := P.gas g V h hb
  M.centeredPressure (weightedMass (P.H g) V.a.k (residual V g)) -
    M.centeredPressure (localMass (P.H g) V.a.k (residual V g))

theorem pressure_limit (hb : 1 ≤ b) (d : GaussianSites.DegreeFour) :
    Tendsto (fun i => P.pressureDiff V (u i) (hn i) hb) atTop
      (𝓝 (log (P.changing V true hu hn).law.weight - log (P.changing V false hu hn).law.weight)) :=
  ((P.varying_log V true hu hn d).sub (P.varying_log V false hu hn d)).congr'
    (Eventually.of_forall (P.contrast V hu hn hb))

end Ordered.RingModes.Model
end
