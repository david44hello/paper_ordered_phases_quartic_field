-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesPressureBound

/-! Section 11. Changing only the mass residual changes the physical
pressure by the centered mass integral. The identity holds separately
for both choices of the line cubic. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology
namespace Ordered.RingModes
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

structure Residual (V : Temporal) (R : ℝ) where
  d : ℝ → ℝ
  cont : Continuous d
  D : ℝ
  C : ℝ
  pos : 0 ≤ C
  limit : ∀ t, |d t| ≤ D
  change : ∀ t, |d t - V.d t| ≤ C/R^2

variable {V : Temporal} {n : ℕ} {b R : ℝ} (r : Residual V R)
def Residual.temporal : Temporal := { V with d := r.d, cont := r.cont, D := r.D, residual := r.limit }

namespace Model
variable (P : Model n R b) (g : Grid b R) [NeZero g.N] (w : Bool)

omit [NeZero g.N] in
theorem residual_change (r : Residual V R) (i : IndexAt n g) :
    |P.fixedMass r.temporal w g i - P.fixedMass V w g i| ≤ r.C/R^2 := by
  change |(_ + r.d (timeAt g i)) - (_ + V.d (timeAt g i))| ≤ _
  erw [add_sub_add_left_eq_sub]
  exact r.change _

theorem shift_residual (r : Residual V R) (h : 2 ≤ g.N) (hb : 1 ≤ b) :
    let M := P.gas g V h hb
    let x := P.fixedMass r.temporal w g
    let y := P.fixedMass V w g
    P.shift g V w - P.shift g r.temporal w =
      1/2 * (∑ i, M.ω i * x i * M.γ i) - 1/2 * (∑ i, M.ω i * y i * M.γ i) := by
  intro M x y
  rw [shift,shift,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = 1/2 * (P.volumeCell g i * x i * (P.S g).v i.2) -
    1/2 * (P.volumeCell g i * y i * (P.S g).v i.2)
  have he : P.profileGrid g r.temporal w i.2.1 (timeAt g i) =
      P.profileGrid g V w i.2.1 (timeAt g i) := rfl
  unfold x y fixedMass site quadratic wick₄ wick₂ Longitude.mass
  rw [he]
  simp only [Residual.temporal]
  ring

variable {g} {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N)

theorem contrast_residual (r : Residual V R) (hb : 1 ≤ b) (i : ℕ) :
    let g := u i
    let _ : NeZero g.N := ⟨g.hN.ne'⟩
    let M := P.gas g V (hn i) hb
    log ((P.changing r.temporal w hu hn).gridLaw i).weight -
      log ((P.changing V w hu hn).gridLaw i).weight =
      M.centeredPressure (P.fixedMass r.temporal w g) -
      M.centeredPressure (P.fixedMass V w g) := by
  intro g inst M
  have he := P.log_match r.temporal hu hn w hb i
  have hf := P.log_match V hu hn w hb i
  have hg := P.shift_residual g w r (hn i) hb
  dsimp only at he hf hg
  have hm : P.gas (u i) r.temporal (hn i) hb = P.gas (u i) V (hn i) hb := rfl
  rw [hm] at he
  unfold QuarticGibbsModel.centeredPressure M g
  linarith only [he,hf,hg]

end Model
end Ordered.RingModes
end
