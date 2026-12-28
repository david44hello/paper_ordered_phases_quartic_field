-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Probability.HasLawExists
public import Ordered.Proofs.RingModesAssembly
public import Ordered.Proofs.RingModesOscillator

/-!
# Independent copies of one scalar noise and the two circle laws
The scale parameter
is one at the first period and two at the second.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Finset Thermal MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace Oscillator.Brownian

variable {n : ℕ} {R b : ℝ} (W : Brownian) (P : Model n R b)

include W in
theorem oscillators {T : ℝ} (hT : 0 < T) : Nonempty (Oscillators P T) := by
  obtain ⟨Ω,m,μ,Y,hY,hL,hI,hμ⟩ := exists_iid (Channel n) W.μ
  let X := fun k z => W.path T (P.omega k) (Y k z)
  have hm (k : Channel n) : Measurable (Function.uncurry (X k)) :=
    (W.path_meas T (P.omega k)).comp (((hY k).comp measurable_fst).prodMk measurable_snd)
  have hi : iIndepFun X μ :=
    hI.comp (fun k => W.path T (P.omega k)) (fun k =>
      Oscillators.curried _ (W.path_meas T (P.omega k)))
  refine ⟨⟨Ω,μ,X,hm,hi,?_⟩⟩
  intro k r t ht a
  obtain ⟨q,hq,h⟩ := W.path_law hT (P.omega_pos k) r t ht a
  exact ⟨q,hq,h.comp (hL k)⟩

def ensemble {T : ℝ} (hT : 0 < T) : Oscillators P T :=
  Classical.choice (W.oscillators P hT)

def first : CircleData P.data P.M P.labels b :=
  let Z := W.ensemble P (mul_pos one_pos P.period)
  { Y := Z.interaction
    sites := Z.sites one_pos
    data := by
      intro l
      have h := (Z.circle one_pos).data l
      change (P.scaled 1 one_pos).OnCircle P.M (1*b) l (Z.sites one_pos l) at h
      rw [P.scaled_one, one_mul] at h
      exact h
    action := fun _ => ae_of_all _ fun _ => rfl
    increments := fun _ _ _ h => (Z.blocks one_pos).increment h
    value := ae_of_all _ fun _ => rfl }

def second : CircleData P.data.double P.M P.labels (2*b) :=
  (W.ensemble P (mul_pos two_pos P.period)).circle two_pos

end Oscillator.Brownian

end Ordered.RingModes
