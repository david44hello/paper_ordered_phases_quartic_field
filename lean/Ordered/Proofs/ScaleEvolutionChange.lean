-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionScheme

/-! Local comparison of the two actual weighted laws. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {q : ℝ}

namespace Scheme
attribute [local instance] Scheme.freeProb Scheme.standardProb

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (S : Scheme E H I Ω q)

def N (t : ℝ) (x : Ω) := S.u.innovation S.M S.X x t

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem trial_endpoint :
    ∀ᵐ x ∂S.trialLaw, Tendsto (fun t => S.X.X t x) atTop (𝓝 (S.Φ x)) :=
  (tilt_ac S.free _).ae_le S.limit

theorem law [CompleteSpace H] {d : ℝ} (hb : S.u.Bound S.M S.J d) :
    IsProbabilityMeasure S.trialLaw ∧
      S.trialLaw.map (S.u.driver S.M S.X) = source S.free S.X S.ψ :=
  S.g.law S.u S.start (S.limit.mono fun _ h => ⟨_, h⟩) hb
    (S.M.local_energy (S.A.testV S.M S.std) S.pos)

theorem sde {d : ℝ} (hb : S.u.Bound S.M S.J d) :
    ∀ᵐ x ∂S.trialLaw, TrialPath S.J q d (fun s => S.X.X s x) (fun s => S.N s x)
      (S.u.drift S.M S.X x) := by
  filter_upwards [tilt_positive (μ := S.free) (S.g.weight_meas S.u S.start)] with x hx
  apply hb.sde
  intro hz
  apply hx
  simp only [exponential, ψ, raw, density, hz, zero_mul, mul_zero]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
lemma on_noStop {x : Ω} (hx : x ∈ noStop q S.data.size) {t : ℝ} (ht : q ≤ t) :
    S.u.value S.X x t = S.M.G S.V t (S.X.X t x) := by
  apply S.u.value_eq S.X ht
  exact fun r hr => sub_neg.mpr (hx r hr.1)

omit [BorelSpace E] [FiniteDimensional ℝ E] in
lemma weight_eq : ∀ᵐ x ∂S.free, x ∈ noStop q S.data.size →
    exponential S.X S.g.last S.ψ S.u x = S.data.trialWeight q S.L x := by
  let v := S.M.uncut (S.A.testV S.M S.std) S.pos
  filter_upwards [S.g.locality (S.u.value S.X) (v.value S.X) ⟨_,rfl⟩ ⟨_,rfl⟩] with x hx
  intro hd
  have hm : S.g.last (S.u.value S.X) x = S.data.mart x := by
    apply hx
    intro t ht
    exact (S.on_noStop hd ht).trans (Modes.uncut_value _ _ _ ht).symm
  have he : S.u.energy S.X x = ∫ t in Ioi q, S.data.bracketDensity x t := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [S.on_noStop hd ht.le]
    rfl
  rw [exponential, hm, he, PathData.trialWeight]
  change Real.exp (-S.L) * (cutoff q (S.data.size q x) * Real.exp (-S.data.initial x)) *
    Real.exp _ = _
  simp only [sub_eq_add_neg, Real.exp_add]
  ring

/-- Both laws exhaust the coordinate balls. In particular there is no
uniform-in-graph exponential moment hidden in the comparison. -/
theorem change [CompleteSpace H] {d : ℝ} (hb : S.u.Bound S.M S.J d) :
    S.data.LocalChange S.free S.trueLaw S.trialLaw q S.F S.L := by
  have : IsProbabilityMeasure (tilt S.free (S.data.trueWeight S.F)) := S.true_probability
  have : IsProbabilityMeasure (tilt S.free (exponential S.X S.g.last S.ψ S.u)) :=
    (S.law hb).1
  refine ⟨S.X.ball_meas, S.X.ball_mono, ?_, ?_, ?_, ?_, ?_⟩
  · exact (tilt_ac S.free _).ae_le (S.limit.mono fun _ h => S.X.exhaust h)
  · exact S.trial_endpoint.mono fun _ h => S.X.exhaust h
  · exact fun _ hA => tilt_integral S.true_meas (fun _ => (Real.exp_pos _).le) hA
  · intro n A hA _ hD
    have he : exponential S.X S.g.last S.ψ S.u =ᵐ[S.free.restrict A]
        S.data.trialWeight q S.L := by
      filter_upwards [ae_restrict_of_ae S.weight_eq, ae_restrict_mem hA] with x hx hx'
      exact hx (hD hx')
    have hn (x) : 0 ≤ exponential S.X S.g.last S.ψ S.u x :=
      mul_nonneg (S.start.nonneg _) (Real.exp_pos _).le
    obtain ⟨hi,ha⟩ := tilt_integral (μ := S.free) (S.g.weight_meas S.u S.start) hn hA
    exact ⟨hi.congr he, ha.trans (integral_congr_ae he)⟩
  · intro n
    exact (S.ito.endpoint S.A S.std S.pos S.limit).mono fun _ hx _ _ => hx

end Scheme
end Ordered.ScaleEvolution
end
