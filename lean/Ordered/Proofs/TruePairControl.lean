-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairGaussian
public import Ordered.Proofs.TruePairStochastic

/-! Section 13. The common probability space can support both the Gibbs
sample and the Brownian motion. Independence is not needed for this bound. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block
variable {I Ω : Type} [Fintype I] [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Model I} {p : Heat g}
  {a D L R S U V P H q : ℝ}

def Brownian (g : Model I) (μ : Measure Ω) (W : ℝ → Ω → I → ℝ) (a : ℝ) :=
  Normal g μ a (W (2*a)) ∧ ∃ ℱ : Filtration (↥(Icc a (2*a))) m,
    Driver (fun s : ↥(Icc a (2*a)) => W s.val) ℱ μ

namespace Path
variable (b : Path g)

/-- The two covariance estimates for terminal Gaussian smears. -/
def Noise (p : Heat g) (a P H : ℝ) : Prop :=
  NoiseRows p a P H (b.C a) ∧ ∀ t ∈ Icc 0 1, NoiseRows p a P H (b.dC a t)

theorem frozen_of_normal {W : ℝ → Ω → I → ℝ} (ha : 1 ≤ a)
    (hp : 0 ≤ P) (hv : ∑ i, g.w i ≤ V)
    (hn : b.Noise p a P H) (hw : Brownian g μ W a) :
    Nonempty (b.Frozen p μ W a (4 * noiseConst P H V)) := by
  obtain ⟨hx,ℱ,hb⟩ := hw
  have hi (f : (I → ℝ) →ₗ[ℝ] ℝ) : Integrable (fun ω => f (W (2*a) ω)^128) μ :=
    hb.moments f ⟨2*a,by constructor <;> linarith⟩
  exact b.frozen ha hb ⟨hn.1.terminal (by linarith) hp hv hx hi,
    fun t ht => (hn.2 t ht).terminal (by linarith) hp hv hx hi⟩

/-- Section 13 true block bound with all stochastic maxima and the mixed
moments removed from the assumptions. -/
theorem control (hq : 1 ≤ q) (h : g.Close D) (hd : 0 ≤ D)
    (hu : 0 ≤ U) (hl : 0 ≤ L) (hp : 0 ≤ P) (hv : ∑ i, g.w i ≤ V)
    {Φ : Ω → I → ℝ} (hΦ : Measurable Φ) (hlaw : μ.map Φ = g.law)
    (e : ∀ a ≥ q, b.Estimates p a L R S U)
    (n : ∀ a ≥ q, b.Noise p a P H)
    {W : ℝ → Ω → I → ℝ} (hw : ∀ a ≥ q, Brownian g μ W a) :
    Scale.BlockMoment μ q (total D L R S U V (4 * noiseConst P H V))
      (fun s ω => p.size s (b.X Φ W s ω)) :=
  b.blockMoment hq h hd hu hl hv hΦ hlaw e
    (fun _ ha => b.frozen_of_normal (hq.trans ha) hp hv (n _ ha) (hw _ ha))

end Path
end Block
end Ordered.TruePair
end
