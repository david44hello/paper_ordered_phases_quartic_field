-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairSignal

/-! True path control. A Brownian input involves only maxima of
martingales with fixed deterministic row operators. The changing
resolvent is handled here by differentiation in its parameter. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block
open Function
variable {I Ω : Type} [Fintype I] {g : Model I} {p : Heat g} {a D L R S U V N q : ℝ}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Path
variable (b : Path g)

/-- The two families of fixed operators are C_a and -a C_r².
The bound is on their individual martingale maxima at fixed r. -/
structure Frozen (p : Heat g) (μ : Measure Ω) (B : ℝ → Ω → I → ℝ) (a N : ℝ) where
  lead : Ω → ℝ
  rest : ℝ → Ω → ℝ
  lead_int : Integrable lead μ
  lead_pos : ∀ ω, 0 ≤ lead ω
  lead_bound : (∫ ω, lead ω ∂μ) ≤ N * a^32
  lead_max : ∀ s ∈ Icc a (2*a), ∀ ω, p.cost a (act g (b.C a) (B s ω)) ≤ lead ω
  meas : Measurable (uncurry rest)
  pos : ∀ t ∈ Icc 0 1, ∀ ω, 0 ≤ rest t ω
  int : ∀ t ∈ Icc 0 1, Integrable (rest t) μ
  bound : ∀ t ∈ Icc 0 1, (∫ ω, rest t ω ∂μ) ≤ N * a^32
  time_int : ∀ ω, Integrable (fun t => rest t ω) unit
  rest_max : ∀ s ∈ Icc a (2*a), ∀ t ∈ Icc 0 1, ∀ ω,
    p.cost a (act g (b.dC a t) (B s ω)) ≤ rest t ω

theorem noise {B : ℝ → Ω → I → ℝ} (ha : 1 ≤ a) (z : b.Frozen p μ B a N) :
    OnBlock p μ a (2^128*(N+N)) (fun s ω => act g (b.C s) (B s ω)) := by
  have ha0 : 0 < a := by linarith
  refine of_derivative (x := fun s t ω => act g (b.C (time a t)) (B s ω))
    (d := fun s t ω => act g (b.dC a t) (B s ω))
    ha0 z.lead_int z.lead_pos z.lead_bound z.meas z.pos z.int z.bound z.time_int ?_
  intro s hs ω
  refine ⟨by rw [time_cancel ha0],?_,act_cont (K := b.dC a)
    (fun i j => (b.d_cont ha i j).1) (B s ω),fun t ht => ⟨?_,z.rest_max s hs t ht ω⟩⟩
  · simpa only [time,zero_mul,add_zero] using z.lead_max s hs ω
  · exact act_deriv (K := fun r => b.C (time a r)) (b.deriv_c ha ht) (B s ω)

/-- Scale observation with the auxiliary noise on the same probability
space as the physical field. -/
def X (Φ : Ω → I → ℝ) (B : ℝ → Ω → I → ℝ) (s : ℝ) (ω : Ω) :=
  act g (b.C s) (s • Φ ω + B s ω)

omit [MeasurableSpace Ω] in
theorem split (Φ : Ω → I → ℝ) (B : ℝ → Ω → I → ℝ) :
    b.X Φ B = fun s ω => act g (b.T s) (Φ ω) + act g (b.C s) (B s ω) := by
  funext s ω i
  simp only [X,act,smear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,T,mul_add,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

def total (D L R S U V N : ℝ) :=
  let m := costScale D L R S U V
  (2:ℝ)^128 * (2^128*(m+m) + 2^128*(N+N))

theorem blockMoment (hq : 1 ≤ q) (h : g.Close D) (hd : 0 ≤ D)
    (hu : 0 ≤ U) (hl : 0 ≤ L) (hv : ∑ i, g.w i ≤ V)
    {Φ : Ω → I → ℝ} (hΦ : Measurable Φ) (hlaw : μ.map Φ = g.law)
    (e : ∀ a ≥ q, b.Estimates p a L R S U)
    {B : ℝ → Ω → I → ℝ} (hb : ∀ a ≥ q, Nonempty (b.Frozen p μ B a N)) :
    Scale.BlockMoment μ q (total D L R S U V N) (fun s ω => p.size s (b.X Φ B s ω)) := by
  rw [b.split]
  apply moments hq
  intro a ha
  obtain ⟨z⟩ := hb a ha
  have ha' := hq.trans ha
  exact OnBlock.add (zero_lt_one.trans_le ha')
    (b.signal ha' h hd hu hl hv hΦ hlaw (e a ha)) (b.noise ha' z)

end Path
end Block
end Ordered.TruePair
end
