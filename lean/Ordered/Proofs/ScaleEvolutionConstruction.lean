-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionGraph
public import Ordered.Proofs.ScaleEvolutionClock
public import Ordered.Proofs.ScaleEvolutionStopped

/-! A one-graph construction. The stochastic rules below are universal
over continuous Gaussian martingales in independent coordinates with
the prescribed deterministic clock, without any graph action, cutoff,
or trial process in their hypotheses. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale ProbabilityTheory
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {M : Modes E I} {q : ℝ}

/-- Independent Gaussian clocks. A coordinate with zero variance up
to a time can be allowed by the stochastic rules as well. -/
structure ClockLaw (M : Modes E I) (μ : Measure Ω) (q : ℝ) (U : ℝ → Ω → I → ℝ) : Prop where
  meas : ∀ t, Measurable (U t)
  cont : ∀ x, ContinuousOn (fun t => U t x) (Ici q)
  gaussian : ∀ J : Type, ∀ [Fintype J], ∀ t : J → ℝ, (∀ j, q ≤ t j) →
    HasGaussianLaw (fun x j => U (t j) x) μ
  centered : ∀ t ≥ q, (∫ x, U t x ∂μ) = 0
  clock : ∀ s ≥ q, ∀ t ≥ s, ∀ i j,
    (∫ x, U s x i * U t x j ∂μ) = (∫ r in Ioc 0 s, M.r r i ^ 2) * e i j

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Input.clockLaw (B : Input M μ) (hq : 0 ≤ q) : ClockLaw M μ q B.coord where
  meas := B.coord_meas
  cont x := B.coord_cont x hq
  gaussian _ _ t ht := B.gaussian t fun j => hq.trans (ht j)
  centered _ ht := B.mean (hq.trans ht)
  clock s hs t ht i j := by
    rw [Modes.clock le_rfl (hq.trans hs), B.second (hq.trans hs) ht]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- General stochastic-calculus input. X is any linear image of the given
independent clocks. No nonsingularity of the image is required. -/
def StochasticRules (E I Ω : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [Fintype I] [MeasurableSpace Ω] : Prop :=
  ∀ (M : Modes E I) (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ), 0 ≤ q →
    ∀ (U : ℝ → Ω → I → ℝ), ClockLaw M μ q U → ∀ X : Paths E Ω q,
      (∀ t x, X.X t x = M.synth (U t x)) → ∃ g : Girsanov M X μ, Ito g

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [IsProbabilityMeasure μ]

/-- Realize the scheme from the raw observation, using the actual
product Gaussian for every convolution. -/
def Input.scheme (B : Input M μ) (rules : StochasticRules E I Ω)
    (hq : 1 ≤ q) {K : Type} [Fintype K] (a : Graph K) (read : K → E →L[ℝ] ℝ)
    (hw : ∀ i, 0 ≤ a.w i) (hp : ∀ i, 0 < a.lam i) (J : ℝ → E →L[ℝ] H)
    (hd : DecreasingNorm J)
    (hc : ContinuousOn (fun p : ℝ × E => ‖J p.1 p.2‖) (Ici q ×ˢ univ))
    (hl : ∃ k : ℝ, 0 ≤ k ∧ ∀ t ≥ q, ∀ x, ‖x‖ ≤ k * ‖J t x‖) :
    Scheme E H I Ω q :=
  let hq' := zero_le_one.trans hq
  let s := rules M μ q hq' B.coord (B.clockLaw hq') (B.paths hq') (fun _ _ => rfl)
  { hq := hq
    M := M
    A := Action.graph a read
    γ := white I
    std := white_standard I
    J := J
    decreasing := hd
    continuous := hc
    lower := hl
    X := B.paths hq'
    free := μ
    Φ := B.Φ
    measurable := M.synth.continuous.measurable.comp B.my
    limit := B.endpoint
    support := B.support hq'
    int := Action.graph_integrable a read μ (M.synth.continuous.measurable.comp B.my) hw hp
    g := s.choose
    ito := s.choose_spec }

namespace Modes

variable {K : Type} [Fintype K] (D : Modes (K → ℝ) I)

def kernel (t : ℝ) (i j : K) := ∑ k, D.r t k * D.b k i * D.b k j

omit [Fintype K] in
lemma symmetric (t : ℝ) (i j : K) : D.kernel t j i = D.kernel t i j :=
  Finset.sum_congr rfl fun _ _ => by ring

def graph (q : ℝ) (w lam b : K → ℝ) : Graph K where
  w := w
  lam := lam
  b := b
  C := D.kernel 0
  K := D.kernel q
  symC := D.symmetric 0
  symK := D.symmetric q

def Orthonormal (w : K → ℝ) : Prop :=
  ∀ k l, (∑ i, w i * D.b k i * D.b l i) = e k l

lemma project {w : K → ℝ} (ho : D.Orthonormal w) (y : I → ℝ) (k : I) :
    (∑ i, w i * D.b k i * D.synth y i) = y k := by
  have he : ∀ i, D.synth y i = ∑ l, y l * D.b l i := by
    intro i
    change (∑ l, y l • D.b l) i = _
    simp [Finset.sum_apply]
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  have he' (l : I) : (∑ i, w i * D.b k i * (y l * D.b l i)) = y l * e k l := by
    rw [← ho, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he']
  simp [e, Pi.single_apply]

omit [IsProbabilityMeasure μ] in
/-- Weighted-site version, in the order used by TruePair.Block.act. -/
theorem observation {w : K → ℝ} (ho : D.Orthonormal w) (B : Input D μ) (s : ℝ)
    (x : Ω) (i : K) :
    B.X s x i = ∑ j, w j * D.kernel s i j * (s • B.Φ x + D.synth (B.W s x)) j := by
  let y := s • B.Y x + B.W s x
  have hy : s • B.Φ x + D.synth (B.W s x) = D.synth y := by
    simp [y, Input.Φ]
  rw [hy]
  change (∑ k, B.coord s x k • D.b k) i = _
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,kernel,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j k => w j * (D.r s k * D.b k i * D.b k j) * D.synth y j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have ha : B.coord s x k = D.r s k * y k := rfl
  rw [ha, ← D.project ho y k, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- All three graph kernels are fixed by the same spectral data. -/
def siteScheme (B : Input D μ) (rules : StochasticRules (K → ℝ) I Ω)
    (hq : 1 ≤ q) (w lam b : K → ℝ) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 < lam i)
    (J : ℝ → (K → ℝ) →L[ℝ] H) (hd : DecreasingNorm J)
    (hc : ContinuousOn (fun p : ℝ × (K → ℝ) => ‖J p.1 p.2‖) (Ici q ×ˢ univ))
    (hl : ∃ k : ℝ, 0 ≤ k ∧ ∀ t ≥ q, ∀ x, ‖x‖ ≤ k * ‖J t x‖) :
    Scheme (K → ℝ) H I Ω q :=
  B.scheme rules hq (D.graph q w lam b)
    (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) i) hw hp J hd hc hl

end Modes

end Ordered.ScaleEvolution
end
