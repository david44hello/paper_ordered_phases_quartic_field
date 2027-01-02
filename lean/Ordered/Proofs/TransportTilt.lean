-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Tilt
public import Ordered.Proofs.TransportHigh

/-! Conditional mass continuation on actual observation events. The sample
space can carry the full field and Q, or just its restriction and Q.
For each event the same two disintegrations are used at the target mass
and throughout the accumulating sequence. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuarticField Set Filter
open scoped Topology ENNReal

namespace Ordered.Transport

/-- One disintegration at the base mass. Its test coordinates have the
actual interior type. No measurability of Q with respect to X is required. -/
structure ChartTilt (D : Domain) where
  Ω : Type
  space : MeasurableSpace Ω
  J : Kernel Trace Ω
  markov : IsMarkovKernel J
  X : Ω → Inside D.val
  Q : Ω → ℝ
  mX : Measurable X
  mQ : Measurable Q

attribute [instance] ChartTilt.space ChartTilt.markov

variable {D : Domain} {P T S : State} {K : Specification} {b μ : ℝ}

namespace ChartTilt

/-- In particular one may disintegrate a law on (full field, Q). -/
def field (D : Domain) (J : Kernel Trace (Field × ℝ)) [IsMarkovKernel J] : ChartTilt D :=
  ⟨_, inferInstance, J, inferInstance, observe D.val ∘ Prod.fst, Prod.snd,
    (measurable_observe _).comp measurable_fst, measurable_snd⟩

def interior (D : Domain) (J : Kernel Trace (Inside D.val × ℝ)) [IsMarkovKernel J] :
    ChartTilt D :=
  ⟨_, inferInstance, J, inferInstance, Prod.fst, Prod.snd, measurable_fst, measurable_snd⟩

variable (R : ChartTilt D)

def ratio (b μ : ℝ) (A : Set (Inside D.val)) (z : Trace) :=
  Tilt.realCondRatio (R.J z) R.X R.Q b A μ

theorem measurable_ratio (b μ : ℝ) {A : Set (Inside D.val)} (hA : MeasurableSet A) :
    Measurable (R.ratio b μ A) := by
  have hw : Measurable (fun ω => Tilt.realTiltWeight b μ (R.Q ω)) :=
    Real.measurable_exp.comp ((R.mQ.const_mul (b - μ)).div_const 2)
  have hi : Measurable ((R.X ⁻¹' A).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator (R.mX hA)
  exact (hi.mul hw).stronglyMeasurable.integral_kernel.measurable.div
    ((measurable_const.mul hw).stronglyMeasurable.integral_kernel.measurable)

def Moments (K : Specification) (T : State) : Prop :=
  ∀ᵐ z ∂T.toMeasure.map (K.trace D), Tilt.HasAllExpMoments (R.J z) R.Q

/-- Representation of a given interior kernel on a specified trace marginal.
The base trace measure and the target reference need only agree on null sets. -/
def Represents (ρ : Measure Trace) (k : InteriorKernel D.val) (b μ : ℝ) : Prop :=
  ∀ A, MeasurableSet A → ∀ᵐ z ∂ρ, (k z).real A = R.ratio b μ A z

/-- A high-mass formula relative to the *common* trace. It can be supplied
directly or via the high-mass DLR equation and its ratio representation. -/
def Conditional (K : Specification) (P : State) (b μ : ℝ) : Prop :=
  ∀ A, MeasurableSet A →
    R.ratio b μ A ∘ K.trace D =ᵐ[P.toMeasure]
      P.toMeasure[(observe D.val ⁻¹' A).indicator (fun _ => (1 : ℝ)) |
        regionSigma (exterior D.val)]

theorem represents_of_tilt {ρ ρμ : Measure Trace} [SigmaFinite ρ] [SFinite ρμ]
    {k : InteriorKernel D.val} [IsMarkovKernel k]
    (hexp : ∀ᵐ z ∂ρ, Tilt.HasAllExpMoments (R.J z) R.Q)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤)
    (hd : ρμ ⊗ₘ k =
      c • ((Tilt.tiltedMeasure (ρ ⊗ₘ R.J) (fun x => R.Q x.2) b μ).map (Prod.map id R.X))) :
    (ρμ ≪ ρ ∧ ρ ≪ ρμ) ∧ R.Represents ρμ k b μ := by
  obtain ⟨heq,hr⟩ := Tilt.ae_realCondRatio_of_compProd_tilted R.mX R.mQ b μ hexp hc hc' hd
  exact ⟨heq, fun A hA => heq.1.ae_le (hr A hA)⟩

theorem conditional_of_dlr {q : Parameters} {L : Specification} {ρ : Measure Trace}
    (hp : DLR q L P) (hm : Measurable (K.trace D))
    (he : K.trace D =ᵐ[P.toMeasure] L.trace D)
    (hac : P.toMeasure.map (K.trace D) ≪ ρ)
    (hrep : R.Represents ρ (L.inside D) b μ) :
    R.Conditional K P b μ := by
  intro A hA
  refine EventuallyEq.trans ?_ (hp.2 D A hA)
  filter_upwards [he, ae_of_ae_map hm.aemeasurable (hac.ae_le (hrep A hA))] with X hx hz
  rw [Function.comp_apply, ← hx]
  exact hz.symm

end ChartTilt

variable {p : Parameters} {g : O} {h : E} {τ : Trace → Trace}
  {s t : ℕ} {family family' : Set State}

/-- The two target formulas and conditional formulas for invariant laws
along a real sequence. Only the source chart needs reverse domination.
No agreement between transported conditional ratios is part of the data. -/
structure RatioSequence (p : Parameters) (K : Specification) (g : O) (h : E)
    (D : Domain) (T S : State) where
  left : ChartTilt (source g h D)
  right : ChartTilt D
  base : ℝ
  /-- Independent of the mass used to construct the joint law. -/
  accumulation : ℝ
  mass : ℕ → ℝ
  lim : Tendsto mass atTop (𝓝 accumulation)
  distinct : ∃ᶠ n in atTop, mass n ≠ accumulation
  moments : left.Moments K T
  moments' : right.Moments K S
  target : left.Represents (T.toMeasure.map (K.trace (source g h D)))
    (K.inside (source g h D)) base p.mass
  target' : right.Represents (S.toMeasure.map (K.trace D)) (K.inside D) base p.mass
  invariant : ∀ n, ∃ P : State, P.map (act g h) = P ∧ LocallyNormal p P ∧
    marginal T (source g h D).val ≪ marginal P (source g h D).val ∧
    left.Conditional K P base (mass n) ∧ right.Conditional K P base (mass n)

/-- Apply the entire identity theorem in Tilt separately for each event.
This needs no countability assumption on the raw product of all smears. -/
theorem RatioSequence.event (r : RatioSequence p K g h D T S)
    (hr : ReferenceEquivalence p) (hτ : TraceAction K g h D T S τ)
    (he : Encloses (source g h D).val s) (ht : Reference p s T)
    (he' : Encloses D.val t) (hs : Reference p t S)
    (hγ : SharpTrace (source g h D).val family (K.trace (source g h D)))
    (hγ' : SharpTrace D.val family' (K.trace D))
    (hT : T ∈ family) (hS : S ∈ family')
    (hmem : ∀ P, LocallyNormal p P → P ∈ family ∧ P ∈ family')
    (A : Set (Inside D.val)) (hA : MeasurableSet A) :
    ∀ᵐ z ∂T.toMeasure.map (K.trace (source g h D)),
      (K.inside D (τ z)).real A =
        (K.inside (source g h D) z).real (reindex g h D.val ⁻¹' A) := by
  let B := reindex g h D.val ⁻¹' A
  have hB : MeasurableSet B := measurable_reindex g h D.val hA
  have hac := (hτ.equivalent hr he ht he' hs hγ.1).1
  have hseq (n : ℕ) : ∀ᵐ z ∂T.toMeasure.map (K.trace (source g h D)),
      r.right.ratio r.base (r.mass n) A (τ z) = r.left.ratio r.base (r.mass n) B z := by
    obtain ⟨P,hi,hp,hrev,hl,hu⟩ := r.invariant n
    exact hτ.event_of_invariant hi
      (hr.normal_ac hp (source g h D).property.1.1 (source g h D).property.2 he ht) hrev
      (hr.normal_ac hp D.property.1.1 D.property.2 he' hs)
      hγ hγ' hT hS (hmem P hp).1 (hmem P hp).2 hA
      (r.left.measurable_ratio _ _ hB) (r.right.measurable_ratio _ _ hA)
      (hl B hB) (hu A hA)
  filter_upwards [r.moments, Tilt.ae_comp_of_map_absolutelyContinuous hτ.1 hac r.moments',
    r.target B hB, Tilt.ae_comp_of_map_absolutelyContinuous hτ.1 hac (r.target' A hA),
    ae_all_iff.mpr hseq] with z hz hz' hzL hzR hseq'
  exact hzR.trans (((Tilt.eq_complexTilt_and_realCondRatio_of_seq
    r.right.mX r.right.mQ r.left.mX r.left.mQ r.base hA hB
    hz' hz r.lim r.distinct hseq').2.2 p.mass).trans hzL.symm)

/-- One pair of tori per motion and domain, with arbitrarily large sides.
The two conditional disintegrations may depend on that pair. -/
def ConditionalRatios (p : Parameters) (K : Specification) : Prop :=
  ∀ (g : O) (h : E) (D : Domain) (s₀ : ℕ),
    ∃ T ∈ referenceFamily p (source g h D) s₀, ∃ S ∈ referenceFamily p D s₀,
      Nonempty (RatioSequence p K g h D T S)

end Ordered.Transport
end
