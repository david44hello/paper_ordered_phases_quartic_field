-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MarkovDensity
public import Ordered.Proofs.PairEntropy

/-! The comparison costs in the chain identity. Here p and g are the
actual single and pair densities. Positivity is only required along P. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace Ordered.Markov
open PairEntropy

variable {n : ℕ} {X : Fin (n+1) → Type} [∀ j, MeasurableSpace (X j)]
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]
    {P : Measure (Path X)} [IsProbabilityMeasure P]

/-- A joint density and its marginal densities relative to a product
of probability measures. -/
structure Densities (P : Measure (Path X)) (μ : ∀ j, Measure (X j)) where
  f : Path X → ℝ
  p : ∀ j, X j → ℝ
  g : ∀ i : Fin n, X i.castSucc × X i.succ → ℝ
  mf : Measurable f
  mp : ∀ i, Measurable (p i)
  mg : ∀ i, Measurable (g i)
  nf : ∀ ω, 0 ≤ f ω
  np : ∀ i x, 0 ≤ p i x
  ng : ∀ i x, 0 ≤ g i x
  joint : P = (Measure.pi μ).withDensity (fun ω => ENNReal.ofReal (f ω))
  marginal : ∀ j, P.map (eval j) = (μ j).withDensity (fun x => ENNReal.ofReal (p j x))
  pair : ∀ i, P.map (fun ω => (ω i.castSucc,ω i.succ)) =
    ((μ i.castSucc).prod (μ i.succ)).withDensity (fun z => ENNReal.ofReal (g i z))

theorem positive_density {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {S : Measure Ω} {ν : Measure Y} {x : Ω → Y} {f : Y → ℝ}
    (hx : Measurable x) (hf : Measurable f)
    (h : S.map x = ν.withDensity (fun y => ENNReal.ofReal (f y))) :
    ∀ᵐ ω ∂S, 0 < f (x ω) := by
  apply ae_of_ae_map (p := fun y => 0 < f y) hx.aemeasurable
  rw [h, ae_withDensity_iff' hf.ennreal_ofReal.aemeasurable]
  exact ae_of_all _ fun y h => ENNReal.ofReal_pos.mp (pos_of_ne_zero h)

namespace Densities

variable (d : Densities P μ)

def singles (j) (ω : Path X) := d.p j (ω j)
def adjacent (i : Fin n) (ω : Path X) := d.g i (ω i.castSucc,ω i.succ)

omit [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure P] in
theorem positive :
    ∀ᵐ ω ∂P, 0 < d.f ω ∧ (∀ j, 0 < d.singles j ω) ∧ ∀ i, 0 < d.adjacent i ω := by
  have hf : ∀ᵐ ω ∂P, 0 < d.f ω :=
    positive_density (x := id) measurable_id d.mf ((Measure.map_id).trans d.joint)
  have hp (j) : ∀ᵐ ω ∂P, 0 < d.singles j ω :=
    positive_density (x := eval j) (f := d.p j) (measurable_pi_apply j) (d.mp j) (d.marginal j)
  have hg (i : Fin n) : ∀ᵐ ω ∂P, 0 < d.adjacent i ω :=
    positive_density (x := fun ω : Path X => (ω i.castSucc,ω i.succ)) (f := d.g i)
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) (d.mg i) (d.pair i)
  exact hf.and ((ae_all_iff.mpr hp).and (ae_all_iff.mpr hg))

omit [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure P] in
theorem consistent (i : Fin n) :
    (((μ i.castSucc).prod (μ i.succ)).withDensity (fun z => ENNReal.ofReal (d.g i z))).fst =
      (μ i.castSucc).withDensity (fun x => ENNReal.ofReal (d.p i.castSucc x)) := by
  rw [← d.pair,← d.marginal,Measure.fst,Measure.map_map measurable_fst
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _))]
  rfl

def density (ω : Path X) := d.singles 0 ω *
  ∏ i : Fin n, d.adjacent i ω / d.singles i.castSucc ω

omit [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure P] in
theorem measurable_density : Measurable d.density := by
  have hp (i) : Measurable (d.singles i) := (d.mp i).comp (measurable_pi_apply i)
  have hg (i) : Measurable (d.adjacent i) :=
    (d.mg i).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  exact (hp 0).mul (Finset.measurable_fun_prod _ fun i _ => (hg i).div (hp i.castSucc))

theorem mass_le : (∫⁻ ω, ENNReal.ofReal (d.density ω) ∂Measure.pi μ) ≤ 1 := by
  apply chain_le d.p d.g d.mp d.mg d.np d.ng _ d.consistent
  rw [← Measure.restrict_univ (μ := μ 0), ← withDensity_apply _ MeasurableSet.univ, ← d.marginal,
    Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ]
  simp

theorem unit : UnitMass P (markovRatio d.f d.singles d.adjacent) := by
  have h₀ : ∀ ω, 0 ≤ d.density ω := fun ω =>
    mul_nonneg (d.np _ _) (Finset.prod_nonneg fun i _ => div_nonneg (d.ng _ _) (d.np _ _))
  have hp : ∀ᵐ ω ∂P, 0 < d.density ω := by
    filter_upwards [d.positive] with ω h
    exact mul_pos (h.2.1 _) (Finset.prod_pos fun i _ => div_pos (h.2.2 i) (h.2.1 _))
  have hi : Integrable d.density (Measure.pi μ) :=
    (lintegral_ofReal_ne_top_iff_integrable d.measurable_density.aestronglyMeasurable
      (ae_of_all _ h₀)).mp (ne_of_lt (lt_of_le_of_lt d.mass_le ENNReal.one_lt_top))
  have hb : (∫ ω, d.density ω ∂Measure.pi μ) ≤ 1 := by
    have he := d.mass_le
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h₀)] at he
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa using he)
  exact UnitMass.of_map_density (x := id) measurable_id.aemeasurable d.mf.aemeasurable
    (ae_of_all _ d.nf) (Measure.map_id.trans d.joint) hi (ae_of_all _ h₀)
    (by rwa [Measure.map_id]) hb

theorem endpoint (j : Fin (n+1)) (A : X j → ℝ)
    (hi : Integrable (fun x => A x ^ 2) (μ j))
    (hpos : ∀ᵐ x ∂P.map (eval j), A x ≠ 0)
    (hm : (∫ x, A x ^ 2 ∂μ j) ≤ 1) :
    UnitMass P (endpointRatio (fun ω => A (ω j)) (d.singles j)) :=
  UnitMass.of_map_density (measurable_pi_apply j).aemeasurable (d.mp j).aemeasurable
    (ae_of_all _ (d.np j)) (d.marginal j) hi (ae_of_all _ fun _ => sq_nonneg _)
    (hpos.mono fun _ h => sq_pos_of_ne_zero h) hm

end Densities
end Ordered.Markov
end
