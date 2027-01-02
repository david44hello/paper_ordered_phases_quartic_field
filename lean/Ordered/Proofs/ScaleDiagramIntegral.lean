-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleTripleCoordinates
public import Ordered.Proofs.ScaleSiteRandom

/-! Change the one-, two- and three-site sums to integrals in the common coordinates. Keep one density for each occurrence of a site. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : ℕ → Grid ν d a b)

open Along
variable {P : ℝ → X × X → ℝ}

def triDensity (n : ℕ) (x : X × X × X) := density G n x.1 * densityPair G n x.2

lemma bounded_density (hp : HeatLimit G P) : Along.Bounded ν (density G) :=
  ⟨_,measurable_const,hp.density_conv,_,hp.density_le⟩

lemma bounded_triDensity (hp : HeatLimit G P) : Along.Bounded (triMeasure ν) (triDensity G) :=
  ((bounded_density G hp).first (ν.prod ν)).mul ((density_pair_bound G hp).second ν)

lemma triple_formula (n : ℕ) (f : (G n).I → (G n).I → (G n).I → ℝ)
    (hi : Integrable (fun x : X × X × X => triDensity G n x *
      f ((G n).cells.site x.1) ((G n).cells.site x.2.1) ((G n).cells.site x.2.2)) (triMeasure ν)) :
    (∫ x : X × X × X, triDensity G n x *
      f ((G n).cells.site x.1) ((G n).cells.site x.2.1) ((G n).cells.site x.2.2) ∂triMeasure ν) =
      Scale.triple (G n).mesh.G.w f := by
  let Q := (G n).cells
  rw [integral_prod _ hi]
  let r i := Scale.pair (G n).mesh.G.w (f i)
  refine Eq.trans ?_ ((Q.sum_eq r).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (∫ p, density G n x * densityPair G n p * f (Q.site x) (Q.site p.1) (Q.site p.2)
      ∂ν.prod ν) = density G n x * Scale.pair _ (f (Q.site x))
    simp only [mul_assoc,integral_const_mul]
    rw [integrate_pair]
  · simp only [r,Scale.pair,Scale.triple,Finset.mul_sum,mul_assoc]

def ScalarLimit (u : ℕ → ℝ) := ∃ b, Tendsto u atTop (𝓝 b)

lemma first_diagram (hp : HeatLimit G P) {f : ∀ n, (G n).I → ℝ}
    (h : Along.Bounded ν (fun n x => f n ((G n).cells.site x))) :
    ScalarLimit (fun n => Scale.single (G n).mesh.G.w (f n)) := by
  obtain ⟨a,ha⟩ := ((bounded_density G hp).mul h).mean.limit
  exact ⟨a,ha.congr' (Eventually.of_forall fun n => (G n).cells.sum_eq (f n))⟩

lemma second_diagram (hp : HeatLimit G P) {f : ∀ n, (G n).I → (G n).I → ℝ}
    (h : Along.Bounded (ν.prod ν) (fun n x =>
      f n ((G n).cells.site x.1) ((G n).cells.site x.2))) :
    ScalarLimit (fun n => Scale.pair (G n).mesh.G.w (f n)) := by
  obtain ⟨a,ha⟩ := ((density_pair_bound G hp).mul h).mean.limit
  exact ⟨a,ha.congr' (Eventually.of_forall fun n => integrate_pair G n (f n))⟩

lemma third_diagram (hp : HeatLimit G P) {f : ∀ n, (G n).I → (G n).I → (G n).I → ℝ}
    (h : Mean (triMeasure ν) (fun n x =>
      f n ((G n).cells.site x.1) ((G n).cells.site x.2.1) ((G n).cells.site x.2.2))) :
    ScalarLimit (fun n => Scale.triple (G n).mesh.G.w (f n)) := by
  have hw := h.weight (bounded_triDensity G hp)
  obtain ⟨a,ha⟩ := hw.limit
  obtain ⟨_,_,h⟩ := hw
  exact ⟨a,ha.congr' (Eventually.of_forall fun n => triple_formula G n (f n)
    (memLp_one_iff_integrable.mp (h.mem n)))⟩

end Grid

end Ordered.ScaleEvolution
end
