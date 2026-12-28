-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleScalarAverage

/-! Use independent copies of the common sample for the starting field and the subsequent noise. Averaging over the second recovers the exact finite-graph response. -/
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
variable (G : ℕ → Grid ν d a b) (F : Realization G)

open Along
variable {P : ℝ → X × X → ℝ} {t : ℝ}

def responseGap (hq : 1 ≤ q) (n : ℕ) (z : Sample G × ℝ) :=
  let B := (G n).mesh.concrete hq
  Site.response B z.2 0 - Site.response B z.2 (noise G n 0 q z.1)

omit [IsFiniteMeasure ν] in
lemma responseGap_meas (hq : 1 ≤ q) (n : ℕ) : Measurable (responseGap G hq n) := by
  have h := Site.response_meas ((G n).mesh.concrete hq)
  exact (h.comp (measurable_snd.prodMk measurable_const)).sub
    (h.comp (measurable_snd.prodMk ((noise_meas G n 0 q).comp measurable_fst)))

lemma response_joint (hq : 1 ≤ q) (ht : 1 ≤ t) (n : ℕ) (x : (G n).I → ℝ) :
    (∫ z, source G ht n (x + noise G n q t z) ∂F.prob.toMeasure) =
      Site.response ((G n).mesh.concrete hq) t x := by
  let B := (G n).mesh.concrete hq
  have hi := B.M.inner_int (white_standard _) (Site.Duhamel.testP B) (Site.Duhamel.testR B)
    q t x
  change Integrable (fun z => Site.scalar B t (B.M.translate q x t z)) (white _) at hi
  change _ = ∫ z, Site.scalar B t (B.M.translate q x t z) ∂white _
  rw [← F.law n (G n).orthonormal] at hi ⊢
  exact (integral_map (μ := F.prob.toMeasure) (CommonWhite.draw_meas n).aemeasurable hi.aestronglyMeasurable).symm

theorem responseGap_mean (hp : HeatLimit G P) (hc : Coefficients G)
    (hq : 1 ≤ q) (ht : q < t) :
    Mean F.prob.toMeasure (fun n z => responseGap G hq n (z,t)) := by
  have ht' := hq.trans ht.le
  have hl := noise_admissible G F hp (le_refl (0:ℝ)) (zero_le_one.trans hq) ht.le ht'
  have hr := noise_admissible G F hp (zero_le_one.trans hq) ht.le le_rfl ht'
  let μ := F.prob.toMeasure
  have hl' := pull_noise G (δ := μ.prod μ) measurePreserving_fst hl
  have hr' := pull_noise G (δ := μ.prod μ) measurePreserving_snd hr
  have h₁ := (source_limit G hp hc ht' hr').rows
  have h₂ := (source_limit G hp hc ht' (add_noise G hl' hr')).rows
  refine (h₁.sub h₂).congr fun n z => ?_
  unfold responseGap
  have hz := response_joint G F hq ht' n 0
  simp only [zero_add] at hz
  exact congrArg₂ (· - ·) hz (response_joint G F hq ht' n (noise G n 0 q z))

omit [IsFiniteMeasure ν] in
theorem s_integral (hq : 1 ≤ q) (n : ℕ) (z : Sample G) :
    (∫ t in Ioi q, responseGap G hq n (z,t)) = sValue G hq n z := by
  let B := (G n).mesh.concrete hq
  have hs (x : (G n).I → ℝ) : IntegrableOn (fun t => Site.response B t x) (Ioi q) ∧
      B.M.atScale (Site.S B) q x = -(∫ t in Ioi q, Site.response B t x) :=
    B.M.third_integral (white_standard _) (Action.sites B.a.ref) (zero_lt_one.trans_le hq) x
  let x := noise G n 0 q z
  change (∫ t in Ioi q, Site.response B t 0 - Site.response B t x) =
    B.M.atScale (Site.S B) q x - B.M.atScale (Site.S B) q 0
  rw [integral_sub (hs 0).1 (hs x).1,(hs x).2,(hs 0).2]
  ring

end Grid

end Ordered.ScaleEvolution
end
