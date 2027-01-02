-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleHessian
public import Ordered.Proofs.ScaleSixRow

/-! The differentiated Duhamel formula for the volume gradient of the third action, with integrability of both vector integrals. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  {d q : ℝ}

namespace Site
variable {s : ℝ} (B : Concrete I d q)

def force (t : ℝ) (x : I → ℝ) := B.M.sourceGrad (P B) (R B) t x

namespace Duhamel

lemma testP : Test (P B) := (Action.sites B.a.ref).testP B.M (white_standard I)

lemma testR : Test (R B) := (Action.sites B.a.ref).testR B.M (white_standard I)

lemma pair (t : ℝ) (x u : I → ℝ) :
    B.M.pairDir (P B) (R B) t u x = smear B.a.ref.w (force B t x) u :=
  B.M.as_pair B.ortho (testP B) (testR B) t x u

lemma smear_e (y : I → ℝ) (i : I) :
    smear B.a.ref.w y (e i) = B.a.ref.w i * y i := by
  simp [smear,e,Pi.single_apply,mul_ite]

lemma integrable_of_sites {F : Ω → I → ℝ}
    (h : ∀ i, Integrable (fun z => smear B.a.ref.w (F z) (e i)) γ) :
    Integrable F γ := by
  rw [integrable_pi_iff]
  intro i
  apply (integrable_const_mul_iff (c := B.a.ref.w i)
    (isUnit_iff_ne_zero.mpr (B.a.volume i).ne') _).mp
  simpa only [smear_e B] using h i

lemma integral_e {F : Ω → I → ℝ} (hF : Integrable F γ) (i : I) :
    (∫ z, smear B.a.ref.w (F z) (e i) ∂γ) =
      smear B.a.ref.w (∫ z, F z ∂γ) (e i) := by
  simp_rw [smear_e B]
  rw [integral_const_mul]
  exact congrArg (B.a.ref.w i * ·)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).integral_comp_comm hF)

lemma eq_neg {x y : I → ℝ}
    (h : ∀ i, smear B.a.ref.w x (e i) = -smear B.a.ref.w y (e i)) :
    x = -y := by
  funext i
  apply mul_left_cancel₀ (B.a.volume i).ne'
  simpa only [smear_e B,Pi.neg_apply,mul_neg] using h i

end Duhamel

theorem force_integrable (s t : ℝ) (x : I → ℝ) :
    Integrable (fun z => force B t (B.M.translate s x t z)) (white I) := by
  refine Duhamel.integrable_of_sites B fun i => ?_
  simp_rw [← Duhamel.pair B]
  have h := white_standard I
  have hp := Duhamel.testP B
  have hr := Duhamel.testR B
  exact (B.M.inner_int h (hp.dir (e i,0)) hr s t x).add
    (B.M.inner_int h hp (hr.dir (e i,0)) s t x)

lemma Duhamel.average (s t : ℝ) (x : I → ℝ) (i : I) :
    (∫ z, B.M.pairDir (P B) (R B) t (e i) (B.M.translate s x t z) ∂white I) =
      smear B.a.ref.w (∫ z, force B t (B.M.translate s x t z) ∂white I) (e i) := by
  simp_rw [Duhamel.pair B]
  exact Duhamel.integral_e B (force_integrable B s t x) i

theorem force_integrableOn (hs : 0 < s) (x : I → ℝ) :
    IntegrableOn (fun t => ∫ z, force B t (B.M.translate s x t z) ∂white I) (Ioi s) := by
  unfold IntegrableOn
  refine Duhamel.integrable_of_sites B fun i => ?_
  simp_rw [← Duhamel.average B]
  exact B.M.direction_int (white_standard I) (Duhamel.testP B) (Duhamel.testR B) hs (e i) x

theorem duhamel (hs : 0 < s) (x : I → ℝ) :
    B.M.siteGrad (S B) s x =
      -(∫ t in Ioi s, ∫ z, force B t (B.M.translate s x t z) ∂white I) := by
  have ho : B.M.Orthonormal B.a.ref.w := B.ortho
  have ht : Test (S B) := (Action.sites B.a.ref).testS B.M (white_standard I)
  have hi := force_integrableOn B hs x
  unfold IntegrableOn at hi
  refine Duhamel.eq_neg B fun i => ?_
  rw [← Modes.differential ho ht,← Duhamel.integral_e B hi i]
  simp_rw [← Duhamel.average B]
  exact B.M.differentiated (white_standard I) (Action.sites B.a.ref) hs (e i) x

end Site

end Ordered.ScaleEvolution
end
