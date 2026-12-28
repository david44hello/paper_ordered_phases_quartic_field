-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairControl

/-! The Brownian assumptions in coordinate form. Terminal projected
normality implies all required timewise integrability by conditional
Jensen. Nothing about maxima, or moments of the heat norm, is assumed. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
open ProbabilityTheory

namespace Block

variable {Ω I : Type} [Fintype I] [m : MeasurableSpace Ω] {g : Model I}
  {μ : Measure Ω} {a : ℝ} {X : Ω → I → ℝ}

lemma expansion (f : (I → ℝ) →ₗ[ℝ] ℝ) (x : I → ℝ) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  have he : ∑ i, x i • (Pi.single i 1 : I → ℝ) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  exact (congrArg f he).symm.trans (by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm])

lemma Normal.integrable (h : Normal g μ a X) (f : (I → ℝ) →ₗ[ℝ] ℝ) :
    Integrable (fun ω => f (X ω)^128) μ := by
  let c := fun i => f (Pi.single i 1) / g.w i
  have he (x : I → ℝ) : f x = smear g.w c x := by
    rw [expansion f x]
    exact Finset.sum_congr rfl fun i _ => by
      unfold c
      rw [mul_div_cancel₀ _ (g.volume i).ne']
  have hi : MemLp id (↑(128:ℕ)) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (by simp)
  have hn : Integrable (fun y : ℝ => y^128) (gaussianReal 0 1) := by
    simpa only [id_eq,Real.norm_eq_abs,(show Even 128 by decide).pow_abs] using
      hi.integrable_norm_pow'
  have hm : Measurable (fun y : ℝ => y^128) := by fun_prop
  have hp : Integrable (fun y : ℝ => y^128) (μ.map (smear g.w c ∘ X)) := by
    rw [h.proj,integrable_map_measure hm.aestronglyMeasurable (by fun_prop)]
    simp only [Function.comp_def,mul_pow]
    exact hn.const_mul _
  simp_rw [he]
  exact hp.comp_measurable ((measurable_smear g.w c).comp h.meas)

variable [IsProbabilityMeasure μ]

/-- A scalar martingale in every site coordinate, on each compact
block. The terminal law has the standard weighted Brownian variance. -/
theorem brownian {W : ℝ → Ω → I → ℝ} (ha : 1 ≤ a) (hn : Normal g μ a (W (2*a)))
    (hc : ∀ ω, ContinuousOn (fun s => W s ω) (Icc a (2*a)))
    {ℱ : Filtration (↥(Icc a (2*a))) m}
    (hm : ∀ i, Martingale (fun s : ↥(Icc a (2*a)) => fun ω => W s.val ω i) ℱ μ) :
    Brownian g μ W a := by
  let T := ↥(Icc a (2*a))
  let b : T := ⟨2*a,by constructor <;> linarith⟩
  have hx (f : (I → ℝ) →ₗ[ℝ] ℝ) :
      Martingale (fun s : T => fun ω => f (W s.val ω)) ℱ μ := by
    have aux (F : Finset I) :
        Martingale (fun s : T => fun ω => ∑ i ∈ F, f (Pi.single i 1) * W s.val ω i) ℱ μ := by
      induction F using Finset.induction_on with
      | empty => simpa using martingale_const ℱ μ (0:ℝ)
      | insert i F hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((hm i).smul _).add ih
    have he : (fun s : T => fun ω => f (W s.val ω)) =
        fun s : T => fun ω => ∑ i, f (Pi.single i 1) * W s.val ω i :=
      funext fun _ => funext fun _ => expansion f _
    rw [he]
    exact aux _
  refine ⟨hn,ℱ,fun ω => (hc ω).domRestrict,fun s => Measurable.of_eval
    (fun i => ((hm i).stronglyAdapted s).measurable.mono (ℱ.le s) le_rfl),hx,?_⟩
  intro f s
  let Y := fun s : T => fun ω => f (W s.val ω)
  have hy : Martingale Y ℱ μ := hx f
  have he : Integrable (fun ω => (Y b ω)^128) μ := hn.integrable f
  have hj := (show Even 128 by decide).convexOn_pow (𝕜 := ℝ) |>.map_condExp_le_univ
    (ℱ.le s) (continuous_id.pow 128).lowerSemicontinuous (hy.integrable b) he
  refine (integrable_condExp (m := ℱ s) (f := fun ω => (Y b ω)^128) (μ := μ)).mono'
    (((hy.stronglyAdapted s).mono (ℱ.le s)).pow 128).aestronglyMeasurable ?_
  filter_upwards [hj,hy.condExp_ae_eq (show s ≤ b from s.property.2)] with ω hω hy'
  change ‖Y s ω ^ 128‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← hy']
  exact hω

end Block
end Ordered.TruePair
end
