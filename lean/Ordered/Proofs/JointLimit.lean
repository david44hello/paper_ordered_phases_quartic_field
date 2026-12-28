-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeshEnergy
public import Ordered.Proofs.Truncation
public import Ordered.Proofs.Tight
public import Ordered.Proofs.Average
public import Ordered.Proofs.ReferenceTilt

/-! Joint compactness at base mass zero. Only countable records are used
for weak convergence. The limiting field is decoded after the change of mass. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Topology BoundedContinuousFunction
namespace Ordered.Mesh
open Average Coordinates PeriodicMass

abbrev Sample := Code × ℝ

def encode (p : Parameters) (s n : ℕ) (a : ℕ → ℕ → Test)
    (x : Torus n s → ℝ) : Sample := (record a (torusField n s x), Q p s n x)

theorem measurable_encode (p : Parameters) (s n : ℕ) (a : ℕ → ℕ → Test) :
    Measurable (encode p s n a) :=
  ((measurable_record a).comp (measurable_torusField n s)).prodMk (measurable_Q p s n)

def recorded (p : Parameters) (s : ℕ) (a : ℕ → ℕ → Test) (n : ℕ) : ProbabilityMeasure Sample :=
  (torus p s n 0).map (encode p s n a)

variable {p : Parameters} {s : ℕ} {a : ℕ → ℕ → Test} {P : State}

theorem first_law (hz : p.field = 0) (s n : ℕ) (a : ℕ → ℕ → Test) :
    (recorded p s a n).map Prod.fst = recordLaw a (torusState (atMass p 0) n s) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [recorded,recordLaw,torusState,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_fst (measurable_encode p s n a),
    Measure.map_map (measurable_record a) (measurable_torusField n s)]
  simp only [atMass, torus, hz]
  rfl

theorem exp_bound (a : ℕ → ℕ → Test) (hd : Diagonal p s) (q : ℝ) :
    ∃ C : ℝ, ∀ n, Integrable (fun x => Real.exp (q * |x.2|)) (recorded p s a n).toMeasure ∧
      (∫ x, Real.exp (q * |x.2|) ∂(recorded p s a n).toMeasure) ≤ C := by
  obtain ⟨C,hC⟩ := exp_moment hd q
  refine ⟨C,fun n => ?_⟩
  have hm : Measurable (fun x : Sample => Real.exp (q * |x.2|)) := by fun_prop
  have he := (measurable_encode p s n a).aemeasurable (μ := (torus p s n 0).toMeasure)
  rw [recorded, ProbabilityMeasure.toMeasure_map,integrable_map_measure hm.aestronglyMeasurable he,
    integral_map he hm.aestronglyMeasurable]
  exact hC n

theorem extract (hz : p.field = 0) (hd : Diagonal p s)
    (href : Reference (atMass p 0) s P) (a : ℕ → ℕ → Test) :
    ∃ (M : ProbabilityMeasure Sample) (σ : ℕ → ℕ),
      StrictMono σ ∧ Tendsto (recorded p s a ∘ σ) atTop (𝓝 M) := by
  apply Tight.exists_joint_subseq _ (recordLaw a P)
  · simp_rw [first_law hz]
    exact tendsto_recordLaw a href.2
  · simpa only [one_mul] using exp_bound a hd 1

variable {M : ProbabilityMeasure Sample} {σ : ℕ → ℕ}

theorem moments (hd : Diagonal p s) (h : Tendsto (recorded p s a ∘ σ) atTop (𝓝 M)) :
    Tilt.HasAllExpMoments M.toMeasure Prod.snd := by
  intro q _
  obtain ⟨C,hc⟩ := exp_bound a hd q
  exact (Truncation.moment_limit h (D := fun x => Real.exp ((q:ℝ) * |x.2|))
    (by fun_prop) (fun _ => (Real.exp_pos _).le) (B := C) (fun n => hc (σ n))).1

def weight (m : ℝ) (x : Sample) := Tilt.realTiltWeight 0 m x.2

theorem continuous_weight (m : ℝ) : Continuous (weight m) := by
  unfold weight Tilt.realTiltWeight
  fun_prop

theorem second_moment (a : ℕ → ℕ → Test) (hd : Diagonal p s) (m : ℝ) :
    ∃ C : ℝ, ∀ n, Integrable (fun x => (weight m x)^2) (recorded p s a n).toMeasure ∧
      (∫ x, (weight m x)^2 ∂(recorded p s a n).toMeasure) ≤ C := by
  have bound (x : Sample) : weight m x ^ 2 ≤ Real.exp (|m| * |x.2|) := by
    rw [weight,Tilt.realTiltWeight,sq,← Real.exp_add,Real.exp_le_exp,← abs_mul]
    linarith [neg_le_abs (m * x.2)]
  obtain ⟨C,hc⟩ := exp_bound a hd |m|
  refine ⟨C,fun n => ?_⟩
  obtain ⟨hi,hb⟩ := hc n
  have hj := hi.mono_nonneg ((continuous_weight m).pow 2).measurable.aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ bound)
  exact ⟨hj,(integral_mono hj hi bound).trans hb⟩

theorem tilt_tendsto (hd : Diagonal p s) (h : Tendsto (recorded p s a ∘ σ) atTop (𝓝 M))
    (m : ℝ) (f : Sample →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, weight m x * f x ∂(recorded p s a (σ n)).toMeasure)
      atTop (𝓝 (∫ x, weight m x * f x ∂M.toMeasure)) := by
  obtain ⟨C,hc⟩ := second_moment a hd m
  exact Truncation.weighted_limit h (continuous_weight m) (fun x => (Tilt.realTiltWeight_pos ..).le)
    (B := C) (fun n => hc (σ n)) f

end Ordered.Mesh
end
