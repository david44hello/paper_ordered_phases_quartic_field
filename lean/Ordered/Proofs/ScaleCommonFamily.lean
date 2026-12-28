-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCommonWhite
public import Ordered.Proofs.ScaleLowMoment

/-! One probability law realizes every grid's standard coordinates jointly, with the scalar product giving the covariance between different grids. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open scoped RealInnerProductSpace
namespace CommonWhite

variable {A E : Type} {ι : A → Type} [∀ n, Fintype (ι n)]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev SampleSpace (ι : A → Type) := (Σ n, ι n) → ℝ

structure Family (u : ∀ n, ι n → E) where
  prob : ProbabilityMeasure (SampleSpace ι)
  gauss : ∀ (n : A), HasGaussianLaw (fun z : SampleSpace ι => fun i : ι n => z ⟨n,i⟩) prob.toMeasure
  mean : ∀ (n : A) (i : ι n), (∫ z, z ⟨n,i⟩ ∂prob.toMeasure) = 0
  second : ∀ (n m : A) (i : ι n) (j : ι m),
    (∫ z, z ⟨n,i⟩ * z ⟨m,j⟩ ∂prob.toMeasure) = ⟪u n i,u m j⟫

def family [Countable A] [CompleteSpace E] (u : ∀ n, ι n → E) : Family u := by
  let v : (Σ n, ι n) → E := fun x => u x.1 x.2
  let p := exists_common_white v
  exact ⟨p.choose,fun n => readings p.choose_spec.1 (Sigma.mk n),
    fun n i => p.choose_spec.2.1 ⟨n,i⟩,fun n m i j => p.choose_spec.2.2 ⟨n,i⟩ ⟨m,j⟩⟩

def draw (n : A) (z : SampleSpace ι) (i : ι n) := z ⟨n,i⟩

omit [∀ n, Fintype (ι n)] in
lemma draw_meas (n : A) : Measurable (draw (ι := ι) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

namespace Family
variable {u : ∀ n, ι n → E} (F : Family u)

theorem mem (n : A) (i : ι n) :
    MemLp (fun z => z ⟨n,i⟩) 2 F.prob.toMeasure :=
  ((F.gauss n).map_fun (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : ι n => ℝ) i)).memLp_two

theorem law (n : A) (hu : Orthonormal ℝ (u n)) :
    F.prob.toMeasure.map (draw n) = white (ι n) := by
  have hm : (∫ z, draw n z ∂F.prob.toMeasure) = 0 := by
    funext i
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι n => ℝ) i
    exact (L.integral_comp_comm (F.gauss n).integrable).symm.trans (F.mean n i)
  have hv (i j : ι n) : (∫ z, draw n z i * draw n z j ∂F.prob.toMeasure) = 1 * e i j := by
    refine (F.second n n i j).trans ?_
    rw [orthonormal_iff_ite.mp hu]
    simp [e,Pi.single_apply,eq_comm]
  refine (diagonal_law (F.gauss n) hm (fun _ => 1) hv).trans ?_
  simp [independentNormal,white]

def low (n : A) (M : Modes (ι n → ℝ) (ι n)) (q : ℝ) (z : SampleSpace ι) :=
  noiseMap M.b (M.inc 0 q) (draw n z)

theorem low_law (n : A) (hu : Orthonormal ℝ (u n)) (M : Modes (ι n → ℝ) (ι n)) (hq : 0 ≤ q) :
    F.prob.toMeasure.map (low n M q) = M.low q := by
  rw [IncGaussian.low_map M hq,← F.law n hu,Measure.map_map
    (noiseMap M.b (M.inc 0 q)).continuous.measurable (draw_meas n)]
  rfl

end Family
end CommonWhite

end Ordered.ScaleEvolution
end
