-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCostLimit

/-! Elementary limit operations with measurable representatives. These handle bounded coefficients and integrable errors on fixed common spaces. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts
namespace Along
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f g : ℕ → X → ℝ}

def Bounded (μ : Measure X) (f : ℕ → X → ℝ) : Prop :=
  ∃ a : X → ℝ, Measurable a ∧ Converges μ f a ∧ ∃ C : ℝ, ∀ n x, |f n x| ≤ C

def Mean (μ : Measure X) (f : ℕ → X → ℝ) : Prop :=
  ∃ a : X → ℝ, Measurable a ∧ Strong μ 1 f a

theorem Bounded.const (μ : Measure X) [IsFiniteMeasure μ] (c : ℝ) :
    Bounded μ (fun _ _ => c) := ⟨_,measurable_const,Converges.const μ c,|c|,fun _ _ => le_rfl⟩

theorem Bounded.mul (hf : Bounded μ f) (hg : Bounded μ g) :
    Bounded μ (fun n x => f n x * g n x) := by
  obtain ⟨a,ha,hf,C,hC⟩ := hf
  obtain ⟨b,hb,hg,D,hD⟩ := hg
  refine ⟨_,ha.mul hb,hf.mul hg,C*D,fun n x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC n x) (hD n x) (abs_nonneg _) ((abs_nonneg _).trans (hC n x))

theorem Bounded.sub (hf : Bounded μ f) (hg : Bounded μ g) :
    Bounded μ (fun n x => f n x - g n x) := by
  obtain ⟨a,ha,hf,C,hC⟩ := hf
  obtain ⟨b,hb,hg,D,hD⟩ := hg
  exact ⟨_,ha.sub hb,hf.sub hg,C+D,fun n x => (abs_sub _ _).trans (add_le_add (hC n x) (hD n x))⟩

theorem Bounded.pull (hf : Bounded μ f) (p : Y → X)
    (hm : Measurable p) (hq : QuasiMeasurePreserving p ν μ) :
    Bounded ν (fun n y => f n (p y)) := by
  obtain ⟨a,ha,hf,C,hC⟩ := hf
  exact ⟨_,ha.comp hm,Moments.pull hf p hm hq,C,fun n y => hC n _⟩

theorem Mean.hasLimit (hf : Mean μ f) : Grid.HasLimit μ f := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨a,ha,(hf.conv one_ne_zero).lim⟩

theorem Mean.weight (hf : Mean μ f) (hg : Bounded μ g) :
    Mean μ (fun n x => g n x * f n x) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg,D,hD⟩ := hg
  exact ⟨_,hb.mul ha,hf.weight hg (M := D) (fun n => ae_of_all _ (hD n))⟩

theorem Mean.add (hf : Mean μ f) (hg : Mean μ g) : Mean μ (fun n x => f n x + g n x) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨_,ha.add hb,hf.add hg⟩

theorem Mean.rows {u : ℕ → X × Y → ℝ} (hu : Mean (μ.prod ν) u) :
    Mean μ (fun n x => ∫ y, u n (x,y) ∂ν) := by
  obtain ⟨a,ha,hu⟩ := hu
  exact ⟨_,ha.stronglyMeasurable.integral_prod_right'.measurable,hu.rows⟩

theorem Mean.congr (hf : Mean μ f) (he : ∀ n x, f n x = g n x) : Mean μ g :=
  (funext fun n => funext (he n) : f = g) ▸ hf

end Along

end Ordered.ScaleEvolution
end
