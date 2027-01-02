-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleRandomMoment

/-! Use the moment inequalities and convergence in measure for the same sequence of spatial functions. -/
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
 {f g : ℕ → Ω × X → ℝ} [IsProbabilityMeasure γ]

namespace Random

theorem add (hf : Random γ μ f) (hg : Random γ μ g) :
    Random γ μ (fun n x => f n x + g n x) := by
  obtain ⟨a,ha,fa⟩ := hf.lim
  obtain ⟨b,hb,gb⟩ := hg.lim
  exact ⟨⟨_,ha.add hb,fa.add gb⟩,hf.bounds.op hg.bounds (· + ·) (fa.add gb).meas
    (fun r => ⟨r,2^(2*r),by positivity,fun x y => plus_bound x y r⟩)⟩

theorem sub (hf : Random γ μ f) (hg : Random γ μ g) :
    Random γ μ (fun n x => f n x - g n x) := by
  obtain ⟨a,ha,fa⟩ := hf.lim
  obtain ⟨b,hb,gb⟩ := hg.lim
  refine ⟨⟨_,ha.sub hb,fa.sub gb⟩,hf.bounds.op hg.bounds (· - ·) (fa.sub gb).meas ?_⟩
  intro r
  refine ⟨r,2^(2*r),by positivity,fun x y => ?_⟩
  simpa only [sub_eq_add_neg,(even_two_mul r).neg_pow] using plus_bound x (-y) r

theorem mul (hf : Random γ μ f) (hg : Random γ μ g) :
    Random γ μ (fun n x => f n x * g n x) := by
  obtain ⟨a,ha,fa⟩ := hf.lim
  obtain ⟨b,hb,gb⟩ := hg.lim
  exact ⟨⟨_,ha.mul hb,fa.mul gb⟩,hf.bounds.op hg.bounds (· * ·) (fa.mul gb).meas
    (fun r => ⟨2*r,1,zero_le_one,fun x y => times_bound x y r⟩)⟩

theorem spatial {k : ℕ → X → ℝ} (hk : Bounded μ k) :
    Random γ μ (fun n z => k n z.2) := by
  obtain ⟨a,ha,hk,C,hC⟩ := hk
  refine ⟨⟨_,ha.comp measurable_snd,Moments.pull hk _ measurable_snd
    Measure.quasiMeasurePreserving_snd⟩,?_⟩
  intro r
  refine ⟨C^(2*r),even_pos _ _,fun n x => ⟨integrable_const ((k n x)^(2*r)),?_⟩⟩
  change (∫ _ : Ω, k n x ^ (2*r) ∂γ) ≤ _
  rw [integral_const,probReal_univ,one_smul,← (even_two_mul r).pow_abs (k n x)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC n x) _

lemma const (γ : Measure Ω) [IsProbabilityMeasure γ] (μ : Measure X) [IsFiniteMeasure μ] (a : ℝ) :
    Random γ μ (fun _ _ => a) := spatial (Bounded.const μ a)

theorem pow (hf : Random γ μ f) (r : ℕ) : Random γ μ (fun n x => f n x^r) := by
  induction r with
  | zero => simpa using const γ μ 1
  | succ r ih => simp only [pow_succ]; exact ih.mul hf

theorem left (hf : Random γ μ f) :
    Random γ (μ.prod μ) (fun n z => f n (z.1,z.2.1)) := by
  obtain ⟨a,ha,fa⟩ := hf.lim
  refine ⟨⟨_,ha.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)),
    Moments.left fa⟩,fun r => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.bounds r
  exact ⟨C,hC,fun n x => h n x.1⟩

theorem right (hf : Random γ μ f) :
    Random γ (μ.prod μ) (fun n z => f n (z.1,z.2.2)) := by
  obtain ⟨a,ha,fa⟩ := hf.lim
  refine ⟨⟨_,ha.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)),
    Moments.right fa⟩,fun r => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.bounds r
  exact ⟨C,hC,fun n x => h n x.2⟩

theorem congr (hf : Random γ μ f) (h : ∀ n z, f n z = g n z) : Random γ μ g :=
  (funext fun n => funext (h n) : f = g) ▸ hf

end Random
end Along

end Ordered.ScaleEvolution
end
