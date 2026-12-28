-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleRandomAlgebra
public import Ordered.Proofs.ScaleAlongMixed

/-! Pass the polynomial input through one spatial kernel, retaining convergence in mean on the full sample space. -/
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

theorem Random.product (hf : Random γ μ f) {k : ℕ → X → ℝ} (hk : Mean μ k) :
    Mean (γ.prod μ) (fun n p => k n p.2 * f n p) := by
  obtain ⟨a,ha,h⟩ := hf.lim
  obtain ⟨C,hC,hb⟩ := hf.bounds 1
  exact hk.product h ha hC hb

theorem Random.mean (hf : Random γ μ f) : Mean (γ.prod μ) f := by
  obtain ⟨a,ha,h⟩ := hf.lim
  obtain ⟨C,hC,hb⟩ := hf.bounds 1
  have h1 := Moments.on_product h 1 hb
  simp only [pow_one] at h1
  exact ⟨a,ha,h1⟩

theorem Random.div (hf : Random γ μ f) (a : ℝ) :
    Random γ μ (fun n x => f n x / a) := by
  simpa only [div_eq_mul_inv] using hf.mul (Random.const γ μ a⁻¹)

theorem Mean.sub {u v : ℕ → X → ℝ} (hu : Mean μ u) (hv : Mean μ v) :
    Mean μ (fun n x => u n x-v n x) :=
  (hu.add (hv.weight (Bounded.const μ (-1)))).congr fun _ _ => by ring

end Along

end Ordered.ScaleEvolution
end
