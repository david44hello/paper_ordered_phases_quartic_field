-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleAlong

/-! Bounded convergence in measure is closed under each polynomial operation used in the regular diagrams. -/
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
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {u v : ℕ → X → ℝ}

namespace Bounded

omit [IsFiniteMeasure ν] in
theorem congr (hu : Bounded ν u) (he : ∀ n x, u n x = v n x) : Bounded ν v :=
  (funext fun n => funext (he n) : u = v) ▸ hu

theorem add (hu : Bounded ν u) (hv : Bounded ν v) :
    Bounded ν (fun n x => u n x + v n x) := by
  obtain ⟨a,ha,hu,C,hC⟩ := hu
  obtain ⟨b,hb,hv,D,hD⟩ := hv
  exact ⟨_,ha.add hb,hu.add hv,C+D,fun n x => (abs_add_le _ _).trans (add_le_add (hC n x) (hD n x))⟩

theorem neg (hu : Bounded ν u) : Bounded ν (fun n x => -u n x) :=
  ((Bounded.const ν 0).sub hu).congr (fun _ _ => zero_sub _)

theorem pow (hu : Bounded ν u) (j : ℕ) : Bounded ν (fun n x => u n x ^ j) := by
  induction j with
  | zero => simpa using Bounded.const ν 1
  | succ j ih => simp only [pow_succ]; exact ih.mul hu

theorem div (hu : Bounded ν u) (c : ℝ) : Bounded ν (fun n x => u n x / c) :=
  (hu.mul (Bounded.const ν c⁻¹)).congr fun _ _ => (div_eq_mul_inv _ _).symm

theorem mean (hu : Bounded ν u) : Mean ν u := by
  obtain ⟨a,ha,h,C,hC⟩ := hu
  exact ⟨a,ha,(h.bounded_strong hC).two_one⟩

theorem prefix_bound {w : ℕ → ℕ → X → ℝ} (hw : ∀ j, Bounded ν (w j)) (l : ℕ) :
    Bounded ν (fun n x => Scale.prefixSum (fun j => w j n x) l) := by
  induction l with
  | zero => simpa [Scale.prefixSum] using Bounded.const ν 0
  | succ l ih => simp only [Scale.prefix_succ]; exact ih.add (hw _)

theorem slices {w : ℕ → ℕ → X → ℝ} (hw : ∀ j, Bounded ν (w j)) (k l : ℕ) :
    Bounded ν (fun n x => Scale.powerSlice k (fun j => w j n x) l) :=
  ((prefix_bound hw (l+1)).pow k).sub ((prefix_bound hw l).pow k)

end Bounded

omit [IsFiniteMeasure ν] in
theorem Mean.limit {u : ℕ → X → ℝ} (h : Mean ν u) :
    ∃ b, Tendsto (fun n => ∫ x, u n x ∂ν) atTop (𝓝 b) := by
  obtain ⟨a,_,ha⟩ := h
  exact ⟨_,tendsto_integral_of_L1' a (Eventually.of_forall fun n =>
    memLp_one_iff_integrable.mp (ha.mem n)) ha.norm⟩

end Along

end Ordered.ScaleEvolution
end
