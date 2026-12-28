-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsFrozen

/-! §§22–23. Path convergence with simultaneous subdivision and freezing. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings LineOperator

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}

namespace Flow

/-- Energy evaluated with the coefficient at s on the slice at t. -/
def sample (F : Flow S ν) (V : ℝ → Energy S) (s t : ℝ) :=
  F.density (fun _ => V s) t

/-- All regularity here is on the free law before any time integration. -/
structure Regular (F : Flow S ν) (V : ℝ → Energy S) where
  f : ℝ → ℝ → Lp ℝ 1 ν
  version : ∀ s t, ⇑(f s t) =ᵐ[ν] F.sample V s t
  continuous : Continuous (Function.uncurry f)
  tail : ∀ a b d : ℝ, 0 < d → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s ∈ Icc a b, ∀ t,
      eLpNorm (fun x => Real.exp (-d * F.sample V s t x)) p ν ≤ C

namespace Regular

variable {F : Flow S ν} {V : ℝ → Energy S} (G : F.Regular V) {a b : ℝ}

def profile : Profile ν (F.density V) where
  measurable := F.density_meas V
  f := fun t => G.f t t
  version t := G.version t t
  continuous := G.continuous.comp (continuous_id.prodMk continuous_id)
  tail a b h p hp ht := by
    obtain ⟨C,hC,hb⟩ := G.tail a b (b-a) (sub_pos.mpr h) p hp ht
    exact ⟨C,hC,fun t h => hb t h t⟩

def frozen (s : ℝ) : Profile ν (F.density (fun _ => V s)) where
  measurable := F.density_meas _
  f := G.f s
  version := G.version s
  continuous := G.continuous.comp (continuous_const.prodMk continuous_id)
  tail a b h p hp ht := by
    obtain ⟨C,hC,hb⟩ := G.tail s s (b-a) (sub_pos.mpr h) p hp ht
    exact ⟨C,hC,fun t _ => hb s ⟨le_rfl,le_rfl⟩ t⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem nested_ae (a b : ℝ) (m n : ℕ) :
    ⇑(nested G.f a b m n) =ᵐ[ν] nestedAction (F.sample V) a b m n := by
  let T := node a b m
  unfold nested
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  refine (eventuallyEq_sum (s := Finset.range (m+1)) (fun i _ =>
    (G.frozen (T i)).sum_ae (T i) (T (i+1)) n)).trans ?_
  exact ae_of_all _ fun x => by rw [Finset.sum_apply]; rfl

def approx (F : Flow S ν) (V : ℝ → Energy S) (a b : ℝ) (m n : ℕ) (x : Λ) :=
  Real.exp (-nestedAction (F.sample V) a b m n x)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem action_meas (F : Flow S ν) (V : ℝ → Energy S) (a b : ℝ) (m n : ℕ) :
    Measurable (nestedAction (F.sample V) a b m n) :=
  Finset.measurable_sum _ fun _ _ =>
    FreeIntervals.action_meas (F.density_meas _) _ _ _

omit [IsProbabilityMeasure μ] in
theorem inMeasure (h : a < b) (n : ℕ → ℕ) :
    TendstoInMeasure ν (fun m => approx F V a b m (n m)) atTop (G.profile.weight a b) :=
  exp_neg_tendsto (fun m => action_meas F V _ _ m _)
    ((tendstoInMeasure_of_tendsto_Lp (nested_limit G.continuous h n)).congr_left
      (fun m => G.nested_ae a b m (n m)))

include G in
omit [IsProbabilityMeasure μ] in
theorem uniform (h : a < b) (n : ℕ → ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) :
    UniformIntegrable (fun m => approx F V a b m (n m)) p ν := by
  have hq : p < p + 1 := ENNReal.lt_add_right ht one_ne_zero
  obtain ⟨C,hC,hb⟩ := G.tail a b (b-a) (sub_pos.mpr h) _ (hp.trans hq.le) (by finiteness)
  exact uniform_of_bound hp hq (by finiteness) hC
    (fun m => (action_meas F V a b m _).neg.exp.aestronglyMeasurable)
    (fun m => nested_bound h m (n m) (hp.trans hq.le) (fun _ => F.density_meas _) hb)

include G in
omit [IsProbabilityMeasure μ] in
theorem mem (h : a < b) (n : ℕ → ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) (m : ℕ) :
    MemLp (approx F V a b m (n m)) p ν :=
  (G.uniform h n hp ht).memLp (zero_lt_one.trans_le hp).ne' m

omit [IsProbabilityMeasure μ] in
theorem converge (h : a < b) (n : ℕ → ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) :
    Tendsto (fun m => eLpNorm (approx F V a b m (n m) - G.profile.weight a b) p ν)
      atTop (𝓝 0) :=
  tendsto_Lp_finite_of_tendstoInMeasure hp ht (G.uniform h n hp ht).aestronglyMeasurable
    (G.profile.mem_weight h hp ht) (G.uniform h n hp ht).unifIntegrable (G.inMeasure h n)

def path (h : a < b) (n : ℕ → ℕ) (m : ℕ) : Weight ν where
  W := approx F V a b m (n m)
  meas := (action_meas F V a b m _).neg.exp
  nonneg := ae_of_all _ fun _ => (Real.exp_pos _).le
  int := (G.mem h n le_rfl (by norm_num) m).integrable le_rfl

end Regular
end Flow

end Ordered.MeridianApprox.FreeIntervals
end
