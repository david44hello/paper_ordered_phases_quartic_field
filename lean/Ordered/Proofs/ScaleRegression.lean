-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleResolvent
public import Ordered.Proofs.ScaleGrid
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Independence.Integration

/-! The true marginal at scale q and the auxiliary noise on one
probability space. The noise estimate is an inequality to allow for
orthogonal projection onto the finite-dimensional test space. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace Ordered.ScaleMatching

variable {V Ω : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace Ω] {μ : Measure Ω} {q B : ℝ}

structure Regression (μ : Measure Ω) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q B : ℝ) where
  Φ : V →ₗ[ℝ] (Ω → ℝ)
  noise : V → Ω → ℝ
  fieldL2 : ∀ f, MemLp (Φ f) 2 μ
  noiseL2 : ∀ f, MemLp (noise f) 2 μ
  centered : ∀ f, (∫ ω, noise f ω ∂μ) = 0
  independent : ∀ f g, IndepFun (Φ f) (noise g) μ
  pairBound : ∀ f, (∫ ω, Φ f ω ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2
  variance : ∀ g, (∫ ω, noise g ω ^ 2 ∂μ) ≤ q * ‖g‖ ^ 2

namespace Regression
variable (z : Regression μ V q B)

def low (g : V) (ω : Ω) := z.Φ (q • g) ω + z.noise g ω

theorem error_bound (f g : V) :
    Integrable (fun ω => (z.Φ f ω - z.low g ω) ^ 2) μ ∧
    (∫ ω, (z.Φ f ω - z.low g ω) ^ 2 ∂μ) ≤ B * ‖f-q • g‖ ^ 2 + q * ‖g‖ ^ 2 := by
  let x := z.Φ (f-q • g)
  let y := z.noise g
  have hx : MemLp x 2 μ := z.fieldL2 _
  have hy : MemLp y 2 μ := z.noiseL2 _
  have he : (fun ω => z.Φ f ω - z.low g ω) = x - y := by
    funext ω
    simp only [low,x,y,map_sub,Pi.sub_apply]
    ring
  have hij : Integrable (fun ω => x ω * y ω) μ := hx.integrable_mul hy
  have hij0 : (∫ ω, x ω * y ω ∂μ) = 0 := by
    rw [(z.independent (f-q • g) g).integral_fun_mul_eq_mul_integral
      hx.aestronglyMeasurable hy.aestronglyMeasurable, z.centered, mul_zero]
  simp_rw [show ∀ ω, z.Φ f ω - z.low g ω = (x-y) ω from congrFun he]
  refine ⟨(hx.sub hy).integrable_sq,?_⟩
  have e (ω) : ((x-y) ω)^2 = x ω ^ 2 + y ω ^ 2 - 2 * (x ω * y ω) := by
    rw [Pi.sub_apply]; ring
  simp_rw [e]
  have hs : Integrable (fun ω => x ω ^ 2 + y ω ^ 2) μ := hx.integrable_sq.add hy.integrable_sq
  rw [integral_sub hs (hij.const_mul 2),
    integral_add hx.integrable_sq hy.integrable_sq,integral_const_mul,hij0,mul_zero,sub_zero]
  exact add_le_add (z.pairBound _) (z.variance _)

end Regression

theorem pi_sq {d : ℕ} (f g : Fin d → ℝ) :
    dist f g ^ 2 ≤ ∑ i, (f i - g i) ^ 2 := by
  have hp : 0 ≤ ∑ i, (f i - g i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [dist_eq_norm,← Real.le_sqrt (norm_nonneg _) hp,pi_norm_le_iff_of_nonneg
    (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) hp,Real.norm_eq_abs,sq_abs,Pi.sub_apply]
  exact Finset.single_le_sum (f := fun i => (f i - g i) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

variable {d : ℕ}

theorem list_cost (z : Regression μ V q B) (hq : 0 < q)
    (v : Fin d → HeatTest V) (j : ℕ) {f g : Ω → Fin d → ℝ} (hf : Measurable f)
    (hg : Measurable g)
    (read : ∀ i ω, f ω i = z.Φ ((v i).test j) ω)
    (smooth : ∀ i ω, g ω i = z.low (resolvent q ((v i).heat j)) ω) :
    Integrable (fun ω => dist (f ω) (g ω) ^ 2) μ ∧
    (∫ ω, dist (f ω) (g ω) ^ 2 ∂μ) ≤ ∑ i, (v i).cost B q j := by
  let D := fun (i : Fin d) ω => (f ω i - g ω i)^2
  have hD (i) : Integrable (D i) μ ∧ (∫ ω, D i ω ∂μ) ≤ (v i).cost B q j := by
    simp only [D,read,smooth,HeatTest.cost,varianceCost_eq B hq]
    exact z.error_bound _ _
  have hi := integrable_finsetSum Finset.univ (f := D) (fun i _ => (hD i).1)
  have hle (ω) : dist (f ω) (g ω)^2 ≤ ∑ i, D i ω := pi_sq _ _
  have hi' : Integrable (fun ω => dist (f ω) (g ω)^2) μ := by
    refine hi.mono' ((hf.dist hg).pow_const 2).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ω
  refine ⟨hi',(integral_mono hi' hi hle).trans ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hD i).1)]
  exact Finset.sum_le_sum fun i _ => (hD i).2

variable [CompleteSpace V]

def budget (B q : ℝ) (v : Fin d → HeatTest V) := (∑ i, (v i).upper B q) + 1/q

theorem budget_zero (B : ℝ) (v : Fin d → HeatTest V) :
    Tendsto (fun q => budget B q v) atTop (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ (fun i _ => (v i).remove B)
  simpa [budget] using h.add (tendsto_const_nhds.div_atTop
    (f := fun _ : ℝ => (1:ℝ)) (tendsto_id (α := ℝ)))

omit [CompleteSpace V] in
theorem within_budget (hq : 0 < q) (B : ℝ) (v : Fin d → HeatTest V) :
    ∀ᶠ j in atTop, (∑ i, (v i).cost B q j) ≤ budget B q v := by
  have h := tendsto_finsetSum Finset.univ (fun i _ => (v i).fixed_limit B hq)
  exact (h.eventually_le_const (lt_add_of_pos_right _ (one_div_pos.mpr hq)))

end Ordered.ScaleMatching
end
