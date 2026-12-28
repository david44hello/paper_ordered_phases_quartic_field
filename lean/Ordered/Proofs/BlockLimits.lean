-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Ordered.Proofs.Classification
public import Ordered.Proofs.Average
public import QuarticField.Statements

/-! From separated block identities to the two ordered phases.
Only one block needs a mean-square limit. A translation of that block
can move with the scale. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Topology

namespace Ordered

variable {P : State} {p : Parameters} {K : Specification} {lo hi : State}

/-- The mean-square error of a normalized smear. -/
def errorSq (P : State) (f : Test) (a : ℝ) :=
  ∫ X, (X f - a)^2 ∂P.toMeasure

theorem pair_error {f : Test} {a : ℝ} (hi : Invariant P)
    (hf : MemLp (fun X : Field => X f) 2 P.toMeasure)
    (ha : (∫ X, X f ∂P.toMeasure) = a) (z : Space) :
    |pair P f f z - a^2| ≤ errorSq P f a := by
  let X : Field → ℝ := fun x => x f
  let Y := X ∘ translateField z
  have hX : Measurable X := measurable_pi_apply _
  have hY : Measurable Y := hX.comp (measurable_translateField z)
  have law : P.toMeasure.map (translateField z) = P.toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map, hi]
  have transport (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ ω, g (Y ω) ∂P.toMeasure) = ∫ ω, g (X ω) ∂P.toMeasure := by
    have eq := integral_map (μ := P.toMeasure) (measurable_translateField z).aemeasurable
      (hg.comp hX).aestronglyMeasurable
    rw [law] at eq
    exact eq.symm
  have hX2 : MemLp X 2 P.toMeasure := hf
  have hY2 : MemLp Y 2 P.toMeasure := by
    have hm : MemLp X 2 (P.toMeasure.map (translateField z)) := by rwa [law]
    exact hm.comp_of_map (measurable_translateField z).aemeasurable
  have hx := hX2.integrable one_le_two
  have hy := hY2.integrable one_le_two
  have ex : (∫ ω, X ω ∂P.toMeasure) = a := ha
  have ey : (∫ ω, Y ω ∂P.toMeasure) = a := (transport id measurable_id).trans ex
  have hxy : Integrable (fun ω => X ω * Y ω) P.toMeasure := hX2.integrable_mul hY2
  have hxc : MemLp (fun ω => X ω - a) 2 P.toMeasure := hX2.sub (memLp_const a)
  have hyc : MemLp (fun ω => Y ω - a) 2 P.toMeasure := hY2.sub (memLp_const a)
  have eq : pair P f f z - a^2 =
      ∫ ω, (X ω - a)*(Y ω - a) ∂P.toMeasure := by
    change (∫ ω, X ω * Y ω ∂P.toMeasure) - a^2 = _
    simp_rw [show ∀ x y : ℝ, (x-a)*(y-a) = x*y-a*x-a*y+a^2 from fun x y => by ring]
    have h1 : Integrable (fun ω => X ω * Y ω - a * X ω) P.toMeasure :=
      hxy.sub (hx.const_mul a)
    have h2 : Integrable (fun ω => X ω * Y ω - a * X ω - a * Y ω) P.toMeasure :=
      h1.sub (hy.const_mul a)
    rw [integral_add h2 (integrable_const _),
      integral_sub h1 (hy.const_mul a),
      integral_sub hxy (hx.const_mul a), integral_const_mul, integral_const_mul, ex, ey]
    simp
    ring
  rw [eq]
  have hxx := hxc.integrable_sq
  have hyy := hyc.integrable_sq
  have hbound := integral_mono (hxc.integrable_mul hyc).abs
    ((hxx.add hyy).div_const 2) (fun ω => by
      change |(X ω - a)*(Y ω - a)| ≤ ((X ω - a)^2 + (Y ω - a)^2) / 2
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (X ω - a + (Y ω - a))],
        by nlinarith [sq_nonneg (X ω - a - (Y ω - a))]⟩)
  simp only [Pi.add_apply] at hbound
  rw [integral_div, integral_add hxx hyy,
    transport (fun u => (u-a)^2) (by fun_prop)] at hbound
  refine (abs_integral_le_integral_abs).trans (hbound.trans ?_)
  change (errorSq P f a + errorSq P f a) / 2 ≤ errorSq P f a
  linarith

/-- A block test with mass b and its moving partner. The displacement and
weight profile do not enter the estimate. -/
def BlockLimit (P : State) (f : ℕ → Test) (a : ℝ) : Prop :=
  (∀ n, MemLp (fun X : Field => X (f n)) 2 P.toMeasure) ∧
    Tendsto (fun n => errorSq P (f n) a) atTop (𝓝 0)

theorem pair_limit {f : ℕ → Test} {m b : ℝ} (hi : Invariant P)
    (hm : HasMean P m) (hf : ∀ n, (∫ x, f n x) = b) (hl : BlockLimit P f (m*b))
    (z : ℕ → Space) :
    Tendsto (fun n => pair P (f n) (f n) (z n)) atTop (𝓝 ((m*b)^2)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hl.2
  rw [Real.dist_eq]
  exact pair_error hi (hl.1 n) (by rw [(hm (f n)).2, hf]) _

theorem square_from_blocks {f : ℕ → Test} {z : ℕ → Space} {m a b : ℝ}
    (hb : 0 < b) (hf : ∀ n, (∫ x, f n x) = b)
    (hinv : Invariant P) (hh : Invariant hi) (hm : HasMean P m) (ha : HasMean hi a)
    (hp : BlockLimit P f (m*b)) (hq : BlockLimit hi f (a*b))
    (he : ∀ n, pair P (f n) (f n) (z n) = pair hi (f n) (f n) (z n)) :
    m^2 = a^2 := by
  have eq := tendsto_nhds_unique ((pair_limit hinv hm hf hp z).congr' (Eventually.of_forall he))
    (pair_limit hh ha hf hq z)
  rw [mul_pow, mul_pow] at eq
  exact mul_right_cancel₀ (pow_ne_zero 2 hb.ne') eq

end Ordered
end
