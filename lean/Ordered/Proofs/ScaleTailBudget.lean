-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleTailCube
public import Ordered.Proofs.ScaleTailWeight

/-! Integrate the estimate for one row against the graph volumes. The heat kernel is stochastic and the diagonal has zero increment. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Real
namespace ResolventTail
variable {g : Model I} (b : TruePair.Block.Path g) {p : Heat g}
variable {s t u M : ℝ}

def smallRow (s : ℝ) (p : Heat g) (x : I → ℝ) (i : I) :=
  ∑ j, g.w j * (drop b p s i j * |x i - x j|)

def localCost (p : Heat g) (s : ℝ) (x : I → ℝ) (i : I) :=
  ∑ j, g.w j * (p.W s i j * (x i - x j)^128)

def part (p : Heat g) (s : ℝ) (i j : I) :=
  ∫ u in Ioc 0 s⁻¹, budget s u * p.H u i j

theorem part_int (p : Heat g) (hs : 0 < s) (i j : I) :
    IntegrableOn (fun u => budget s u * p.H u i j) (Ioc 0 s⁻¹) := by
  have hi := (integral_budget hs).1
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (inv_nonneg.mpr hs.le)] at hi
  exact (hi.mul_continuousOn (p.diff i j).continuous.continuousOn).1

theorem total (p : Heat g) (hs : 0 < s) (i : I) :
    ∑ j, g.w j * part p s i j = 508 := by
  unfold part
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => (part_int p hs i j).const_mul (g.w j))]
  refine Eq.trans ?_ (integral_budget hs).2
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  simp only [mul_left_comm (g.w _) (budget s u),← Finset.mul_sum]
  rw [show ∑ j, g.w j * p.H u i j = 1 from p.stochastic u hu.1.le i, mul_one]

theorem each (he : HeatEquation p) (h : b.Regular M) (hs : 1 ≤ s)
    {a : ℝ} (ha : 0 ≤ a) (x : I → ℝ) (i j : I) :
    drop b p s i j * |x i - x j| * a^127 ≤
      24*M^2 * (part p s i j * a^128 + p.W s i j * (x i-x j)^128) := by
  have hp := zero_lt_one.trans_le hs
  obtain ⟨hi,hv⟩ := integral_drop b he hs i j
  have hr := (p.integrable_rate i j hp).const_mul (s^(-(1:ℝ)/4))
  rw [← hv,part,Heat.W,← integral_const_mul,← integral_mul_const,← integral_mul_const,
    ← integral_mul_const,← integral_mul_const,← integral_add ((part_int p hp i j).mul_const _)
      (hr.mul_const _),← integral_const_mul]
  refine setIntegral_mono_on ((hi.mul_const _).mul_const _)
    ((((part_int p hp i j).mul_const _).add (hr.mul_const _)).const_mul _) measurableSet_Ioc ?_
  intro u hu
  have hn := p.nonneg u hu.1.le i j
  have hw := weight (x := x i - x j) ha hp hu.1
  have hr' : s^(-(1:ℝ)/4) * p.rate u i j * (x i-x j)^128 =
      s^(-(1:ℝ)/4) * (u^(-(5:ℝ)/4) * p.H u i j) * (x i-x j)^128 := by
    unfold Heat.rate
    split
    · subst j; simp
    · rfl
  rw [hr']
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (density_bound b he h hs hu i j).2 (abs_nonneg _))
    (by positivity : 0 ≤ a^127)).trans ?_
  convert! mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 24*M^2*p.H u i j) using 1 <;> ring

theorem test (he : HeatEquation p) (h : b.Regular M) (hs : 1 ≤ s)
    {a : ℝ} (ha : 0 ≤ a) (x : I → ℝ) (i : I) :
    smallRow b s p x i * a^127 ≤
      24*M^2 * (508*a^128 + localCost p s x i) := by
  have hp := zero_lt_one.trans_le hs
  unfold smallRow localCost
  rw [← total p hp i,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  convert! mul_le_mul_of_nonneg_left (each b he h hs ha x i j) (g.volume j).le using 1 <;> ring

end ResolventTail

end Ordered.ScaleEvolution
end
