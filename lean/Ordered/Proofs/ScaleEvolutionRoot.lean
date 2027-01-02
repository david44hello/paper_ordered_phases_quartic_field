-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionModel

/-! A square root of the low law at 2a. Apply this operator to ordinary
Brownian motion at 2a. Its kernel square is the mixed resolvent C_{2a} C. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open TruePair TruePair.Block ProbabilityTheory
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

namespace Modes

variable (M : Modes (I → ℝ) I) {a : ℝ}

def rootCoeff (a : ℝ) (k : I) := Real.sqrt (M.r (2*a) k * M.r 0 k)
def root (a : ℝ) (i j : I) := ∑ k, M.rootCoeff a k * M.b k i * M.b k j

omit [Fintype I] in
lemma root_sq (ha : 0 ≤ a) (k : I) :
    M.rootCoeff a k ^ 2 = M.r (2*a) k * M.r 0 k :=
  Real.sq_sqrt (mul_nonneg (M.r_pos (by positivity) k).le (M.r_pos le_rfl k).le)

omit [Fintype I] in
lemma root_scaled (ha : 0 ≤ a) (k : I) :
    M.rootCoeff a k ^ 2 * (2*a) = M.r 0 k - M.r (2*a) k := by
  have hp := M.pos k
  have ht : 0 < M.mass k + 2*a := by positivity
  rw [M.root_sq ha]
  simp only [r, add_zero]
  field_simp
  ring

lemma root_sym (a : ℝ) (i j : I) : M.root a i j = M.root a j i :=
  Finset.sum_congr rfl fun _ _ => by ring

lemma root_row (a : ℝ) (i : I) :
    M.root a i = M.synth (fun k => M.rootCoeff a k * M.b k i) := by
  funext j
  change _ = (∑ k, (M.rootCoeff a k * M.b k i) • M.b k) j
  simp [root,Finset.sum_apply]

variable {M} {w : I → ℝ}

lemma smear_root (ho : M.Orthonormal w) (a : ℝ) (i k : I) :
    smear w (M.root a i) (M.b k) = M.rootCoeff a k * M.b k i := by
  rw [M.root_row,← M.project ho (fun l => M.rootCoeff a l * M.b l i) k]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma root_comp (ho : M.Orthonormal w) (ha : 0 ≤ a) :
    TruePair.comp w (M.root a) (M.root a) = TruePair.comp w (M.kernel (2*a)) (M.kernel 0) := by
  funext i j
  have he : TruePair.comp w (M.root a) (M.root a) i j = smear w (M.root a i) (M.root a j) :=
    Finset.sum_congr rfl fun k _ => by rw [M.root_sym a k j]
  rw [he,M.root_row a j,M.smear_synth,kernel_comp ho]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smear_root ho,← M.root_sq ha]
  ring

lemma root_act {g : TruePair.Model I} (ho : M.Orthonormal g.w) (a : ℝ) (y : I → ℝ) :
    TruePair.Block.act g (M.root a) (M.synth y) =
      M.synth (fun k => M.rootCoeff a k * y k) := by
  funext i
  change smear g.w (M.root a i) (M.synth y) = (∑ k, (M.rootCoeff a k * y k) • M.b k) i
  rw [M.smear_synth, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smear_root ho, Pi.smul_apply,smul_eq_mul]
  ring

end Modes

namespace Motion

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ → Ω → I → ℝ} {M : Modes (I → ℝ) I} {g : TruePair.Model I} {a : ℝ}
  (h : Motion W μ)
include h

theorem root_law (ho : M.Orthonormal g.w) (ha : 0 ≤ a) :
    μ.map (fun x => TruePair.Block.act g (M.root a) (M.synth (W (2*a) x))) = M.low (2*a) := by
  let L : (I → ℝ) →L[ℝ] (I → ℝ) := LinearMap.toContinuousLinearMap {
    toFun := fun y k => M.rootCoeff a k * y k
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intros; ext; simp; ring
  }
  let X := fun x => L (W (2*a) x)
  have ht : 0 ≤ 2*a := by positivity
  have hg : HasGaussianLaw X μ := (h.normal ht).map_fun L
  have hz : (∫ x, X x ∂μ) = 0 := by
    unfold X
    rw [L.integral_comp_comm (h.normal ht).integrable,h.mean _ ht,map_zero]
  have hc (i j) : (∫ x, X x i * X x j ∂μ) = (M.r 0 i - M.r (2*a) i) * e i j := by
    have he (x) : X x i * X x j = (M.rootCoeff a i * M.rootCoeff a j) *
        (W (2*a) x i * W (2*a) x j) := by
      change M.rootCoeff a i * _ * (M.rootCoeff a j * _) = _
      ring
    simp_rw [he]
    rw [integral_const_mul, h.second _ ht _ le_rfl]
    by_cases hij : i = j
    · subst j
      rw [← pow_two,← mul_assoc,M.root_scaled ha]
    · simp [e,Ne.symm hij]
  simp_rw [Modes.root_act ho]
  rw [Modes.low,Modes.normal,← diagonal_law hg hz _ hc,
    Measure.map_map M.synth.continuous.measurable
      (show Measurable X from L.continuous.measurable.comp (h.meas _))]
  rfl

end Motion

namespace RootEstimate
variable {g : TruePair.Model I} {b : TruePair.Block.Path g} {p : TruePair.Block.Heat g}
    {s a u C : ℝ}

/-- Mixed trace row using the existing displacement and resolvent bounds. -/
lemma mixed (h : b.Regular C) (e : HeatEquation p) (hs : 1 ≤ s) (hu : u ∈ Ioc 0 1)
    (i : I) : TruePair.comp g.w (TruePair.Block.diff g.w (p.H u) (b.C s)) g.C i i ≤
      3 * C * Real.sqrt u := by
  have hr : 1 ≤ u⁻¹ := by simpa using (one_le_inv₀ hu.1).mpr hu.2
  have he := (TruePair.Block.Path.small_time (a := 1) le_rfl (u := u)
    (by simpa using hu)).2
  let f := TruePair.Block.diff g.w (p.H u) (b.C s) i
  have hpt (k : I) : g.w k * f k * g.C k i ≤
      g.w k * b.C u⁻¹ i k * g.C k i + C * Real.sqrt u⁻¹ * (g.w k * |f k|) := by
    have hf : f k ≤ g.C k i := by
      rw [g.symmetric k i]
      exact (sub_le_self _ (Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (g.volume j).le (p.nonneg _ hu.1.le i j))
          (b.cpos hs j k))).trans (b.c_le hs i k)
    have hk := mul_le_mul_of_nonneg_right hf (b.cpos hr i k)
    have hj : f k * (g.C k i - b.C u⁻¹ i k) ≤ |f k| * (C * Real.sqrt u⁻¹) := by
      rw [g.symmetric k i]
      exact mul_le_mul (le_abs_self _) (h.change _ hr i k) (sub_nonneg.mpr (b.c_le hr i k))
        (abs_nonneg _)
    have hw := g.volume k
    linear_combination g.w k * hk + g.w k * hj
  have hk : TruePair.comp g.w (b.C u⁻¹) g.C i i ≤ C * Real.sqrt u := by
    have hh := (b.mixed_id hr i i).le.trans (h.change _ hr i i)
    rw [inv_mul_le_iff₀ hu.1] at hh
    exact hh.trans_eq (by rw [← he]; ring)
  refine (Finset.sum_le_sum fun k _ => hpt k).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact (add_le_add hk (mul_le_mul_of_nonneg_left (b.displacement e hs hu.1 i)
    (mul_nonneg h.nonneg (Real.sqrt_nonneg _)))).trans_eq (by linear_combination 2 * C * he)

variable {M : Modes (I → ℝ) I} {V : ℝ}

lemma rows (h : b.Regular C) (e : HeatEquation p) (ho : M.Orthonormal g.w)
    (hC : M.kernel 0 = g.C) (hb : b.C = M.kernel)
    (hv : ∑ i, g.w i ≤ V) (ha : 1 ≤ a) :
    NoiseRows p a (2*C) (12*V*C) (M.root a) := by
  have ha' := zero_lt_one.trans_le ha
  have hs : 1 ≤ 2*a := by linarith
  have hp := h.nonneg
  have hid : TruePair.comp g.w (M.root a) (M.root a) =
      TruePair.comp g.w (b.C (2*a)) g.C := by rw [Modes.root_comp ho ha'.le,hC,hb]
  constructor
  · intro i
    have hrow : TruePair.square g.w (M.root a i) =
        TruePair.comp g.w (M.root a) (M.root a) i i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [M.root_sym a j i,pow_two,mul_assoc]
    rw [Block.variance,hrow,hid,b.mixed_id hs]
    refine (h.change _ hs i i).trans ?_
    have hh : Real.sqrt (2*a) ≤ 2*Real.sqrt a := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right (by norm_num [Real.sqrt_le_iff]) (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left hh hp).trans_eq (by ring)
  · intro u hu
    have hu' : u ∈ Ioc 0 1 := ⟨hu.1,hu.2.trans (inv_le_one_of_one_le₀ ha)⟩
    have hrow (i) :
        (∑ k, g.w k * (M.root a i k *
          TruePair.Block.diff g.w (p.H u) (M.root a) i k)) ≤ 3*C*Real.sqrt u := by
      have ht : TruePair.Block.diff g.w (p.H u)
          (TruePair.comp g.w (M.root a) (M.root a)) i i =
          TruePair.comp g.w (TruePair.Block.diff g.w (p.H u) (b.C (2*a))) g.C i i := by
        rw [hid,TruePair.Block.diff,← Block.assoc]
        simp only [TruePair.comp,TruePair.Block.diff,sub_mul,mul_sub,Finset.sum_sub_distrib]
      rw [diff_comp] at ht
      refine le_trans (le_of_eq ?_) (mixed h e hs hu' i)
      rw [← ht]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [M.root_sym a k i]
      ring
    refine (variance_trace_le ha'.le (p.sym _ hu.1.le) (p.stochastic _ hu.1.le)
      hv (by positivity) hrow).trans_eq ?_
    linear_combination -12 * V * C * Real.sqrt u * Real.sq_sqrt ha'.le

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ → Ω → I → ℝ}

lemma terminal (motion : Motion W μ) (ho : M.Orthonormal g.w)
    {P D : ℝ} (hp : 0 ≤ P) (hv : ∑ i, g.w i ≤ V)
    (ha : 0 < a) (hr : NoiseRows p a P D (M.root a)) :
    (∫ y, p.cost a y ∂M.low (2*a)) ≤ noiseConst P D V * a^32 := by
  have hX := motion.graph_normal ho ha.le
  have hi (f : (I → ℝ) →ₗ[ℝ] ℝ) :
      Integrable (fun x => f (M.synth (W (2*a) x))^128) μ := by
    let L := f.toContinuousLinearMap.comp M.synth
    have := (motion.normal (show 0 ≤ 2*a by positivity)).isGaussian_map
    have hpow := ((Test.linear L).pow 128).integrable (μ.map (W (2*a)))
    exact hpow.comp_measurable (motion.meas _)
  have hm : Measurable (fun x => TruePair.Block.act g (M.root a) (M.synth (W (2*a) x))) :=
    (mat g (M.root a)).continuous_of_finiteDimensional.measurable.comp hX.meas
  have hc : Measurable (p.cost a) := by
    unfold TruePair.Block.Heat.cost
    exact (continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((coord_cont i).pow _)).measurable
  rw [← motion.root_law ho ha.le,integral_map hm.aemeasurable hc.aestronglyMeasurable]
  exact hr.terminal ha hp hv hX hi

end RootEstimate
end Ordered.ScaleEvolution
end
