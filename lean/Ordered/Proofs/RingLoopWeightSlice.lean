-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWeightGeneral

/-! Section 22. The interaction of one slice at a sharp longitude cutoff,
jointly measurable with the dilation, and its L² convergence to the
constructed potential, uniformly in the time parameter. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate Real
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude Pressure

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

/-- The slice interaction at the cutoff l and the dilation a. -/
def slice (C : Couplings R) (l : ℕ) (a : ℝ) (x : OU.State) : ℝ :=
  C.interaction a (quarticFull P l x) (cubeFull P l x) (squareFull P l x)

theorem slice_angular_continuous (k : ℤ) : Continuous (angular k) := by
  unfold angular
  split_ifs <;> fun_prop

theorem slice_field_continuous (l : ℕ) (x : OU.State) (i : Fin n) : Continuous (field P l x i) := by
  unfold field
  exact continuous_finsetSum _ fun c _ =>
    (continuous_const.mul (slice_angular_continuous c.1)).mul continuous_const

theorem integral_measurable {X : Type} [MeasurableSpace X] {f : X × ℝ → ℝ} (hf : Measurable f)
    {a c : ℝ} (h : a ≤ c) : Measurable (fun x => ∫ t in a..c, f (x,t)) := by
  simp only [intervalIntegral.integral_of_le h]
  exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a c))
    hf.stronglyMeasurable).measurable

theorem field_comp {X : Type} [MeasurableSpace X] {x : X → OU.State} {r : X → ℝ}
    (hx : Measurable x) (hr : Measurable r) (l : ℕ) (i : Fin n) :
    Measurable (fun p => field P l (x p) i (r p)) := by
  unfold field
  refine Finset.measurable_sum _ fun c _ => ?_
  exact (((slice_angular_continuous c.1).measurable.comp hr).const_mul _).mul
    ((measurable_pi_apply _).comp hx)

theorem field_measurable_at (l : ℕ) (i : Fin n) :
    Measurable (fun p : OU.State × ℝ => field P l p.1 i p.2) :=
  field_comp P measurable_fst measurable_snd l i

theorem two_pi_nonneg : (0:ℝ) ≤ 2*π := mul_nonneg zero_le_two Real.pi_pos.le

theorem ring_measurable (l : ℕ) (i : Fin n) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun x : OU.State => ∫ θ in (0:ℝ)..2*π, g (field P l x i θ)) :=
  integral_measurable (hg.comp (field_measurable_at P l i)) two_pi_nonneg

theorem wick₂_measurable (v : ℝ) : Measurable (wick₂ v) := by unfold wick₂; fun_prop
theorem wick₄_measurable (v : ℝ) : Measurable (wick₄ v) := by unfold wick₄; fun_prop

theorem quarticFull_measurable (l : ℕ) : Measurable (quarticFull P l) :=
  Finset.measurable_sum _ fun i _ => (ring_measurable P l i (wick₄_measurable _)).const_mul _
theorem cubeFull_measurable (l : ℕ) : Measurable (cubeFull P l) :=
  Finset.measurable_sum _ fun i _ => (ring_measurable P l i (wick₂_measurable _)).const_mul _
theorem squareFull_measurable (l : ℕ) : Measurable (squareFull P l) :=
  Finset.measurable_sum _ fun i _ => (ring_measurable P l i (wick₂_measurable _)).const_mul _

/-- The slice interaction along a measurable choice of dilations. -/
theorem slice_measurable (C : Couplings R) (l : ℕ) {s : ℝ → ℝ} (hs : Continuous s) :
    Measurable (fun p : ℝ × OU.State => slice P C l (Couplings.dilation R (s p.1)) p.2) := by
  have hd : Measurable (fun p : ℝ × OU.State => Couplings.dilation R (s p.1)) :=
    ((Couplings.continuous_dilation R).comp hs).measurable.comp measurable_fst
  have hq : Measurable (fun p : ℝ × OU.State => C.quadratic (Couplings.dilation R (s p.1))) :=
    ((C.continuous_quadratic.comp_continuous (Couplings.continuous_dilation R)
      (Couplings.dilation_mem R)).comp hs).measurable.comp measurable_fst
  have h₁ := (quarticFull_measurable P l).comp (measurable_snd : Measurable (Prod.snd : ℝ × OU.State → OU.State))
  have h₂ := (cubeFull_measurable P l).comp (measurable_snd : Measurable (Prod.snd : ℝ × OU.State → OU.State))
  have h₃ := (squareFull_measurable P l).comp (measurable_snd : Measurable (Prod.snd : ℝ × OU.State → OU.State))
  exact (((hd.const_mul _).mul h₁).add ((((hd.const_mul _).pow_const 2).const_mul _).mul h₂)).add
    (hq.mul h₃)

variable {P} {T : Transform P} {C : Couplings R}

section Energy
variable (Y : letI := rank_ne P.rings; C.Data T.S)

theorem potential_eq (t : ℝ) (x : OU.State) :
    letI := rank_ne P.rings
    potential (Y.V t) x = ∑ i, C.coefficients Y.M t i * potential (Y.corners i).energy x := by
  let := rank_ne P.rings
  exact Y.mixture.energy_eq t x

theorem potential_measurable {s : ℝ → ℝ} (hs : Continuous s) :
    letI := rank_ne P.rings
    Measurable (fun p : ℝ × OU.State => potential (Y.V (s p.1)) p.2) := by
  let := rank_ne P.rings
  simp only [potential_eq]
  exact Finset.measurable_sum _ fun i _ =>
    (((C.continuous_coeff Y.M i).comp hs).measurable.comp measurable_fst).mul
      ((measurable_potential (Y.corners i).energy).comp measurable_snd)

theorem coefficient_le (t : ℝ) (i : Fin 4) : |C.coefficients Y.M t i| ≤ 1 := by
  let := rank_ne P.rings
  have h := C.nn Y.pos Y.bound t
  rw [abs_of_nonneg (h i),← C.total Y.M t]
  exact Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)

/-- One bound for the slice potentials at all times. -/
theorem potential_bound : letI := rank_ne P.rings
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ t, eLpNorm (potential (Y.V t)) 2 OU.μ ≤ K := by
  let := rank_ne P.rings
  refine ⟨∑ i, eLpNorm (potential (Y.corners i).energy) 2 OU.μ,
    ENNReal.sum_ne_top.mpr fun i _ => (Y.corners i).square.eLpNorm_lt_top.ne,fun t => ?_⟩
  have he : potential (Y.V t) = ∑ i, C.coefficients Y.M t i • potential (Y.corners i).energy := by
    funext x
    rw [potential_eq Y t x,Finset.sum_apply]
    rfl
  rw [he]
  refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [eLpNorm_const_smul]
  refine mul_le_of_le_one_left zero_le ?_
  rw [← ofReal_norm,Real.norm_eq_abs]
  exact ENNReal.ofReal_le_one.mpr (coefficient_le Y t i)

/-- The sharp cutoffs converge uniformly in the time parameter. -/
theorem sharp_uniform (hY : Sharp P Y) {ε : ℝ≥0∞} (hε : 0 < ε) :
    letI := rank_ne P.rings
    ∀ᶠ l in atTop, ∀ t, eLpNorm (fun x => potential (Y.V t) x -
      slice P C l (Couplings.dilation R t) x) 2 OU.μ ≤ ε := by
  let := rank_ne P.rings
  let g (l : ℕ) (i : Fin 4) (x : OU.State) := potential (Y.corners i).energy x -
    C.vertex Y.M (quarticFull P l x) (cubeFull P l x) (squareFull P l x) i
  have hg (l : ℕ) (i : Fin 4) : Measurable (g l i) := by
    refine (measurable_potential (Y.corners i).energy).sub ?_
    have h₁ := quarticFull_measurable P l
    have h₂ := cubeFull_measurable P l
    have h₃ := squareFull_measurable P l
    fin_cases i <;> simp [Couplings.vertex] <;> fun_prop
  let N (l : ℕ) (r : Fin 4 → ℝ) := eLpNorm (∑ i, r i • g l i) 2 OU.μ
  have hm (l : ℕ) (r : Fin 4 → ℝ) : AEStronglyMeasurable (∑ i, r i • g l i) OU.μ :=
    by
    refine Finset.aestronglyMeasurable_sum _ fun i _ => ?_
    exact ((hg l i).const_smul (r i)).aestronglyMeasurable
  have he (l : ℕ) (t : ℝ) : N l (C.coefficients Y.M t) =
      eLpNorm (fun x => potential (Y.V t) x - slice P C l (Couplings.dilation R t) x) 2 OU.μ := by
    unfold N
    congr 1
    funext x
    rw [potential_eq Y t x,slice,← C.interpolate Y.pos,Finset.sum_apply,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _
  simp only [← he]
  refine uniform_seminorm (M := 1) (coefficient_le Y) (fun l x y => ?_) (fun l r x => ?_)
    (fun t => ?_) hε
  · unfold N
    have hs : (∑ i, (x+y) i • g l i) = (∑ i, x i • g l i) + ∑ i, y i • g l i := by
      simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    rw [hs]
    exact eLpNorm_add_le one_le_two
  · unfold N
    have hs : (∑ i, (r • x) i • g l i) = r • ∑ i, x i • g l i := by
      simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
    rw [hs,eLpNorm_const_smul]
  · simp only [he]
    exact hY t

end Energy

end Ordered.RingLoop
end
