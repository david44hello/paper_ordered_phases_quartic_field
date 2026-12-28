-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SewnPath

/-! Section 23. Construct the inserted operator directly from the
uninserted path measure. No conditional path probability is needed. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SewnPath
open SlabTransfer

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {σ : Measure Y} {i j : Y → X} {S : Op μ}

theorem norm_modulus (u : H μ) : ‖modulus u‖ = ‖u‖ := by
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [modulus_ae u] with x hx
  simp [hx]

namespace Interval
variable (h : Interval σ i j S)

include h in
theorem abs_matrix (u v : H μ) :
    (∫ y, ‖u (i y)‖ * ‖v (j y)‖ ∂σ) = ‖⟪modulus u, S (modulus v)⟫_ℂ‖ := by
  have he : ⟪modulus u, S (modulus v)⟫_ℂ =
      Complex.ofReal (∫ y, ‖u (i y)‖ * ‖v (j y)‖ ∂σ) := by
    rw [h.matrix, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [h.left.ae_eq_comp (modulus_ae u), h.right.ae_eq_comp (modulus_ae v)]
      with y h₁ h₂
    simp only [Function.comp_apply] at h₁ h₂
    rw [h₁, h₂, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

include h in
theorem abs_int (u v : H μ) :
    Integrable (fun y => ‖u (i y)‖ * ‖v (j y)‖) σ := by
  refine (h.integrable u v).norm.congr (ae_of_all _ fun y => ?_)
  simp only [norm_mul, Complex.norm_conj]

/-- A bounded insertion, with its essential bound recorded explicitly. -/
structure Test (σ : Measure Y) where
  F : Y → ℂ
  b : ℝ
  nonneg : 0 ≤ b
  meas : Measurable F
  bound : ∀ᵐ y ∂σ, ‖F y‖ ≤ b

variable (T : Test σ)

def expr (T : Test σ) (i j : Y → X) (u v : H μ) (y : Y) :=
  T.F y * (conj (u (i y)) * v (j y))

include h in
theorem expr_int (u v : H μ) : Integrable (expr T i j u v) σ := by
  refine ((h.abs_int u v).const_mul T.b).mono'
    (T.meas.aestronglyMeasurable.mul (h.integrable u v).aestronglyMeasurable) ?_
  filter_upwards [T.bound] with y hy
  rw [expr, norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right hy (mul_nonneg (norm_nonneg _) (norm_nonneg _))

include h in
theorem expr_bound (u v : H μ) :
    ‖∫ y, expr T i j u v y ∂σ‖ ≤ T.b * ‖S‖ * ‖u‖ * ‖v‖ := by
  have h₁ : ‖∫ y, expr T i j u v y ∂σ‖ ≤
      ∫ y, T.b * (‖u (i y)‖ * ‖v (j y)‖) ∂σ := by
    apply norm_integral_le_of_norm_le ((h.abs_int u v).const_mul T.b)
    filter_upwards [T.bound] with y hy
    rw [expr, norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hy (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [integral_const_mul, h.abs_matrix] at h₁
  refine h₁.trans ?_
  calc
    _ ≤ T.b * (‖modulus u‖ * (‖S‖ * ‖modulus v‖)) :=
      mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _))) T.nonneg
    _ = _ := by rw [norm_modulus,norm_modulus]; ring

def sesq (h : Interval σ i j S) (T : Test σ) : H μ →ₗ⋆[ℂ] H μ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u v => ∫ y, expr T i j u v y ∂σ)
    (by
      intro u w v
      rw [← integral_add (h.expr_int T u v) (h.expr_int T w v)]
      apply integral_congr_ae
      filter_upwards [h.left.ae_eq_comp (Lp.coeFn_add u w)] with y hy
      simp only [Function.comp_apply, Pi.add_apply] at hy
      simp only [expr, hy, map_add, add_mul, mul_add])
    (by
      intro c u v
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [h.left.ae_eq_comp (Lp.coeFn_smul c u)] with y hy
      simp only [Function.comp_apply, Pi.smul_apply] at hy
      simp only [expr, hy, smul_eq_mul, map_mul]
      ring)
    (by
      intro u v w
      rw [← integral_add (h.expr_int T u v) (h.expr_int T u w)]
      apply integral_congr_ae
      filter_upwards [h.right.ae_eq_comp (Lp.coeFn_add v w)] with y hy
      simp only [Function.comp_apply, Pi.add_apply] at hy
      simp only [expr, hy, mul_add])
    (by
      intro c u v
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [h.right.ae_eq_comp (Lp.coeFn_smul c v)] with y hy
      simp only [Function.comp_apply, Pi.smul_apply] at hy
      simp only [expr, hy, smul_eq_mul, RingHom.id_apply]
      ring)

/-- Riesz realization of the path insertion. -/
def operator (h : Interval σ i j S) (T : Test σ) : Op μ :=
  (InnerProductSpace.continuousLinearMapOfBilin
    ((h.sesq T).mkContinuous₂ (T.b * ‖S‖) (h.expr_bound T))).adjoint

theorem operator_matrix (u v : H μ) :
    ⟪u, h.operator T v⟫_ℂ = ∫ y, expr T i j u v y ∂σ := by
  rw [operator, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

/-- The constructed operator supplies the input for the pressure
insertion bound, with the actual path measure and endpoint maps. -/
def pathIntegral : Pressure.PathIntegral Y S (h.operator T) T.b where
  μ := σ
  l u y := u (i y)
  r v y := v (j y)
  absVec := modulus
  abs_norm := norm_modulus
  F := T.F
  nonneg := T.nonneg
  bounded := T.bound
  integrable u v := h.abs_int v u
  positive u v := h.abs_matrix v u
  inserted u v := h.operator_matrix T v u

theorem operator_bound : ‖h.operator T‖ ≤ T.b * ‖S‖ := by
  simpa using (h.pathIntegral T).dominated 1

open scoped Classical in
def event (σ : Measure Y) (E : Set Y) : Test σ :=
  if he : MeasurableSet E then
    ⟨E.indicator (fun _ => (1 : ℂ)),1,zero_le_one,measurable_const.indicator he,
      ae_of_all _ fun y => by by_cases hy : y ∈ E <;> simp [hy]⟩
  else
    ⟨fun _ => 0,0,le_rfl,measurable_const,ae_of_all _ fun _ => by simp⟩

/-- Insertion of the indicator of one measurable path event. -/
def insert (h : Interval σ i j S) (E : Set Y) : Op μ := h.operator (event σ E)

theorem insert_matrix {E : Set Y} (he : MeasurableSet E) (u v : H μ) :
    ⟪u, h.insert E v⟫_ℂ = ∫ y in E, conj (u (i y)) * v (j y) ∂σ := by
  rw [insert, operator_matrix, ← integral_indicator he]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  by_cases hy : y ∈ E <;> simp [expr,event,he,hy]

theorem insert_interval {E : Set Y} (he : MeasurableSet E) :
    Interval (σ.restrict E) i j (h.insert E) :=
  h.restrict (h.insert_matrix he)

theorem insert_univ : h.insert univ = S := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [h.insert_matrix MeasurableSet.univ, setIntegral_univ, h.matrix]

end Interval

section Product
variable {n : ℕ} {Z : Fin (n+1) → Type} [∀ l, MeasurableSpace (Z l)]
  {τ : ∀ l, Measure (Z l)} [∀ l, IsFiniteMeasure (τ l)]
  {a b : ∀ l, Z l → X} {U : Fin (n+1) → Op μ}

def operators (h : ∀ l, Interval (τ l) (a l) (b l) (U l)) (l : Fin (n+1)) :=
  (h l).insert

/-- Only the uninserted local path representations are required.
All operators for measurable events are supplied by Riesz representation. -/
theorem joint_of_intervals [IsProbabilityMeasure μ]
    {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {x : Ω → ∀ l, Z l} {A B : H μ} {K : Fin n → X × X → ℝ} {G : Fin n → Op μ}
    {m : ℝ} (h : ∀ l, Interval (τ l) (a l) (b l) (U l))
    (hg : ∀ l, Represents (K l) (G l)) (hA : Positive A) (hB : Positive B)
    (hm : 0 < m) (hx : Measurable x)
    (hQ : RectangleLaw Q x A B (operators h) G m) :
    Q.map x = density (Measure.pi τ) (fun y => weight a b A B K y / m) :=
  joint (U := operators h) (fun l _ he => (h l).insert_interval he) hg hA hB hm hx hQ

end Product
end Ordered.SewnPath
end
