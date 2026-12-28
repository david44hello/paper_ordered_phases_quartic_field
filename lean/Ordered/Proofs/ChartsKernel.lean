-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsRows
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Star.Real

/-!
# The half-time factorization in §16
Work with bounded
measurable positive-time kernels on the common finite measure space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Ordered.Charts

namespace Heat

variable {X : Type*} [MeasurableSpace X]

structure Kernel (X : Type*) [MeasurableSpace X] where
  val : X × X → ℝ
  meas : Measurable val
  bound : ℝ
  le : ∀ p, ‖val p‖ ≤ bound

namespace Kernel

variable (A B : Kernel X)

def diff : Kernel X where
  val p := A.val p - B.val p
  meas := A.meas.sub B.meas
  bound := A.bound + B.bound
  le p := (norm_sub_le ..).trans (add_le_add (A.le p) (B.le p))

def transpose : Kernel X where
  val p := A.val p.swap
  meas := A.meas.comp measurable_swap
  bound := A.bound
  le p := A.le p.swap

variable (μ : Measure X) [IsFiniteMeasure μ]

def mix : Kernel X where
  val p := ∫ z, A.val (p.1,z) * B.val (p.2,z) ∂μ
  meas := by
    have hm : Measurable (fun p : (X × X) × X => A.val (p.1.1,p.2) * B.val (p.1.2,p.2)) :=
      (A.meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (B.meas.comp (measurable_fst.snd.prodMk measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  bound := A.bound * B.bound * μ.real univ
  le p := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul (A.le _) (B.le _) (norm_nonneg _) ((norm_nonneg _).trans (A.le (p.1,z)))

def size := ∫ p, A.val p ^ 2 ∂μ.prod μ

theorem mem : MemLp A.val 2 (μ.prod μ) :=
  MemLp.of_bound A.meas.aestronglyMeasurable A.bound (ae_of_all _ A.le)

theorem sq_int : Integrable (fun p => A.val p ^ 2) (μ.prod μ) :=
  (A.mem μ).integrable_sq

theorem pair_int (x y : X) :
    Integrable (fun z => A.val (x,z) * B.val (y,z)) μ := by
  have ha : MemLp (fun z => A.val (x,z)) 2 μ :=
    MemLp.of_bound (A.meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      A.bound (ae_of_all _ fun z => A.le _)
  have hb : MemLp (fun z => B.val (y,z)) 2 μ :=
    MemLp.of_bound (B.meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      B.bound (ae_of_all _ fun z => B.le _)
  exact memLp_one_iff_integrable.mp (ha.mul hb)

theorem size_transpose : A.transpose.size μ = A.size μ :=
  integral_prod_swap (fun p => A.val p ^ 2)

/-- The half-time squared Hilbert-Schmidt norm equals the integrated
full-time diagonal by symmetry and the semigroup law. -/
theorem size_diag : A.size μ = ∫ x, (A.mix A μ).val (x,x) ∂μ := by
  unfold size
  rw [integral_prod _ (A.sq_int μ)]
  simp only [mix, sq]

/-- Operator norm ≤ δ, in the integral representation on L².
Only bounded test functions are needed. -/
def Small (δ : ℝ) : Prop :=
  ∀ v : X → ℝ, Measurable v → (∃ c, ∀ x, ‖v x‖ ≤ c) →
    (∫ x, (∫ z, A.val (x,z) * v z ∂μ)^2 ∂μ) ≤ δ ^ 2 * (∫ z, v z ^ 2 ∂μ)

variable {μ}

theorem size_mix {δ : ℝ} (h : A.Small μ δ) :
    (A.mix B μ).size μ ≤ δ ^ 2 * B.size μ := by
  unfold size
  rw [integral_prod_symm _ ((A.mix B μ).sq_int μ), integral_prod _ (B.sq_int μ),
    ← integral_const_mul]
  apply integral_mono ((A.mix B μ).sq_int μ).integral_prod_right
    ((B.sq_int μ).integral_prod_left.const_mul _)
  intro y
  exact h (fun z => B.val (y,z)) (B.meas.comp (measurable_const.prodMk measurable_id))
    ⟨B.bound, fun z => B.le _⟩

theorem double_diff (p : X × X) :
    ((A.mix A μ).diff (B.mix B μ)).val p =
      ((A.diff B).mix A μ).val p + ((A.diff B).mix B μ).transpose.val p := by
  rcases p with ⟨x,y⟩
  change (∫ z, A.val (x,z) * A.val (y,z) ∂μ) - (∫ z, B.val (x,z) * B.val (y,z) ∂μ) =
    (∫ z, (A.diff B).val (x,z) * A.val (y,z) ∂μ) +
    (∫ z, (A.diff B).val (y,z) * B.val (x,z) ∂μ)
  rw [← integral_sub (A.pair_int A μ x y) (B.pair_int B μ x y),
    ← integral_add ((A.diff B).pair_int A μ x y) ((A.diff B).pair_int B μ y x)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [diff]
  ring

theorem size_double {δ : ℝ} (h : (A.diff B).Small μ δ) :
    ((A.mix A μ).diff (B.mix B μ)).size μ ≤ 2 * δ ^ 2 * (A.size μ + B.size μ) := by
  let U := (A.diff B).mix A μ
  let V := ((A.diff B).mix B μ).transpose
  calc
    _ ≤ ∫ p, (2 * U.val p ^ 2 + 2 * V.val p ^ 2) ∂μ.prod μ := by
      apply integral_mono (((A.mix A μ).diff (B.mix B μ)).sq_int μ)
        (((U.sq_int μ).const_mul _).add ((V.sq_int μ).const_mul _))
      intro p
      dsimp only [Pi.add_apply]
      rw [double_diff A B p]
      change (U.val p + V.val p)^2 ≤ 2 * U.val p ^ 2 + 2 * V.val p ^ 2
      nlinarith [sq_nonneg (U.val p - V.val p)]
    _ = 2 * U.size μ + 2 * V.size μ := by
      rw [integral_add ((U.sq_int μ).const_mul _) ((V.sq_int μ).const_mul _),
        integral_const_mul, integral_const_mul]
      rfl
    _ ≤ _ := by
      unfold U V
      rw [size_transpose]
      linarith [(A.diff B).size_mix A h, (A.diff B).size_mix B h]

/-- Operator norm convergence at u/2 implies strong L² convergence at u
if the half-time squared norms are bounded. -/
theorem strong_double {K : ℕ → Kernel X} {T : Kernel X} {δ : ℕ → ℝ} {M : ℝ}
    (hs : ∀ n, ((K n).diff T).Small μ (δ n))
    (ht : Tendsto δ atTop (𝓝 0)) (hb : ∀ n, (K n).size μ ≤ M) :
    Strong (μ.prod μ) 2 (fun n => ((K n).mix (K n) μ).val) (T.mix T μ).val := by
  refine ⟨fun n => ((K n).mix (K n) μ).meas, fun n => ((K n).mix (K n) μ).mem μ,
    (T.mix T μ).mem μ, ?_⟩
  let D (n : ℕ) := ((K n).mix (K n) μ).diff (T.mix T μ)
  have hd : Tendsto (fun n => (D n).size μ) atTop (𝓝 0) := by
    have hu := ((ht.pow 2).const_mul 2).mul_const (M + T.size μ)
    norm_num at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => integral_nonneg (fun _ => sq_nonneg _)) ?_
    intro n
    exact ((K n).size_double T (hs n)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hb n) le_rfl) (by positivity))
  have h := (ENNReal.tendsto_ofReal hd.sqrt)
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change ENNReal.ofReal (Real.sqrt ((D n).size μ)) = eLpNorm (D n).val 2 (μ.prod μ)
  rw [(D n).mem μ |>.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num [size, Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]

end Kernel

end Heat

namespace Heat.Kernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Kernel representation on the ambient L² space, including the
zero extension on the orthogonal complement. -/
def Represents (A : Kernel X) (T : (X →₂[μ] ℝ) →L[ℝ] (X →₂[μ] ℝ)) :=
  ∀ (v : X → ℝ) (hv : MemLp v 2 μ),
    ⇑(T (hv.toLp v)) =ᵐ[μ] fun x => ∫ z, A.val (x,z) * v z ∂μ

omit [IsFiniteMeasure μ] in
theorem sq_norm (f : X →₂[μ] ℝ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp [sq]

theorem Represents.difference {A B : Kernel X} {T U : (X →₂[μ] ℝ) →L[ℝ] (X →₂[μ] ℝ)}
    (ha : A.Represents T) (hb : B.Represents U) :
    (A.diff B).Small μ ‖T - U‖ := by
  rintro v hv ⟨M,hM⟩
  have hm : MemLp v 2 μ := MemLp.of_bound hv.aestronglyMeasurable M (ae_of_all _ hM)
  let g := hm.toLp v
  have he : ⇑((T-U) g) =ᵐ[μ] fun x => ∫ z, (A.diff B).val (x,z) * v z ∂μ := by
    have hi (K : Kernel X) (x : X) : Integrable (fun z => K.val (x,z) * v z) μ := by
      have hk : MemLp (fun z => K.val (x,z)) 2 μ :=
        MemLp.of_bound (K.meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          K.bound (ae_of_all _ fun _ => K.le _)
      exact memLp_one_iff_integrable.mp (hk.mul hm)
    filter_upwards [Lp.coeFn_sub (T g) (U g), ha v hm, hb v hm] with x hx h₁ h₂
    change (T g - U g) x = _
    change (T g) x = _ at h₁
    change (U g) x = _ at h₂
    rw [hx, Pi.sub_apply, h₁, h₂, ← integral_sub (hi A x) (hi B x)]
    simp only [diff, sub_mul]
  have e₁ : (∫ x, (∫ z, (A.diff B).val (x,z) * v z ∂μ) ^ 2 ∂μ) = ‖(T-U) g‖ ^ 2 := by
    rw [sq_norm]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  have e₂ : (∫ x, v x ^ 2 ∂μ) = ‖g‖ ^ 2 := by
    rw [sq_norm]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [← hx]
  rw [e₁, e₂, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((T-U).le_opNorm g) _

theorem op_to_kernel {K : ℕ → Kernel X} {T : Kernel X}
    {A : ℕ → (X →₂[μ] ℝ) →L[ℝ] (X →₂[μ] ℝ)}
    {L : (X →₂[μ] ℝ) →L[ℝ] (X →₂[μ] ℝ)} {M : ℝ}
    (ha : ∀ n, (K n).Represents (A n)) (hl : T.Represents L)
    (ht : Tendsto A atTop (𝓝 L))
    (hb : ∀ n, (∫ x, ((K n).mix (K n) μ).val (x,x) ∂μ) ≤ M) :
    Strong (μ.prod μ) 2 (fun n => ((K n).mix (K n) μ).val) (T.mix T μ).val := by
  refine strong_double (M := M) (fun n => (ha n).difference hl) ?_ ?_
  · simpa using (ht.sub_const L).norm
  · intro n
    rw [size_diag]
    exact hb n

end Heat.Kernel

end Ordered.Charts
