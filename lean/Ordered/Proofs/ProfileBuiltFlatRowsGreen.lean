-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlatRowsLine
public import Ordered.Proofs.ProfileBuiltFlatRowsCells

/-! The Green function of any mass on the infinite cubic lattice is the Laplace integral of the walk. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built.Flat
open LineWalk

def box (ε s : ℝ) (z : Z) : ℝ := heat ε s (z 0) * heat ε s (z 1) * heat ε s (z 2)

/-- Laplace integrand and Green function of squared mass q. -/
def layer (q ε : ℝ) (z : Z) (s : ℝ) : ℝ := exp (-q*s) * box ε s z
def kernel (q ε : ℝ) (z : Z) : ℝ := ∫ s in Ioi (0:ℝ), layer q ε z s

variable {q ε s : ℝ}

theorem box_nonneg (he : 0 < ε) (hs : 0 ≤ s) (z : Z) : 0 ≤ box ε s z :=
  mul_nonneg (mul_nonneg (nonneg he hs _) (nonneg he hs _)) (nonneg he hs _)

theorem box_le (he : 0 < ε) (hs : 0 ≤ s) (z : Z) : box ε s z ≤ (ε⁻¹)^3 := by
  have h0 := fun d => nonneg he hs (z d)
  have h1 := fun d => heat_le_inv he hs (z d)
  have hi : 0 ≤ ε⁻¹ := (inv_pos.mpr he).le
  calc
    _ ≤ ε⁻¹*ε⁻¹*ε⁻¹ := mul_le_mul (mul_le_mul (h1 0) (h1 1) (h0 1) hi) (h1 2) (h0 2) (mul_nonneg hi hi)
    _ = _ := by ring

theorem box_sum (he : 0 < ε) (hs : 0 ≤ s) (S : Finset Z) : ∑ z ∈ S, box ε s z ≤ (ε⁻¹)^3 := by
  classical
  have h1 : S ⊆ Fintype.piFinset fun d : Fin 3 => S.image fun z => z d := by
    intro z hz
    exact Fintype.mem_piFinset.mpr fun d => Finset.mem_image_of_mem (fun z : Z => z d) hz
  calc
    _ ≤ ∑ z ∈ Fintype.piFinset fun d : Fin 3 => S.image fun z => z d, box ε s z :=
      Finset.sum_le_sum_of_subset_of_nonneg h1 fun z _ _ => box_nonneg he hs z
    _ = ∏ d : Fin 3, ∑ k ∈ S.image fun z => z d, heat ε s k := by
      rw [Finset.prod_univ_sum]
      exact Finset.sum_congr rfl fun z _ => by simp [box,Fin.prod_univ_three]
    _ ≤ ∏ _d : Fin 3, ε⁻¹ := Finset.prod_le_prod₀
      (fun d _ => Finset.sum_nonneg fun k _ => nonneg he hs k)
      (fun d _ => ((LineWalk.mass he hs).summable.sum_le_tsum _ fun k _ => nonneg he hs k).trans_eq
        (LineWalk.mass he hs).tsum_eq)
    _ = _ := by simp

theorem box_continuous (he : 0 < ε) (z : Z) : ContinuousOn (fun s => box ε s z) (Ici 0) :=
  ((heat_continuous he _).mul (heat_continuous he _)).mul (heat_continuous he _)

theorem layer_continuous (q : ℝ) (he : 0 < ε) (z : Z) : ContinuousOn (layer q ε z) (Ici 0) :=
  (by fun_prop : Continuous fun s => exp (-q*s)).continuousOn.mul (box_continuous he z)

theorem layer_measurable (q : ℝ) (he : 0 < ε) (z : Z) :
    AEStronglyMeasurable (layer q ε z) (volume.restrict (Ioi 0)) :=
  ((layer_continuous q he z).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi

theorem layer_integrable (hq : 0 < q) (he : 0 < ε) (z : Z) : IntegrableOn (layer q ε z) (Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 hq).mul_const ((ε⁻¹)^3)).mono' (layer_measurable q he z)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_))
  have hs' : (0:ℝ) ≤ s := (show (0:ℝ) < s from hs).le
  unfold layer
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (box_nonneg he hs' z))]
  exact mul_le_mul_of_nonneg_left (box_le he hs' z) (exp_pos _).le

theorem kernel_nonneg (q : ℝ) (he : 0 < ε) (z : Z) : 0 ≤ kernel q ε z :=
  setIntegral_nonneg measurableSet_Ioi fun s hs =>
    mul_nonneg (exp_pos _).le (box_nonneg he (show (0:ℝ) < s from hs).le z)

theorem kernel_summable (hq : 0 < q) (he : 0 < ε) : Summable (kernel q ε) := by
  refine summable_of_sum_le (c := ∫ s in Ioi (0:ℝ), exp (-q*s) * (ε⁻¹)^3) (kernel_nonneg q he)
    fun S => ?_
  unfold kernel
  rw [← integral_finsetSum S fun z _ => layer_integrable hq he z]
  refine setIntegral_mono_on (integrable_finsetSum S fun z _ => layer_integrable hq he z)
    ((exp_neg_integrableOn_Ioi 0 hq).mul_const _) measurableSet_Ioi fun s hs => ?_
  unfold layer
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (box_sum he (show (0:ℝ) < s from hs).le S) (exp_pos _).le

/-- The lattice operator applied to the integrand. -/
def moved (q ε : ℝ) (z : Z) (s : ℝ) : ℝ := q*layer q ε z s + (ε^2)⁻¹ * ∑ d : Fin 3,
  (2*layer q ε z s - layer q ε (z + Pi.single d 1) s - layer q ε (z - Pi.single d 1) s)

theorem layer_deriv (he : 0 < ε) (hs : 0 < s) (z : Z) :
    HasDerivAt (layer q ε z) (-moved q ε z s) s := by
  have h := fun d => heat_deriv he hs (z d)
  have h1 := ((hasDerivAt_id s).const_mul (-q)).exp.mul (((h 0).mul (h 1)).mul (h 2))
  refine h1.congr_deriv ?_
  simp only [moved,layer,box,diffusion,Fin.sum_univ_three,Pi.add_apply,Pi.sub_apply,Pi.single_apply]
  norm_num [Fin.ext_iff]
  ring

theorem moved_integrable (hq : 0 < q) (he : 0 < ε) (z : Z) : IntegrableOn (moved q ε z) (Ioi 0) :=
  ((layer_integrable hq he z).const_mul q).add ((integrable_finsetSum _ fun _ _ =>
    (((layer_integrable hq he z).const_mul 2).sub (layer_integrable hq he _)).sub
      (layer_integrable hq he _)).const_mul _)

theorem kernel_eq (q ε : ℝ) (z : Z) : ∫ s in Ioi (0:ℝ), layer q ε z s = kernel q ε z := rfl

theorem moved_term (hq : 0 < q) (he : 0 < ε) (z x y : Z) :
    IntegrableOn (fun s => 2*layer q ε z s - layer q ε x s - layer q ε y s) (Ioi 0) ∧
    ∫ s in Ioi (0:ℝ), (2*layer q ε z s - layer q ε x s - layer q ε y s) =
      2*kernel q ε z - kernel q ε x - kernel q ε y := by
  have hz := (layer_integrable hq he z).const_mul 2
  have hx := layer_integrable hq he x
  have hy := layer_integrable hq he y
  have e1 := integral_sub (f := fun s => 2*layer q ε z s - layer q ε x s)
    (g := layer q ε y) (hz.sub hx) hy
  have e2 := integral_sub (f := fun s => 2*layer q ε z s) (g := layer q ε x) hz hx
  exact ⟨(hz.sub hx).sub hy,by rw [e1,e2,integral_const_mul,kernel_eq,kernel_eq,kernel_eq]⟩

theorem moved_integral (hq : 0 < q) (he : 0 < ε) (z : Z) : ∫ s in Ioi (0:ℝ), moved q ε z s =
    q*kernel q ε z + (ε^2)⁻¹ * ∑ d : Fin 3,
      (2*kernel q ε z - kernel q ε (z + Pi.single d 1) - kernel q ε (z - Pi.single d 1)) := by
  let T (d : Fin 3) (s : ℝ) := 2*layer q ε z s - layer q ε (z + Pi.single d 1) s -
    layer q ε (z - Pi.single d 1) s
  have hT (d : Fin 3) := moved_term hq he z (z + Pi.single d 1) (z - Pi.single d 1)
  have h1 : IntegrableOn (fun s => (ε^2)⁻¹ * ∑ d, T d s) (Ioi 0) :=
    (integrable_finsetSum _ fun d _ => (hT d).1).const_mul _
  have e1 := integral_add (f := fun s => q*layer q ε z s) (g := fun s => (ε^2)⁻¹ * ∑ d, T d s)
    ((layer_integrable hq he z).const_mul q) h1
  have e2 : ∫ s in Ioi (0:ℝ), ∑ d, T d s = ∑ d : Fin 3,
      (2*kernel q ε z - kernel q ε (z + Pi.single d 1) - kernel q ε (z - Pi.single d 1)) := by
    rw [integral_finsetSum _ fun d _ => (hT d).1]
    exact Finset.sum_congr rfl fun d _ => (hT d).2
  rw [integral_const_mul,integral_const_mul,kernel_eq,e2] at e1
  exact e1

theorem layer_zero (he : 0 < ε) (z : Z) : layer q ε z 0 = if z = 0 then (ε⁻¹)^3 else 0 := by
  unfold layer box
  simp only [heat_zero he,mul_zero,exp_zero,one_mul]
  by_cases hz : z = 0
  · subst hz
    simp
    ring
  · rw [ite_eq_right hz]
    by_cases h0 : z 0 = 0
    · by_cases h1 : z 1 = 0
      · have h2 : z 2 ≠ 0 := by
          intro h2
          apply hz
          funext d
          fin_cases d
          · exact h0
          · exact h1
          · exact h2
        simp [h2]
      · simp [h1]
    · simp [h0]

theorem kernel_equation (hq : 0 < q) (he : 0 < ε) (z : Z) :
    q*kernel q ε z + (ε^2)⁻¹ * ∑ d : Fin 3,
      (2*kernel q ε z - kernel q ε (z + Pi.single d 1) - kernel q ε (z - Pi.single d 1)) =
      if z = 0 then (ε⁻¹)^3 else 0 := by
  have hl : Tendsto (layer q ε z) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => exp (-q*s) * (ε⁻¹)^3) atTop (𝓝 0) := by
      have h2 := tendsto_exp_atBot.comp
        ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr hq))
      have h3 := h2.mul_const ((ε⁻¹)^3)
      rw [zero_mul] at h3
      exact h3
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 0] with s hs
      exact mul_nonneg (exp_pos _).le (box_nonneg he hs z)
    · filter_upwards [eventually_ge_atTop 0] with s hs
      exact mul_le_mul_of_nonneg_left (box_le he hs z) (exp_pos _).le
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (layer_continuous q he z 0 self_mem_Ici)
    (fun s hs => layer_deriv he hs z) (moved_integrable hq he z).neg hl
  rw [integral_neg,moved_integral hq he,layer_zero he] at h
  linarith

theorem kernel_massive (hq : 0 < q) (he : 0 < ε) : IsMassive q ε (kernel q ε) where
  summable := kernel_summable hq he
  nonneg := kernel_nonneg q he
  equation z := by
    have h := kernel_equation hq he z
    have e1 : ε^(-2:ℤ) = (ε^2)⁻¹ := by rw [zpow_neg]; norm_cast
    have e2 : ε^(-3:ℤ) = (ε⁻¹)^3 := by rw [zpow_neg,inv_pow]; norm_cast
    rw [e1,e2]
    exact h

theorem moved_sum {w : Z → ℝ} (hw : Summable fun z => |w z|) (d : Fin 3) :
    HasSum (fun z : Z => |w (z + Pi.single d 1)| + |w (z - Pi.single d 1)|) (2*∑' z, |w z|) := by
  have h1 := (Equiv.addRight (Pi.single d 1 : Z)).hasSum_iff.mpr hw.hasSum
  have h2 := (Equiv.subRight (Pi.single d 1 : Z)).hasSum_iff.mpr hw.hasSum
  rw [two_mul]
  exact h1.add h2

theorem zero_of_sum {a : ℝ} (hq : 0 < q) {w : Z → ℝ} (hw : Summable fun z => |w z|)
    (hp : ∀ z, (q+6*a)*|w z| ≤ a*∑ d : Fin 3, (|w (z + Pi.single d 1)| + |w (z - Pi.single d 1)|))
    (z : Z) : w z = 0 := by
  have h := hasSum_le hp (hw.hasSum.mul_left (q+6*a))
    ((hasSum_sum fun (d : Fin 3) _ => moved_sum hw d).mul_left a)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  have h0 : ∑' z, |w z| ≤ 0 := by
    have h1 : q*∑' z, |w z| ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right h1 hq
  exact abs_nonpos_iff.mp ((hw.le_tsum z fun y _ => abs_nonneg _).trans h0)

theorem balance_abs {a w0 : ℝ} (hq : 0 < q) (ha : 0 < a) (u v : Fin 3 → ℝ)
    (h : q*w0 + a*∑ d, (2*w0 - u d - v d) = 0) :
    (q+6*a)*|w0| ≤ a*∑ d, (|u d| + |v d|) := by
  have h3 : (q+6*a)*w0 = a*∑ d, (u d + v d) := by
    simp only [Fin.sum_univ_three] at h ⊢
    linarith
  rw [← abs_of_pos (by positivity : 0 < q+6*a),← abs_mul,h3,abs_mul,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun d _ => abs_add_le _ _)) ha.le

/-- Summable solutions are unique. -/
theorem massive_unique (hq : 0 < q) (he : 0 < ε) {g : Z → ℝ} (h : IsMassive q ε g) :
    g = kernel q ε := by
  have hk := kernel_massive hq he
  have hw : Summable fun z => |g z - kernel q ε z| := (h.summable.sub hk.summable).abs
  funext z
  refine sub_eq_zero.mp (zero_of_sum (a := ε^(-2:ℤ)) (w := fun z => g z - kernel q ε z) hq hw (fun z => ?_) z)
  refine balance_abs hq (zpow_pos he (-2)) _ _ ?_
  have h4 := (h.equation z).trans (hk.equation z).symm
  simp only [Fin.sum_univ_three] at h4 ⊢
  linarith

end Ordered.Profile.Built.Flat
end
