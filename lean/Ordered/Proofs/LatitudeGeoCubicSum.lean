-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicYukawa
public import Ordered.Proofs.Singular.ShellIntegrals
public import Mathlib.MeasureTheory.Function.Floor

/-! Lattice sums as integrals over exact cubes, and the limit of the lattice cube outside a ball. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Set
open scoped Topology
namespace Ordered.CubicWindow
open Charts

abbrev Pt := EuclideanSpace ℝ (Fin 3)
variable {h r : ℝ}

def pt (h : ℝ) (z : Lattice) : Pt := WithLp.toLp 2 fun k => h * z k

theorem pt_apply (h : ℝ) (z : Lattice) (k : Fin 3) : pt h z k = h * z k := rfl

theorem norm_sum (x : Pt) : ‖x‖^2 = ∑ k, x k^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

theorem gap_norm (h : ℝ) (y : Pt) (z : Lattice) : gap h (fun k => y k) z = ‖pt h z - y‖^2 := by
  rw [norm_sum]
  rfl

theorem gap_origin (h : ℝ) (z : Lattice) : gap h 0 z = ‖pt h z‖^2 := by
  rw [norm_sum]
  simp [gap,pt_apply]

theorem norm_abs (x : Pt) : ‖x‖ ≤ ∑ k, |x k| := by
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [norm_sum,Fin.sum_univ_three,Fin.sum_univ_three]
  nlinarith [sq_abs (x 0),sq_abs (x 1),sq_abs (x 2),abs_nonneg (x 0),abs_nonneg (x 1),abs_nonneg (x 2),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)),
    mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]

/-- First order bound with a displacement of the argument by a few spacings. -/
theorem E_near (hh : 0 < h) {a : ℝ} (ha : 0 ≤ a) (z : Lattice) (y : Pt)
    (hy : ∀ k, |h * z k - y k| ≤ a*h) : E h z * ‖y‖ ≤ 34992*(1+a) := by
  have hE := E_nn hh z
  have hk (k : Fin 3) : E h z * |y k| ≤ 11664*(1+a) := by
    have h1 : |y k| ≤ |h * z k| + a*h := by
      have := abs_sub_abs_le_abs_sub (y k) (h * z k)
      rw [abs_sub_comm] at this
      linarith [hy k]
    by_cases hz : z k = 0
    · rw [hz] at h1
      simp only [Int.cast_zero,mul_zero,abs_zero,zero_add] at h1
      calc
        _ ≤ 11664/h*(a*h) := mul_le_mul (E_mesh hh z) h1 (abs_nonneg _) (by positivity)
        _ = 11664*a := by field_simp
        _ ≤ _ := by linarith
    · have hp : 0 < |h * z k| := abs_pos.mpr (mul_ne_zero hh.ne' (by exact_mod_cast hz))
      have h2 : h ≤ |h * z k| := by
        rw [abs_mul,abs_of_pos hh]
        have : (1:ℝ) ≤ |(z k:ℝ)| := by exact_mod_cast Int.one_le_abs hz
        nlinarith
      have h3 : |y k| ≤ (1+a)*|h * z k| := by nlinarith
      calc
        _ ≤ 11664/|h * z k| * ((1+a)*|h * z k|) :=
          mul_le_mul (E_coord hh z k hz) h3 (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
  calc
    _ ≤ E h z * ∑ k, |y k| := mul_le_mul_of_nonneg_left (norm_abs y) hE
    _ = ∑ k, E h z * |y k| := Finset.mul_sum _ _ _
    _ ≤ ∑ _k : Fin 3, 11664*(1+a) := Finset.sum_le_sum fun k _ => hk k
    _ = _ := by simp; ring

theorem E_near_sq (hh : 0 < h) (h1 : h ≤ 1) {a : ℝ} (ha : 0 ≤ a) (z : Lattice) (y : Pt)
    (hy : ∀ k, |h * z k - y k| ≤ a*h) : E h z * ‖y‖^2 ≤ 3*((1+a)^2*(decay+11664)) := by
  have hE := E_nn hh z
  have hd := decay_nn
  have hk (k : Fin 3) : E h z * y k^2 ≤ (1+a)^2*(decay+11664) := by
    have h2 : |y k| ≤ |h * z k| + a*h := by
      have := abs_sub_abs_le_abs_sub (y k) (h * z k)
      rw [abs_sub_comm] at this
      linarith [hy k]
    by_cases hz : z k = 0
    · rw [hz] at h2
      simp only [Int.cast_zero,mul_zero,abs_zero,zero_add] at h2
      have h3 : y k^2 ≤ (a*h)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      calc
        _ ≤ 11664/h*(a*h)^2 := mul_le_mul (E_mesh hh z) h3 (sq_nonneg _) (by positivity)
        _ = a^2*11664*h := by field_simp
        _ ≤ a^2*11664*1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (1+a)) hd]
    · have h2' : h ≤ |h * z k| := by
        rw [abs_mul,abs_of_pos hh]
        have : (1:ℝ) ≤ |(z k:ℝ)| := by exact_mod_cast Int.one_le_abs hz
        nlinarith
      have h3 : |y k| ≤ (1+a)*|h * z k| := by nlinarith
      have h4 : y k^2 ≤ (1+a)^2*(h * z k)^2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h3 2
        rwa [sq_abs,mul_pow,sq_abs] at this
      have h5 : (h * z k)^2 * E h z ≤ decay := by
        refine (mul_le_mul_of_nonneg_right ?_ hE).trans (E_square hh z)
        simpa using coord_le h 0 z k
      calc
        _ ≤ E h z*((1+a)^2*(h * z k)^2) := mul_le_mul_of_nonneg_left h4 hE
        _ = (1+a)^2*((h * z k)^2 * E h z) := by ring
        _ ≤ (1+a)^2*(decay+11664) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [norm_sum,Finset.mul_sum]
  refine (Finset.sum_le_sum fun k _ => hk k).trans_eq ?_
  simp

/-! Exact cubes. -/

def cell (h : ℝ) (x : Pt) : Lattice := fun k => ⌊x k/h+1/2⌋

theorem cell_near (hh : 0 < h) (x : Pt) (k : Fin 3) : |h * cell h x k - x k| ≤ 1/2*h := by
  have h1 := Int.floor_le (x k/h+1/2)
  have h2 := Int.lt_floor_add_one (x k/h+1/2)
  have h3 : h*(x k/h) = x k := by field_simp
  have h4 := mul_le_mul_of_nonneg_left h1 hh.le
  have h5 := mul_lt_mul_of_pos_left h2 hh
  rw [abs_le]
  change -(1/2*h) ≤ h*(⌊x k/h+1/2⌋:ℝ) - x k ∧ h*(⌊x k/h+1/2⌋:ℝ) - x k ≤ 1/2*h
  constructor <;> nlinarith

theorem cell_dist (hh : 0 < h) (x : Pt) : ‖pt h (cell h x) - x‖ ≤ h := by
  apply le_of_sq_le_sq _ hh.le
  rw [norm_sum]
  have (k : Fin 3) : (pt h (cell h x) - x) k^2 ≤ h^2/4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (cell_near hh x k) 2
    rw [sq_abs] at h1
    change (h * cell h x k - x k)^2 ≤ _
    linarith
  refine (Finset.sum_le_sum fun k _ => this k).trans ?_
  simp
  nlinarith [sq_nonneg h]

theorem cell_meas (h : ℝ) : Measurable (cell h) := by
  refine measurable_pi_iff.mpr fun k => Int.measurable_floor.comp ?_
  have : Measurable fun x : Pt => x k := (EuclideanSpace.proj k : Pt →L[ℝ] ℝ).continuous.measurable
  exact (this.div_const h).add_const _

theorem cell_volume (hh : 0 < h) (z : Lattice) : volume.real {x : Pt | cell h x = z} = h^3 := by
  have he : {x : Pt | cell h x = z} = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
      Set.pi univ fun k => Ico (h * z k - h/2) (h * z k + h/2) := by
    ext x
    simp only [mem_setOf_eq,Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_imp_iff,funext_iff,cell,
      Int.floor_eq_iff,Set.mem_Ico]
    refine forall_congr' fun k => and_congr ?_ ?_
    · rw [← sub_le_iff_le_add,le_div_iff₀ hh]
      constructor <;> intro h1 <;> linarith
    · rw [← lt_sub_iff_add_lt,div_lt_iff₀ hh]
      constructor <;> intro h1 <;> linarith
  rw [he,measureReal_def,(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,volume_pi_pi]
  simp only [Real.volume_Ico]
  rw [Finset.prod_congr rfl fun k _ => by
    rw [show h * (z k:ℝ) + h/2 - (h * z k - h/2) = h by ring]]
  simp [hh.le]

theorem sum_cells (hh : 0 < h) {F : Lattice → ℝ} (hF : Integrable fun x : Pt => F (cell h x)) :
    HasSum (fun z => h^3*F z) (∫ x : Pt, F (cell h x)) := by
  have hm (z : Lattice) : MeasurableSet {x : Pt | cell h x = z} :=
    cell_meas h (measurableSet_singleton z)
  have hu : (⋃ z : Lattice, {x : Pt | cell h x = z}) = univ := by
    ext x
    simp
  have hs := hasSum_integral_iUnion hm (fun z y hzy => Set.disjoint_left.mpr
    fun x hx hy => hzy (hx.symm.trans hy)) hF.integrableOn
  rw [hu,setIntegral_univ] at hs
  refine hs.congr_fun fun z => ?_
  rw [setIntegral_congr_fun (hm z) (g := fun _ => F z) fun x hx => by
    change F (cell h x) = F z
    rw [show cell h x = z from hx],setIntegral_const,cell_volume hh,smul_eq_mul]

/-- The Yukawa kernel dominates the inverse distance on a bounded set. -/
theorem inverse_yukawa {x ρ : ℝ} (hx : 0 < x) (hr : x ≤ ρ) :
    x⁻¹ ≤ 4*Real.pi*Real.exp ρ*Curvature.yukawaG x := by
  have hp := Real.pi_pos
  unfold Curvature.yukawaG
  have h1 : 1 ≤ Real.exp ρ*Real.exp (-x) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  have h2 : 4*Real.pi*Real.exp ρ*(Real.exp (-x)/(4*Real.pi*x)) = Real.exp ρ*Real.exp (-x)*x⁻¹ := by
    field_simp
  rw [h2]
  exact le_mul_of_one_le_left (by positivity) h1

theorem yukawa_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Curvature.yukawaG x := by
  unfold Curvature.yukawaG
  positivity

/-- Row bound for the squares inside a ball, uniform in the spacing. -/
theorem square_sum (r : ℝ) (hr : 0 < r) : ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ A : Finset Lattice,
    (∀ z ∈ A, gap h 0 z < r^2) → ∑ z ∈ A, h^3*E h z^2 ≤ K := by
  let c := 34992*(1+(1/2:ℝ))*(4*Real.pi*Real.exp (r+1))
  have hc : 0 ≤ c := by have := Real.pi_pos; positivity
  have hY := (Singular.integrable_and_integral_yukawaG_sq_R3 0).1
  simp only [sub_zero] at hY
  refine ⟨∫ x : Pt, c^2*Curvature.yukawaG ‖x‖^2,
    integral_nonneg fun _ => by positivity,fun h hh h1 A hA => ?_⟩
  let F : Lattice → ℝ := fun z => if gap h 0 z < r^2 then E h z^2 else 0
  have hFn (z) : 0 ≤ F z := by unfold F; split <;> positivity
  have hb : ∀ᵐ x : Pt, F (cell h x) ≤ c^2*Curvature.yukawaG ‖x‖^2 := by
    have h0 : ∀ᵐ x : Pt, x ≠ 0 := by simp [ae_iff,measure_singleton]
    filter_upwards [h0] with x hx
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    unfold F
    split
    · rename_i hg
      rw [gap_origin] at hg
      have h2 := lt_of_pow_lt_pow_left₀ 2 hr.le hg
      have h3 : ‖x‖ ≤ r+1 := by
        have := norm_sub_norm_le x (pt h (cell h x))
        rw [norm_sub_rev] at this
        linarith [cell_dist hh x]
      have h4 := E_near hh (by norm_num : (0:ℝ) ≤ 1/2) (cell h x) x (cell_near hh x)
      have h5 := inverse_yukawa hxp h3
      have h6 : E h (cell h x) ≤ c*Curvature.yukawaG ‖x‖ := by
        rw [← le_div_iff₀ hxp,div_eq_mul_inv] at h4
        refine h4.trans ?_
        unfold c
        rw [mul_assoc (34992*(1+(1/2:ℝ)))]
        exact mul_le_mul_of_nonneg_left h5 (by norm_num)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (E_nn hh _) h6 2
    · positivity
  have hi : Integrable fun x : Pt => F (cell h x) := by
    refine (hY.const_mul (c^2)).mono' ((measurable_of_countable F).comp (cell_meas h)).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rwa [Real.norm_of_nonneg (hFn _)]
  have hs := sum_cells hh hi
  calc
    _ = ∑ z ∈ A, h^3*F z := Finset.sum_congr rfl fun z hz => by
      simp only [F,ite_eq_left (hA z hz)]
    _ ≤ _ := sum_le_hasSum A (fun z _ => mul_nonneg (by positivity) (hFn z)) hs
    _ ≤ _ := integral_mono_ae hi (hY.const_mul _) hb

/-- The lattice cube outside a ball. -/
def cubeTail (h r : ℝ) : ℝ := ∫ x : Pt, if gap h 0 (cell h x) < r^2 then 0 else E h (cell h x)^3

theorem tail_major (hr : 0 < r) : ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ r/2 → ∀ x : Pt,
    ‖if gap h 0 (cell h x) < r^2 then 0 else E h (cell h x)^3‖ ≤ K*(1+‖x‖)^(-(6:ℝ)) := by
  let c := 3*((1+(1/2:ℝ))^2*(decay+11664))
  have hd := decay_nn
  have hc : 0 ≤ c := by positivity
  refine ⟨(c*(1+2/r)^2)^3,by positivity,fun h hh h1 h2 x => ?_⟩
  have hp : 0 < 1+‖x‖ := by positivity
  have he : (1+‖x‖)^(-(6:ℝ)) = ((1+‖x‖)^6)⁻¹ := by
    rw [Real.rpow_neg hp.le]
    norm_cast
  split
  · rw [norm_zero]
    positivity
  · rename_i hg
    rw [gap_origin] at hg
    have h3 : r ≤ ‖pt h (cell h x)‖ := by
      by_contra! h3
      exact hg (pow_lt_pow_left₀ h3 (norm_nonneg _) (by norm_num))
    have h4 : r/2 ≤ ‖x‖ := by
      have := norm_sub_norm_le (pt h (cell h x)) x
      linarith [cell_dist hh x]
    have hx : 0 < ‖x‖ := by linarith
    have h5 : 1+‖x‖ ≤ (1+2/r)*‖x‖ := by
      have : 1 ≤ 2/r*‖x‖ := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hr]
        linarith
      linarith
    have h6 := E_near_sq hh h1 (by norm_num : (0:ℝ) ≤ 1/2) (cell h x) x (cell_near hh x)
    have h7 : E h (cell h x)*(1+‖x‖)^2 ≤ c*(1+2/r)^2 := by
      calc
        _ ≤ E h (cell h x)*((1+2/r)*‖x‖)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h5 2) (E_nn hh _)
        _ = (E h (cell h x)*‖x‖^2)*(1+2/r)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h6 (by positivity)
    have h8 := pow_le_pow_left₀ (mul_nonneg (E_nn hh _) (by positivity)) h7 3
    rw [Real.norm_of_nonneg (pow_nonneg (E_nn hh _) 3),he,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    calc
      _ = (E h (cell h x)*(1+‖x‖)^2)^3 := by ring
      _ ≤ _ := h8

theorem tail_meas (h r : ℝ) : Measurable fun x : Pt => if gap h 0 (cell h x) < r^2 then 0 else E h (cell h x)^3 :=
  (measurable_of_countable fun z : Lattice => if gap h 0 z < r^2 then (0:ℝ) else E h z^3).comp (cell_meas h)

theorem major_int (K : ℝ) : Integrable fun x : Pt => K*(1+‖x‖)^(-(6:ℝ)) :=
  (integrable_one_add_norm (by simp; norm_num)).const_mul K

theorem cube_split (hh : 0 < h) (h1 : h ≤ 1) (hr : 0 < r) (h2 : h ≤ r/2) :
    h^3*∑' z, E h z^3 = ∑ z ∈ (gap_finite hh 0 (r^2)).toFinset, h^3*E h z^3 + cubeTail h r := by
  obtain ⟨K,-,hK⟩ := tail_major hr
  have hi : Integrable fun x : Pt => if gap h 0 (cell h x) < r^2 then 0 else E h (cell h x)^3 :=
    (major_int K).mono' (tail_meas h r).aestronglyMeasurable (ae_of_all _ (hK h hh h1 h2))
  have ho := sum_cells hh (F := fun z => if gap h 0 z < r^2 then 0 else E h z^3) hi
  let A := (gap_finite hh 0 (r^2)).toFinset
  have hin : HasSum (fun z => if gap h 0 z < r^2 then h^3*E h z^3 else 0) (∑ z ∈ A, h^3*E h z^3) := by
    have : HasSum (fun z => if gap h 0 z < r^2 then h^3*E h z^3 else 0)
        (∑ z ∈ A, if gap h 0 z < r^2 then h^3*E h z^3 else 0) :=
      hasSum_sum_of_ne_finset_zero fun z hz => by
        have : ¬ gap h 0 z < r^2 := by simpa [A] using hz
        simp [this]
    rwa [Finset.sum_congr rfl fun z hz => ite_eq_left (show gap h 0 z < r^2 by simpa [A] using hz)] at this
  have hs := hin.add ho
  rw [← tsum_mul_left]
  refine (hs.congr_fun fun z => ?_).tsum_eq
  by_cases hz : gap h 0 z < r^2 <;> simp [hz]

/-- The limiting cube outside a ball. -/
def outerCube (r : ℝ) : ℝ := ∫ x : Pt, if ‖x‖ < r then 0 else Curvature.yukawaG ‖x‖^3

theorem tail_limit (hr : 0 < r) {e : ℕ → ℝ} (hl : Tendsto e atTop (𝓝 0)) (hp : ∀ n, 0 < e n) :
    Tendsto (fun n => cubeTail (e n) r) atTop (𝓝 (outerCube r)) := by
  obtain ⟨K,-,hK⟩ := tail_major hr
  refine tendsto_integral_filter_of_dominated_convergence (fun x : Pt => K*(1+‖x‖)^(-(6:ℝ)))
    (Eventually.of_forall fun n => (tail_meas _ r).aestronglyMeasurable) ?_ (major_int K) ?_
  · filter_upwards [hl.eventually (gt_mem_nhds (by positivity : 0 < min 1 (r/2)))] with n hn
    exact ae_of_all _ (hK _ (hp n) (hn.le.trans (min_le_left ..)) (hn.le.trans (min_le_right ..)))
  · have hs : ∀ᵐ x : Pt, x ∉ Metric.sphere (0:Pt) r :=
      measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume _ _)
    filter_upwards [hs] with x hx
    have hne : ‖x‖ ≠ r := by simpa using hx
    have hz (k : Fin 3) : Tendsto (fun n => e n * cell (e n) x k) atTop (𝓝 (x k)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => cell_near (hp n) x k) ?_
      simpa using hl.const_mul 2⁻¹
    have hg : Tendsto (fun n => gap (e n) 0 (cell (e n) x)) atTop (𝓝 (‖x‖^2)) := by
      rw [norm_sum]
      refine tendsto_finsetSum _ fun k _ => ?_
      simpa using (hz k).pow 2
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 : ‖x‖^2 < r^2 := pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num)
      rw [ite_eq_left h1]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hg.eventually (gt_mem_nhds h2)] with n hn
      rw [ite_eq_left hn]
    · have h2 : r^2 < ‖x‖^2 := pow_lt_pow_left₀ h1 hr.le (by norm_num)
      rw [ite_eq_right h1.not_gt]
      refine ((E_limit hl hp hz (hr.trans h1) (norm_sum x).symm).pow 3).congr' ?_
      filter_upwards [hg.eventually (lt_mem_nhds h2)] with n hn
      rw [ite_eq_right hn.not_gt]

end Ordered.CubicWindow
end
