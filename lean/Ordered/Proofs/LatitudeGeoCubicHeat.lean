-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicMax
public import Ordered.Proofs.LineWalkVariance
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Heat kernel of the cubic lattice as a product of three line walks, its Laplace transform, and the decay of the lattice Green function. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Set
open scoped Topology
namespace Ordered.CubicWindow
open Charts

variable {h s : ℝ}

def heat3 (h s : ℝ) (z : Lattice) : ℝ := ∏ k, LineWalk.heat h s (z k)
def damp (h s : ℝ) (z : Lattice) : ℝ := Real.exp (-s) * heat3 h s z
/-- The mass-one lattice Green function in mesh volume. -/
def E (h : ℝ) (z : Lattice) : ℝ := ∫ s in Ioi (0:ℝ), damp h s z

theorem heat3_nn (hh : 0 < h) (hs : 0 ≤ s) (z : Lattice) : 0 ≤ heat3 h s z :=
  Finset.prod_nonneg fun _ _ => LineWalk.nonneg hh hs _

theorem damp_nn (hh : 0 < h) (hs : 0 ≤ s) (z : Lattice) : 0 ≤ damp h s z :=
  mul_nonneg (Real.exp_pos _).le (heat3_nn hh hs z)

theorem damp_inv (hh : 0 < h) (hs : 0 ≤ s) (z : Lattice) : damp h s z ≤ Real.exp (-s) * (h^3)⁻¹ := by
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have := Finset.prod_le_prod₀ (s := univ) (fun k _ => LineWalk.nonneg hh hs (z k))
    (fun k _ => LineWalk.heat_le_inv hh hs (z k))
  simpa [heat3] using this

theorem line_far (hh : 0 < h) (hs : 0 < s) (m : ℤ) :
    (h*m)^2 * LineWalk.heat h (s+s) m ≤ 24*s*(1+(√s)⁻¹) := by
  let B := 3*(1+(√s)⁻¹)
  let g : ℤ → ℝ := fun j => ((j:ℝ)*h)^2 * LineWalk.heat h s j
  obtain ⟨hg,hgs⟩ := LineWalk.second_moment hh hs.le
  have hg' : Summable (fun j => g (m-j)) := hg.comp_injective (Equiv.subLeft m).injective
  have he' : ∑' j, g (m-j) = ∑' j, g j := (Equiv.subLeft m).tsum_eq g
  have hB : 0 ≤ B := by positivity
  have hc := LineWalk.semigroup hh hs.le hs.le m
  rw [← hc.tsum_eq,← tsum_mul_left]
  calc
    _ ≤ ∑' j, h*(2*B*g j + 2*B*g (m-j)) := by
      refine Summable.tsum_le_tsum (fun j => ?_) (hc.summable.mul_left _)
        (((hg.mul_left _).add (hg'.mul_left _)).mul_left _)
      have h1 := LineWalk.nonneg hh hs.le j
      have h2 := LineWalk.nonneg hh hs.le (m-j)
      have h3 : LineWalk.heat h s j ≤ B := LineWalk.diagonal hh hs j
      have h4 : LineWalk.heat h s (m-j) ≤ B := LineWalk.diagonal hh hs (m-j)
      have h5 : (h*m)^2 ≤ 2*((j:ℝ)*h)^2 + 2*(((m-j:ℤ):ℝ)*h)^2 := by
        push_cast
        nlinarith [sq_nonneg ((j:ℝ)*h - ((m:ℝ)-j)*h)]
      have h6 : ((j:ℝ)*h)^2 * LineWalk.heat h s j * LineWalk.heat h s (m-j) ≤ g j * B :=
        mul_le_mul_of_nonneg_left h4 (mul_nonneg (sq_nonneg _) h1)
      have h7 : (((m-j:ℤ):ℝ)*h)^2 * LineWalk.heat h s (m-j) * LineWalk.heat h s j ≤ g (m-j) * B :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg _) h2)
      have h8 := mul_le_mul_of_nonneg_right h5 (mul_nonneg h1 h2)
      calc
        _ = h*((h*m)^2 * (LineWalk.heat h s j * LineWalk.heat h s (m-j))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hh.le
    _ = 4*B*(h*∑' j, g j) := by
      rw [tsum_mul_left,(hg.mul_left _).tsum_add (hg'.mul_left _),tsum_mul_left,tsum_mul_left,he']
      ring
    _ ≤ 4*B*(2*s) := mul_le_mul_of_nonneg_left hgs (by positivity)
    _ = _ := by unfold B; ring

theorem rpow_three (hs : 0 < s) : s^(-(3:ℝ)/2) = ((√s)^3)⁻¹ := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hs.le,← Real.rpow_neg hs.le]
  norm_num

theorem rpow_one (hs : 0 < s) : s^(-(1:ℝ)/2) = (√s)⁻¹ := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg hs.le]
  norm_num

theorem weight_bound (hs : 0 < s) : Real.exp (-s) * (1+(√(s/2))⁻¹)^3 ≤
    27*(Real.exp (-s/2) * s^(-(3:ℝ)/2)) := by
  have hx : 0 < √s := Real.sqrt_pos.mpr hs
  have h2 : √2 ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h2p : 0 < √2 := by positivity
  have he : 1+(√(s/2))⁻¹ = (√s + √2)/√s := by
    rw [Real.sqrt_div hs.le]
    field_simp
  have hb : √s + √2 ≤ 3*Real.exp (s/6) := by
    have h1 := Real.add_one_le_exp (s/6)
    have h3 : √s*√s = s := Real.mul_self_sqrt hs.le
    nlinarith [sq_nonneg (√s - 1)]
  have hc := pow_le_pow_left₀ (by positivity) hb 3
  have h3 : (3*Real.exp (s/6))^3 = 27*Real.exp (s/2) := by
    rw [mul_pow,← Real.exp_natCast_mul]
    norm_num
    ring_nf
  rw [he,div_pow,rpow_three hs,← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ Real.exp (-s) * (27*Real.exp (s/2)) := by
      rw [← h3]
      exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    _ = _ := by
      have : Real.exp (-s) * Real.exp (s/2) = Real.exp (-s/2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← this]
      field_simp

theorem line_near (hh : 0 < h) (hs : 0 < s) (m : ℤ) :
    LineWalk.heat h s m ≤ 3*(1+(√(s/2))⁻¹) := by
  refine (LineWalk.diagonal hh hs m).trans ?_
  have h1 : √(s/2) ≤ √s := Real.sqrt_le_sqrt (by linarith)
  have h2 : 0 < √(s/2) := Real.sqrt_pos.mpr (by linarith)
  have := inv_anti₀ h2 h1
  linarith

theorem damp_three (hh : 0 < h) (hs : 0 < s) (z : Lattice) :
    damp h s z ≤ 2916*(Real.exp (-s/2) * s^(-(3:ℝ)/2)) := by
  let a := 1+(√(s/2))⁻¹
  have hp : heat3 h s z ≤ (3*a)^3 := by
    have := Finset.prod_le_prod₀ (s := univ) (fun k _ => LineWalk.nonneg hh hs.le (z k))
      (fun k _ => line_near hh hs (z k))
    simpa only [heat3,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using this
  have h1 := mul_le_mul_of_nonneg_left hp (Real.exp_pos (-s)).le
  have h2 := weight_bound hs
  have h3 : 0 ≤ Real.exp (-s/2) * s^(-(3:ℝ)/2) := by positivity
  change Real.exp (-s) * a^3 ≤ _ at h2
  change damp h s z ≤ _ at h1
  calc
    _ ≤ _ := h1
    _ = 27*(Real.exp (-s) * a^3) := by ring
    _ ≤ _ := by linarith

theorem damp_far (hh : 0 < h) (hs : 0 < s) (z : Lattice) (k : Fin 3) :
    (h * z k)^2 * damp h s z ≤ 2916*(Real.exp (-s/2) * s^(-(1:ℝ)/2)) := by
  let a := 1+(√(s/2))⁻¹
  have ha : 0 < a := by positivity
  have hf : (h * z k)^2 * LineWalk.heat h s (z k) ≤ 12*s*a := by
    have := line_far hh (by linarith : 0 < s/2) (z k)
    rw [add_halves] at this
    linarith
  have hr : ∏ j ∈ univ.erase k, LineWalk.heat h s (z j) ≤ (3*a)^2 := by
    have := Finset.prod_le_prod₀ (s := univ.erase k) (fun j _ => LineWalk.nonneg hh hs.le (z j))
      (fun j _ => line_near hh hs (z j))
    have hc : (univ.erase k).card = 2 := by simp
    rwa [Finset.prod_const,hc] at this
  have hrn : 0 ≤ ∏ j ∈ univ.erase k, LineWalk.heat h s (z j) :=
    Finset.prod_nonneg fun _ _ => LineWalk.nonneg hh hs.le _
  have he : heat3 h s z = LineWalk.heat h s (z k) * ∏ j ∈ univ.erase k, LineWalk.heat h s (z j) :=
    (Finset.mul_prod_erase univ (fun j => LineWalk.heat h s (z j)) (mem_univ k)).symm
  have h1 : (h * z k)^2 * heat3 h s z ≤ 12*s*a*(3*a)^2 := by
    rw [he,← mul_assoc]
    exact mul_le_mul hf hr hrn (by positivity)
  have h2 := weight_bound hs
  change Real.exp (-s) * a^3 ≤ _ at h2
  have h4 : s * s^(-(3:ℝ)/2) = s^(-(1:ℝ)/2) := by
    nth_rw 1 [← Real.rpow_one s]
    rw [← Real.rpow_add hs]
    norm_num
  calc
    _ = Real.exp (-s) * ((h * z k)^2 * heat3 h s z) := by unfold damp; ring
    _ ≤ Real.exp (-s) * (12*s*a*(3*a)^2) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 108*s*(Real.exp (-s) * a^3) := by ring
    _ ≤ 108*s*(27*(Real.exp (-s/2) * s^(-(3:ℝ)/2))) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2916*(Real.exp (-s/2) * (s * s^(-(3:ℝ)/2))) := by ring
    _ = _ := by rw [h4]

theorem damp_cont (hh : 0 < h) (z : Lattice) : ContinuousOn (fun s => damp h s z) (Ioi 0) :=
  (Real.continuous_exp.comp continuous_neg).continuousOn.mul
    (continuousOn_finsetProd _ fun k _ => LineWalk.continuousOn_heat hh (z k))

theorem damp_meas (hh : 0 < h) (z : Lattice) :
    AEStronglyMeasurable (fun s => damp h s z) (volume.restrict (Ioi 0)) :=
  (damp_cont hh z).aestronglyMeasurable measurableSet_Ioi

theorem damp_int (hh : 0 < h) (z : Lattice) : IntegrableOn (fun s => damp h s z) (Ioi 0) := by
  have hi : IntegrableOn (fun s : ℝ => Real.exp (-s) * (h^3)⁻¹) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).mul_const _
  refine hi.mono' (damp_meas hh z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (damp_nn hh (le_of_lt hs) z)]
  exact damp_inv hh (le_of_lt hs) z

theorem E_nn (hh : 0 < h) (z : Lattice) : 0 ≤ E h z :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs => damp_nn hh (le_of_lt hs) z

theorem half_int : IntegrableOn (fun s : ℝ => Real.exp (-s/2) * s^(-(1:ℝ)/2)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1:ℝ)/2) (p := 1) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_one,mul_comm]
  congr 2
  ring

/-- Constant of the inverse square decay. -/
def decay : ℝ := 3*(2916*∫ s in Ioi (0:ℝ), Real.exp (-s/2) * s^(-(1:ℝ)/2))

theorem decay_nn : 0 ≤ decay := by
  have : 0 ≤ ∫ s in Ioi (0:ℝ), Real.exp (-s/2) * s^(-(1:ℝ)/2) :=
    setIntegral_nonneg measurableSet_Ioi fun s hs => by
      have : 0 < s := hs
      positivity
  unfold decay
  positivity

theorem E_square (hh : 0 < h) (z : Lattice) : gap h 0 z * E h z ≤ decay := by
  have hk (k : Fin 3) : (h * z k)^2 * E h z ≤ 2916*∫ s in Ioi (0:ℝ), Real.exp (-s/2) * s^(-(1:ℝ)/2) := by
    unfold E
    rw [← integral_const_mul,← integral_const_mul]
    exact setIntegral_mono_on ((damp_int hh z).const_mul _) (half_int.const_mul _) measurableSet_Ioi
      fun s hs => damp_far hh hs z k
  have he : gap h 0 z * E h z = ∑ k, (h * z k)^2 * E h z := by
    simp [gap,Finset.sum_mul]
  rw [he]
  refine (Finset.sum_le_sum fun k _ => hk k).trans_eq ?_
  simp [decay]

theorem split_bound {f : ℝ → ℝ} {K ρ : ℝ} (hρ : 0 < ρ) (hf : IntegrableOn f (Ioi 0))
    (h1 : ∀ s > 0, f s ≤ K * s^(-(3:ℝ)/2)) (h2 : ∀ s > 0, f s ≤ K * s^(-(1:ℝ)/2)/ρ^2) :
    ∫ s in Ioi (0:ℝ), f s ≤ 4*K/ρ := by
  have hr : (0:ℝ) < ρ^2 := by positivity
  have hsplit : ∫ s in Ioi (0:ℝ), f s = (∫ s in Ioc 0 (ρ^2), f s) + ∫ s in Ioi (ρ^2), f s := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hr.le)),
      Ioc_union_Ioi_eq_Ioi hr.le]
  have hsq : (ρ^2)^((1:ℝ)/2) = ρ := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_sq hρ.le]
  have ha : ∫ s in Ioc 0 (ρ^2), f s ≤ 2*K/ρ := by
    have hi : IntegrableOn (fun s : ℝ => K * s^(-(1:ℝ)/2)/ρ^2) (Ioc 0 (ρ^2)) := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ρ^2) (r := -(1:ℝ)/2)
        (by norm_num))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le] at this
      exact (this.const_mul K).div_const _
    refine (setIntegral_mono_on (hf.mono_set Ioc_subset_Ioi_self) hi measurableSet_Ioc
      fun s hs => h2 s hs.1).trans_eq ?_
    rw [integral_div,integral_const_mul,← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl (by norm_num))]
    rw [show -(1:ℝ)/2+1 = 1/2 by norm_num,hsq,Real.zero_rpow (by norm_num)]
    field_simp
    ring
  have hb : ∫ s in Ioi (ρ^2), f s ≤ 2*K/ρ := by
    have hi : IntegrableOn (fun s : ℝ => K * s^(-(3:ℝ)/2)) (Ioi (ρ^2)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hr).const_mul K
    refine (setIntegral_mono_on (hf.mono_set (Ioi_subset_Ioi hr.le)) hi measurableSet_Ioi
      fun s hs => h1 s (hr.trans hs)).trans_eq ?_
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hr]
    rw [show -(3:ℝ)/2+1 = -(1/2) by norm_num,Real.rpow_neg hr.le,hsq]
    field_simp
  rw [hsplit]
  have : 4*K/ρ = 2*K/ρ + 2*K/ρ := by ring
  linarith

theorem damp_three' (hh : 0 < h) (hs : 0 < s) (z : Lattice) : damp h s z ≤ 2916 * s^(-(3:ℝ)/2) := by
  have h1 : Real.exp (-s/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 0 ≤ s^(-(3:ℝ)/2) := by positivity
  have := damp_three hh hs z
  nlinarith

theorem E_coord (hh : 0 < h) (z : Lattice) (k : Fin 3) (hz : z k ≠ 0) :
    E h z ≤ 11664/|h * z k| := by
  have hp : 0 < |h * z k| := abs_pos.mpr (mul_ne_zero hh.ne' (by exact_mod_cast hz))
  have := split_bound (f := fun s => damp h s z) (K := 2916) hp (damp_int hh z)
    (fun s hs => damp_three' hh hs z) (fun s hs => by
      rw [sq_abs,le_div_iff₀ (by rw [← sq_abs]; positivity),mul_comm]
      have h1 : Real.exp (-s/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : 0 ≤ s^(-(1:ℝ)/2) := by positivity
      have := damp_far hh hs z k
      nlinarith)
  norm_num at this ⊢
  exact this

theorem E_mesh (hh : 0 < h) (z : Lattice) : E h z ≤ 11664/h := by
  have := split_bound (f := fun s => damp h s z) (K := 2916) hh (damp_int hh z)
    (fun s hs => damp_three' hh hs z) (fun s hs => by
      rw [le_div_iff₀ (by positivity)]
      have hx : 0 < √s := Real.sqrt_pos.mpr hs
      have hxs : √s*√s = s := Real.mul_self_sqrt hs.le
      rcases le_total s (h^2) with hl | hl
      · have h1 := damp_inv hh hs.le z
        have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h3 : √s ≤ h := Real.sqrt_le_iff.mpr ⟨hh.le,hl⟩
        have h4 : damp h s z ≤ (h^3)⁻¹ := h1.trans (mul_le_of_le_one_left (by positivity) h2)
        rw [rpow_one hs]
        calc
          _ ≤ (h^3)⁻¹*h^2 := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = h⁻¹ := by field_simp
          _ ≤ (√s)⁻¹ := inv_anti₀ hx h3
          _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
      · have h1 := damp_three' hh hs z
        rw [rpow_three hs] at h1
        rw [rpow_one hs]
        have h5 : ((√s)^3)⁻¹ * s = (√s)⁻¹ := by
          nth_rw 2 [← hxs]
          field_simp
        calc
          _ ≤ (2916*((√s)^3)⁻¹)*s := mul_le_mul h1 hl (by positivity) (by positivity)
          _ = _ := by rw [mul_assoc,h5])
  norm_num at this ⊢
  exact this

end Ordered.CubicWindow
end
