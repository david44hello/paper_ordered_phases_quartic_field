-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicHeat
public import Ordered.Proofs.ChartsUnique
public import QuarticField.Model
public import Mathlib.Analysis.CStarAlgebra.Classes

/-! The lattice Green function: its equation, and the identification of the Fourier formula with the heat formula. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Set
open scoped Topology
namespace Ordered.CubicWindow
open Charts

variable {h s : ℝ}

theorem heat3_deriv (hh : 0 < h) (hs : 0 < s) (z : Lattice) :
    HasDerivAt (fun u => heat3 h u z) (-lap h (heat3 h s) z) s := by
  have hd := HasDerivAt.fun_finsetProd (u := (univ : Finset (Fin 3)))
    fun k _ => LineWalk.heat_deriv hh hs (z k)
  refine hd.congr_deriv ?_
  rw [lap_split,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hstep (b : Bool) : heat3 h s (Grid.step z (k,b)) =
      (∏ j ∈ univ.erase k, LineWalk.heat h s (z j)) * LineWalk.heat h s (z k + (if b then 1 else -1)) := by
    unfold heat3
    rw [← Finset.mul_prod_erase univ _ (mem_univ k),step_same,mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [step_other z (Finset.ne_of_mem_erase hj)]
  have h0 : heat3 h s z =
      (∏ j ∈ univ.erase k, LineWalk.heat h s (z j)) * LineWalk.heat h s (z k) := by
    unfold heat3
    rw [← Finset.mul_prod_erase univ _ (mem_univ k),mul_comm]
  rw [hstep,hstep,h0,smul_eq_mul,LineWalk.diffusion]
  simp only [ite_true,Bool.false_eq_true,ite_false,← sub_eq_add_neg]
  field_simp
  ring

theorem damp_deriv (hh : 0 < h) (hs : 0 < s) (z : Lattice) :
    HasDerivAt (fun u => damp h u z) (-(damp h s z + lap h (damp h s) z)) s := by
  have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_neg s).exp
  refine (h1.mul (heat3_deriv hh hs z)).congr_deriv ?_
  have : lap h (damp h s) z = Real.exp (-s) * lap h (heat3 h s) z := lap_mul h _ _ z
  rw [this]
  unfold damp
  ring

theorem damp_zero (hh : 0 < h) (z : Lattice) : damp h 0 z = Walk.hit z 0 / h^3 := by
  unfold damp heat3 Walk.hit
  simp only [LineWalk.heat_zero hh,neg_zero,Real.exp_zero,one_mul]
  by_cases hz : z = 0
  · simp [hz,div_eq_mul_inv]
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp hz
    have hk' : z k ≠ 0 := by simpa using hk
    rw [Finset.prod_eq_zero (mem_univ k) (by simp [hk'])]
    simp [hz]

theorem damp_initial (hh : 0 < h) (z : Lattice) :
    ContinuousWithinAt (fun s => damp h s z) (Ioi 0) 0 :=
  (Real.continuous_exp.comp continuous_neg).continuousWithinAt.mul
    (tendsto_finsetProd _ fun k _ => LineWalk.continuous_initial hh (z k))

theorem damp_top (hh : 0 < h) (z : Lattice) : Tendsto (fun s => damp h s z) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => Real.exp (-s) * (h^3)⁻¹) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ((h^3)⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with s hs using damp_nn hh hs z
  · filter_upwards [eventually_ge_atTop 0] with s hs using damp_inv hh hs z

theorem lap_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → Lattice → ℝ}
    (hf : ∀ z, Integrable (fun x => f x z) μ) (z : Lattice) :
    Integrable (fun x => lap h (f x) z) μ :=
  integrable_finsetSum _ fun _ _ => ((hf _).sub (hf _)).div_const _

theorem lap_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → Lattice → ℝ}
    (hf : ∀ z, Integrable (fun x => f x z) μ) (z : Lattice) :
    lap h (fun y => ∫ x, f x y ∂μ) z = ∫ x, lap h (f x) z ∂μ := by
  have hd (d : Cubic.Direction) : Integrable (fun x => (f x z - f x (Grid.step z d))/h^2) μ :=
    ((hf _).sub (hf _)).div_const _
  unfold lap
  rw [integral_finsetSum _ fun d _ => hd d]
  apply Finset.sum_congr rfl
  intro d _
  rw [integral_div]
  congr 1
  exact (integral_sub (hf _) (hf _)).symm

theorem lap_int (hh : 0 < h) (z : Lattice) :
    IntegrableOn (fun s => lap h (damp h s) z) (Ioi 0) := lap_integrable (damp_int hh) z

theorem lap_E (hh : 0 < h) (z : Lattice) :
    lap h (E h) z = ∫ s in Ioi (0:ℝ), lap h (damp h s) z := lap_integral (damp_int hh) z

theorem E_equation (hh : 0 < h) (z : Lattice) : E h z + lap h (E h) z = Walk.hit z 0 / h^3 := by
  have hi := ((damp_int hh z).add (lap_int hh z)).neg
  have hc : ContinuousWithinAt (fun s => damp h s z) (Ici 0) 0 := by
    rw [← Set.Ioi_insert]
    exact (damp_initial hh z).insert
  have := integral_Ioi_of_hasDerivAt_of_tendsto hc (fun s hs => damp_deriv hh hs z) hi (damp_top hh z)
  rw [damp_zero hh,integral_neg] at this
  have h2 : (∫ s in Ioi (0:ℝ), (damp h s z + lap h (damp h s) z)) = E h z + lap h (E h) z := by
    rw [lap_E hh]
    exact integral_add (damp_int hh z) (lap_int hh z)
  rw [h2] at this
  linarith

/-! Fourier side. -/

theorem circle_mode (m : ℤ) : (∫ t in Icc (-Real.pi) Real.pi, Complex.exp ((t:ℂ) * m * Complex.I)) =
    if m = 0 then ((2*Real.pi : ℝ) : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split
  · rename_i hm
    simp [hm]
    ring
  · rename_i hm
    have hc : (m:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    have := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    rw [show (fun t : ℝ => Complex.exp ((t:ℂ) * m * Complex.I)) =
      fun t : ℝ => Complex.exp ((m:ℂ) * Complex.I * t) by funext t; congr 1; ring,this]
    have he : Complex.exp ((m:ℂ) * Complex.I * (Real.pi:ℝ)) =
        Complex.exp ((m:ℂ) * Complex.I * ((-Real.pi : ℝ):ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨m,by push_cast; ring⟩
    rw [he,sub_self,zero_div]

abbrev zoneBox : Set (Fin 3 → ℝ) := Icc (fun _ => -Real.pi) (fun _ => Real.pi)

theorem box_mode (z : Lattice) : (∫ t : Fin 3 → ℝ in zoneBox, Real.cos (∑ i, t i * z i)) =
    if z = 0 then (2*Real.pi)^3 else 0 := by
  have hb : zoneBox = Set.pi univ (fun _ : Fin 3 => Icc (-Real.pi) Real.pi) := by
    rw [zoneBox,Set.pi_univ_Icc]
  have h1 : (∫ t : Fin 3 → ℝ in zoneBox, Complex.exp (((∑ i, t i * z i : ℝ) : ℂ) * Complex.I)) =
      ∏ i, if z i = 0 then ((2*Real.pi : ℝ) : ℂ) else 0 := by
    rw [hb,volume_pi,Measure.restrict_pi_pi]
    have := integral_fintype_prod_eq_prod (𝕜 := ℂ) (ι := Fin 3) (E := fun _ => ℝ)
      (μ := fun _ => volume.restrict (Icc (-Real.pi) Real.pi))
      (f := fun i t => Complex.exp ((t:ℂ) * z i * Complex.I))
    simp only [circle_mode] at this
    rw [← this]
    congr 1
    funext t
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  have hint : IntegrableOn (fun t : Fin 3 → ℝ => Complex.exp (((∑ i, t i * z i : ℝ) : ℂ) * Complex.I)) zoneBox := by
    apply Continuous.integrableOn_Icc
    fun_prop
  have h2 : (∫ t : Fin 3 → ℝ in zoneBox, Real.cos (∑ i, t i * z i)) =
      (∫ t : Fin 3 → ℝ in zoneBox, Complex.exp (((∑ i, t i * z i : ℝ) : ℂ) * Complex.I)).re := by
    rw [← Complex.reCLM_apply,← ContinuousLinearMap.integral_comp_comm _ hint]
    congr 1
    funext t
    simp only [Complex.reCLM_apply,Complex.exp_ofReal_mul_I_re]
  rw [h2,h1]
  by_cases hz : z = 0
  · simp only [hz,Pi.zero_apply,ite_true,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp hz
    rw [Finset.prod_eq_zero (mem_univ k) (by simpa using hk)]
    simp [hz]

def symbol (h : ℝ) (t : Fin 3 → ℝ) : ℝ := 1 + 4/h^2 * ∑ i, Real.sin (t i/2)^2

theorem symbol_one (h : ℝ) (t : Fin 3 → ℝ) : 1 ≤ symbol h t := by
  unfold symbol
  have : 0 ≤ 4/h^2 * ∑ i, Real.sin (t i/2)^2 := by positivity
  linarith

theorem wave_step (z : Lattice) (t : Fin 3 → ℝ) (k : Fin 3) (b : Bool) :
    (∑ i, t i * ((Grid.step z (k,b) i : ℤ):ℝ)) = (∑ i, t i * z i) + (if b then 1 else -1) * t k := by
  have (i : Fin 3) : t i * ((Grid.step z (k,b) i : ℤ):ℝ) =
      t i * z i + if i = k then (if b then 1 else -1) * t k else 0 := by
    by_cases hi : i = k
    · subst i
      rw [step_same]
      cases b <;> simp <;> ring
    · rw [step_other z hi]
      simp [hi]
  simp only [this,Finset.sum_add_distrib]
  simp

theorem wave_lap (hh : 0 < h) (z : Lattice) (t : Fin 3 → ℝ) :
    Real.cos (∑ i, t i * z i) / symbol h t + lap h (fun x => Real.cos (∑ i, t i * x i) / symbol h t) z =
      Real.cos (∑ i, t i * z i) := by
  have hs : symbol h t ≠ 0 := (zero_lt_one.trans_le (symbol_one h t)).ne'
  let a := ∑ i, t i * z i
  have hk (k : Fin 3) : (Real.cos a / symbol h t - Real.cos (a + t k) / symbol h t)/h^2 +
      (Real.cos a / symbol h t - Real.cos (a - t k) / symbol h t)/h^2 =
      Real.cos a * (4/h^2 * Real.sin (t k/2)^2) / symbol h t := by
    have hd : Real.cos (t k) = 1 - 2*Real.sin (t k/2)^2 := by
      have := Real.cos_two_mul (t k/2)
      rw [Real.cos_sq'] at this
      rw [show 2*(t k/2) = t k by ring] at this
      linarith
    rw [Real.cos_add,Real.cos_sub,hd]
    field_simp
    ring
  rw [lap_split]
  simp only [wave_step,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_mul,← sub_eq_add_neg]
  change Real.cos a / symbol h t + ∑ k, ((Real.cos a / symbol h t - Real.cos (a + t k) / symbol h t)/h^2 +
      (Real.cos a / symbol h t - Real.cos (a - t k) / symbol h t)/h^2) = Real.cos a
  simp only [hk]
  rw [← Finset.sum_div,← Finset.mul_sum,← Finset.mul_sum,← add_div,← mul_one_add]
  exact mul_div_cancel_right₀ _ hs

theorem wave_cont (z : Lattice) : Continuous fun t : Fin 3 → ℝ => Real.cos (∑ i, t i * z i) / symbol h t := by
  refine Continuous.div (by fun_prop) (by unfold symbol; fun_prop)
    fun t => (zero_lt_one.trans_le (symbol_one h t)).ne'

/-- The Green function of the model is the heat integral. -/
theorem green_eq (n : ℕ) : QuarticField.green n = E (QuarticField.mesh n) := by
  let h := QuarticField.mesh n
  have hh : 0 < h := QuarticField.mesh_pos n
  have hg (z : Lattice) : QuarticField.green n z = (2*Real.pi*h)⁻¹^3 *
      ∫ t : Fin 3 → ℝ in zoneBox, Real.cos (∑ i, t i * z i) / symbol h t := rfl
  have hi (z : Lattice) : IntegrableOn (fun t : Fin 3 → ℝ => Real.cos (∑ i, t i * z i) / symbol h t) zoneBox :=
    (wave_cont z).integrableOn_Icc
  have h1 : QuarticField.green n = (Cubic.reference hh).E := by
    apply Cubic.unique hh
    · refine ⟨(2*Real.pi*h)⁻¹^3 * ∫ t : Fin 3 → ℝ in zoneBox, (1:ℝ),fun z => ?_⟩
      rw [hg,abs_mul,abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (continuous_const.integrableOn_Icc) (ae_of_all _ fun t => ?_))
      have hs := symbol_one h t
      dsimp only
      rw [abs_div,abs_of_pos (zero_lt_one.trans_le hs)]
      exact (div_le_one (zero_lt_one.trans_le hs)).mpr ((Real.abs_cos_le_one _).trans hs)
    · intro z
      change QuarticField.green n z + lap h (QuarticField.green n) z = _
      have h2 : lap h (QuarticField.green n) z = (2*Real.pi*h)⁻¹^3 *
          ∫ t : Fin 3 → ℝ in zoneBox, lap h (fun x => Real.cos (∑ i, t i * x i) / symbol h t) z := by
        have h3 : QuarticField.green n = fun z => (2*Real.pi*h)⁻¹^3 *
          ∫ t : Fin 3 → ℝ in zoneBox, Real.cos (∑ i, t i * z i) / symbol h t := funext hg
        rw [h3,lap_mul]
        congr 1
        exact lap_integral hi z
      have hl : IntegrableOn (fun t : Fin 3 → ℝ => lap h (fun x => Real.cos (∑ i, t i * x i) / symbol h t) z) zoneBox :=
        lap_integrable hi z
      rw [hg,h2,← mul_add,← integral_add (hi z) hl]
      simp only [wave_lap hh]
      rw [box_mode]
      unfold Walk.hit
      split
      · have := Real.pi_pos
        field_simp
      · simp
  rw [h1]
  refine (Cubic.unique hh ⟨11664/h,fun z => ?_⟩ (E_equation hh)).symm
  rw [abs_of_nonneg (E_nn hh z)]
  exact E_mesh hh z

end Ordered.CubicWindow
end
