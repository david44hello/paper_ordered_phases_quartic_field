-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltPolyCube

/-! The singular cube of the propagator applied to increments, in the localized norms. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Poly
open Collars Curvature Pressure QuarticField Annular Thermal

/-- The gain at short times. -/
def gain (s t : ℝ) := min 1 (Real.sqrt (s*t))

theorem gain_pos {s t : ℝ} (hs : 0 < s) (ht : 1 ≤ t) : 0 < gain s t ∧ gain s t ≤ 1 :=
  ⟨lt_min one_pos (Real.sqrt_pos.mpr (mul_pos hs (by linarith))),min_le_left _ _⟩

theorem relax {k : ℕ} {w : Fin k → ℝ} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {A₀ c : ℝ}
    (h : MarkovHeatSemigroup w L T A₀) (hc : A₀ ≤ c) : MarkovHeatSemigroup w L T c :=
  { h with
    hA₀ := h.hA₀.trans_le hc
    heat_bound := fun s hs i j => (h.heat_bound s hs i j).trans
      (mul_le_mul_of_nonneg_right hc (by positivity)) }

theorem cube_kernel {k : ℕ} {w : Fin k → ℝ} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}
    {c t : ℝ} (h : MarkovHeatSemigroup w L T c) (ht : 1 ≤ t) (i j : Fin k) :
    ENNReal.ofReal (w j * freeResolvent T t i j^3) ≤ ∫⁻ s in Ioi (0:ℝ),
      ENNReal.ofReal (24*c^2*(Real.exp (-t*s) * (1+s⁻¹))) * ENNReal.ofReal (w j * T s i j) := by
  have hp := power h (by linarith : 0 < t) i j 2
  rw [show freeResolvent T t i j^3 = freeResolvent T t i j^(2+1) from rfl,hp.2,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hp.1.const_mul _)]
  · refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
    have hs₀ : (0:ℝ) < s := hs
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ := tail_le h ht hs₀ i j
    have h₂ := tailResolvent_nonneg h (v := t) hs₀.le i j
    have h₃ : tailResolvent T t s i j^2 ≤ 8*c^2*(1+s⁻¹) := by
      have e : ((Real.sqrt s)⁻¹)^2 = s⁻¹ := by rw [inv_pow,Real.sq_sqrt hs₀.le]
      refine (pow_le_pow_left₀ h₂ h₁ 2).trans ?_
      rw [← e]
      have := mul_nonneg (sq_nonneg c) (sq_nonneg (1-2*(Real.sqrt s)⁻¹))
      have := sq_nonneg c
      nlinarith
    have h₄ : 0 ≤ Real.exp (-t*s) * (w j * T s i j) := mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (h.hω j).le (h.nonneg s hs₀.le i j))
    have h₅ := mul_le_mul_of_nonneg_left h₃ h₄
    push_cast
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (h.hω j).le (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (h.nonneg s (le_of_lt hs) i j)) (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (tailResolvent_nonneg h (le_of_lt hs) i j) _)))

/-- The singular cube is bounded on every input which gains at short heat times. -/
theorem cubic (c : ℝ) {α : ℝ} (hα : 0 < α) : ∃ d : ℝ, 0 ≤ d ∧ ∀ {k : ℕ} {w : Fin k → ℝ}
    {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {t : ℝ},
    MarkovHeatSemigroup w L T c → 1 ≤ t → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : Fin k → ℝ) (_ : ∀ i, 0 ≤ ρ i) (F : Fin k → Fin k → Ω → ℝ)
    (_ : ∀ i j, AEStronglyMeasurable (F i j) P) (_ : ∀ i j z, 0 ≤ F i j z) (q : ℕ) (_ : 2 ≤ q)
    (_ : ∀ i j, Integrable (fun z => F i j z^q) P) (B : ℝ) (_ : 0 ≤ B),
    (∀ s > 0, ∑ i, ∑ j, ρ i * (w j * T s i j) * ∫ z, F i j z^q ∂P ≤
      (B*(Real.exp (s/2) * gain s t^α))^q) →
    ∑ i, ENNReal.ofReal (ρ i) * ∫⁻ z, (∑ j, ENNReal.ofReal (w j * freeResolvent T t i j^3) *
      ENNReal.ofReal (F i j z))^q ∂P ≤ ENNReal.ofReal (d*B)^q := by
  obtain ⟨d,hd,hI⟩ := time_integral hα
  refine ⟨24*c^2*d,by positivity,?_⟩
  intro k w L T t h ht Ω _ P _ ρ hρ F hF hF₀ q hq hFi B hB hb
  let g : ℝ → ℝ := fun s => 24*c^2*(Real.exp (-t*s) * (1+s⁻¹))
  let θ : ℝ → ℝ := fun s => g s * (Real.exp (s/2) * gain s t^α)
  let X : Fin k → ℝ → Ω → ℝ≥0∞ := fun i s z => ∑ j,
    (ENNReal.ofReal (g s) * ENNReal.ofReal (w j * T s i j)) * ENNReal.ofReal (F i j z)
  have hc := h.hA₀
  have hg : Measurable fun s => ENNReal.ofReal (g s) := by unfold g; fun_prop
  have hT : ∀ i j, Measurable fun s => ENNReal.ofReal (w j * T s i j) := fun i j => by
    have := (h.continuous_p i j).measurable
    fun_prop
  have hgT : ∀ i j, Measurable fun s => ENNReal.ofReal (g s) * ENNReal.ofReal (w j * T s i j) :=
    fun i j => hg.mul (hT i j)
  have hF' : ∀ i j, AEMeasurable (fun z => ENNReal.ofReal (F i j z)) P := fun i j =>
    (hF i j).aemeasurable.ennreal_ofReal
  have hg₀ : ∀ s > 0, 0 < g s := fun s hs => by unfold g; positivity
  have hθm : Measurable fun s => ENNReal.ofReal (θ s) := by unfold θ g gain; fun_prop
  have hle : ∀ i z, ∑ j, ENNReal.ofReal (w j * freeResolvent T t i j^3) * ENNReal.ofReal (F i j z) ≤
      ∫⁻ s in Ioi (0:ℝ), X i s z := by
    intro i z
    unfold X
    rw [lintegral_finsetSum _ fun j _ => (hgT i j).mul_const _]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [lintegral_mul_const _ (hgT i j)]
    exact mul_le_mul_left (cube_kernel h ht i j) _
  have hq₁ : (1:ℝ) < q := by exact_mod_cast hq
  have hm := minkowski (P := P) (μ := volume.restrict (Ioi (0:ℝ))) hq₁
    (fun i => ENNReal.ofReal (ρ i)) (fun i => ENNReal.ofReal_ne_top) X
    (fun i z => (Finset.measurable_fun_sum _ fun j _ => (hg.mul (hT i j)).mul_const _).aemeasurable)
    (fun i => Finset.aemeasurable_fun_sum _ fun j _ =>
      ((hg.mul (hT i j)).aemeasurable.comp_snd).mul (hF' i j).comp_fst)
    (θ := fun s => ENNReal.ofReal (θ s)) hθm.aemeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      refine ⟨(ENNReal.ofReal_pos.mpr ?_).ne',ENNReal.ofReal_ne_top⟩
      exact mul_pos (hg₀ s hs) (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (gain_pos hs ht).1 _)))
    (ENNReal.ofReal B)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs₀ : (0:ℝ) < s := hs
      have hwT : ∀ i j, 0 ≤ w j * T s i j := fun i j =>
        mul_nonneg (h.hω j).le (h.nonneg s hs₀.le i j)
      have h1 : ∀ i, ∑ j, ENNReal.ofReal (w j * T s i j) = 1 := fun i => by
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hwT i j,h.markov s hs₀.le i,ENNReal.ofReal_one]
      have hX : ∀ i z, X i s z^(q:ℝ) ≤ ENNReal.ofReal (g s)^q *
          ∑ j, ENNReal.ofReal (w j * T s i j) * ENNReal.ofReal (F i j z^q) := by
        intro i z
        have : X i s z = ENNReal.ofReal (g s) *
            ∑ j, ENNReal.ofReal (w j * T s i j) * ENNReal.ofReal (F i j z) := by
          unfold X
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [this,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.rpow_natCast]
        refine mul_le_mul_right ((ENNReal.rpow_arith_mean_le_arith_mean_rpow _ _ _ (h1 i)
          hq₁.le).trans_eq ?_) _
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.rpow_natCast,ENNReal.ofReal_pow (hF₀ i j z)]
      calc
        _ ≤ ∑ i, ENNReal.ofReal (ρ i) * ∫⁻ z, ENNReal.ofReal (g s)^q *
            ∑ j, ENNReal.ofReal (w j * T s i j) * ENNReal.ofReal (F i j z^q) ∂P :=
          Finset.sum_le_sum fun i _ => mul_le_mul_right (lintegral_mono fun z => hX i z) _
        _ = ENNReal.ofReal (g s)^q * ENNReal.ofReal (∑ i, ∑ j, ρ i * (w j * T s i j) *
            ∫ z, F i j z^q ∂P) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg (mul_nonneg (hρ i) (hwT i j)) (integral_nonneg fun z => pow_nonneg (hF₀ i j z) _),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
            lintegral_finsetSum' _ fun j _ => ((hFi i j).aestronglyMeasurable.aemeasurable.ennreal_ofReal).const_mul _,
            ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (mul_nonneg (hρ i) (hwT i j))
              (integral_nonneg fun z => pow_nonneg (hF₀ i j z) _),mul_left_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← ofReal_integral_eq_lintegral_ofReal
            (hFi i j) (ae_of_all _ fun z => pow_nonneg (hF₀ i j z) _),
            ENNReal.ofReal_mul (mul_nonneg (hρ i) (hwT i j)),ENNReal.ofReal_mul (hρ i),mul_assoc]
        _ ≤ ENNReal.ofReal (g s)^q * ENNReal.ofReal ((B*(Real.exp (s/2) * gain s t^α))^q) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal (hb s hs₀)) _
        _ = _ := by
          have hn : 0 ≤ Real.exp (s/2) * gain s t^α :=
            mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (gain_pos hs₀ ht).1.le _)
          rw [ENNReal.rpow_natCast,ENNReal.ofReal_pow (mul_nonneg hB hn),← mul_pow,
            ENNReal.ofReal_mul hB]
          unfold θ
          rw [ENNReal.ofReal_mul (hg₀ s hs₀).le]
          ring)
  simp only [ENNReal.rpow_natCast] at hm
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_right (lintegral_mono fun z =>
    pow_le_pow_left' (hle i z) q) _).trans (hm.trans (pow_le_pow_left' ?_ q))
  rw [mul_comm (24*c^2*d) B,ENNReal.ofReal_mul hB]
  refine mul_le_mul_right ?_ _
  have hi := hI t ht
  have e : θ = fun s => 24*c^2*(Real.exp (-t*s) * (1+s⁻¹) * (Real.exp (s/2) * min 1 (Real.sqrt (s*t))^α)) := by
    funext s; unfold θ g gain; ring
  rw [← ofReal_integral_eq_lintegral_ofReal (by rw [e]; exact hi.1.const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (hg₀ s hs).le (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (gain_pos hs ht).1.le _)))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [e,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hi.2 (by positivity)

end Ordered.Profile.Built.Poly
end
