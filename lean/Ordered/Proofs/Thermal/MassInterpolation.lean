-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Thermal.Foundations
public import Ordered.Proofs.Thermal.PairBootstrap
public import Ordered.Proofs.Thermal.ProductGraph
public import Ordered.Proofs.Thermal.StripFlux
public import Ordered.Proofs.Thermal.ReplicaTrace

@[expose] public section
noncomputable section
namespace Ordered.Thermal

open scoped BigOperators
open MeasureTheory Filter Topology

/-! ### Part 1: High-Mass Reference Setup for Section 8.1 -/

/-- Explicit reference mass threshold above which `(4.2 / fr:input)` guarantees both
`1 - 36 λ_+ B_Γ ≥ 1 / 2` and `r_{P,v}(x) + 12 λ_x Γ(x,x) - 96 λ_x ∫ λ_y Γ(x,y)^3 dy ≥ 0`. -/
def lowMassRefThreshold (A₀ lam_max : ℝ) : ℝ :=
  max 1 (max (((28 * A₀ + 4) * (72 * lam_max + 1)) ^ 2)
             (12 * lam_max + 288 * lam_max ^ 2 * (35 * A₀ + 4)))

/-- From `(4.2 / fr:input)` (`|Γ - C_v| ≤ 1` and `∑ ω_y Γ(x,y) ≤ 2 / v`) on any finite weighted
graph with `MarkovHeatSemigroup ω L p A₀`, for `v ≥ lowMassRefThreshold A₀ lam_max` the zero-field
reference pair `Γ` satisfies `wL2Sq ω (Γ x) ≤ B_Γ` with `1 / 2 ≤ 1 - 36 * lam_max * B_Γ` and
nonnegative effective third-moment linear coefficient at every vertex `x`. -/
theorem fr_low_reference_setup {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {ω : Ω → ℝ} {L : Ω → Ω → ℝ} {p : ℝ → Ω → Ω → ℝ} {A₀ lam_max v : ℝ}
    (hp : MarkovHeatSemigroup ω L p A₀)
    {lam : Ω → ℝ}
    (hlam0 : ∀ x, 0 ≤ lam x) (hlam_max : ∀ x, lam x ≤ lam_max) (hlam_pos : 0 ≤ lam_max)
    {Γ : Ω → Ω → ℝ}
    (hΓ_nonneg : ∀ x y, 0 ≤ Γ x y)
    (hinput_sup : ∀ x y, |Γ x y - freeResolvent p v x y| ≤ 1)
    (hinput_row : ∀ x, ∑ y, ω y * Γ x y ≤ 2 / v)
    (hv : lowMassRefThreshold A₀ lam_max ≤ v) :
    let B_Γ := (28 * A₀ + 4) * (Real.sqrt v)⁻¹
    let r_ref := refBareMass ω (freeResolvent p v) v lam (fun _ => 0)
    0 ≤ B_Γ ∧
    (∀ x, wL2Sq ω (Γ x) ≤ B_Γ) ∧
    (1 : ℝ) / 2 ≤ 1 - 36 * lam_max * B_Γ ∧
    (∀ x, 0 ≤ r_ref x + 12 * lam x * Γ x x -
      96 * lam x * ∑ y, ω y * lam y * (Γ x y) ^ 3) := by
  intro B_Γ r_ref
  have hv1 : 1 ≤ v := (le_max_left _ _).trans hv
  have hv0 : 0 < v := zero_lt_one.trans_le hv1
  have hsq_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
  have hsq_ge1 : 1 ≤ Real.sqrt v := Real.one_le_sqrt.mpr hv1
  have hinv_le1 : (Real.sqrt v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq_ge1
  have hA₀ : 0 < A₀ := hp.hA₀
  have hBΓ_nonneg : 0 ≤ B_Γ := by dsimp [B_Γ]; positivity
  let Cv := freeResolvent p v
  have hΓ_L2 : ∀ x, wL2Sq ω (Γ x) ≤ B_Γ := by
    intro x
    have hC_L2 := freeResolvent_row_L2 hp hv1 x
    have h1 : wL2Sq ω (Γ x) ≤
        4 * wL2Sq ω (Cv x) + 2 * (∑ y, ω y * Γ x y) := by
      unfold wL2Sq
      have hpt : ∀ y, ω y * (Γ x y) ^ 2 ≤
          ω y * (4 * (Cv x y) ^ 2 + 2 * Γ x y) := fun y =>
        mul_le_mul_of_nonneg_left
          (gamma_sq_le_four_c_sq_add_two (hΓ_nonneg x y) (freeResolvent_nonneg hp x y)
            ((le_abs_self _).trans (hinput_sup x y)))
          (hp.hω y).le
      refine (Finset.sum_le_sum fun y _ => hpt y).trans (le_of_eq ?_)
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    have h2v : 2 / v ≤ 2 * (Real.sqrt v)⁻¹ := by
      have hv_eq : v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt hv0.le).symm
      rw [div_le_iff₀ hv0]
      nth_rw 2 [hv_eq]
      have hcanc : 2 * (Real.sqrt v)⁻¹ * (Real.sqrt v * Real.sqrt v) = 2 * Real.sqrt v := by
        field_simp [hsq_pos.ne']
      rw [hcanc]; linarith
    dsimp [B_Γ]
    dsimp [Cv] at h1
    linarith [hinput_row x]
  have hsmall_B : (1 : ℝ) / 2 ≤ 1 - 36 * lam_max * B_Γ := by
    have hv_sq : ((28 * A₀ + 4) * (72 * lam_max + 1)) ^ 2 ≤ v :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hv
    have h0_lhs : 0 ≤ (28 * A₀ + 4) * (72 * lam_max + 1) := by positivity
    have hsq_lb : (28 * A₀ + 4) * (72 * lam_max + 1) ≤ Real.sqrt v := by
      rw [← Real.sqrt_sq h0_lhs]; exact Real.sqrt_le_sqrt hv_sq
    have hB_ub : B_Γ ≤ 1 / (72 * lam_max + 1) := by
      dsimp [B_Γ]
      rw [mul_inv_le_iff₀ hsq_pos, one_div]
      have hpos72 : 0 < 72 * lam_max + 1 := by positivity
      calc 28 * A₀ + 4
          = (72 * lam_max + 1)⁻¹ * ((28 * A₀ + 4) * (72 * lam_max + 1)) := by
            field_simp [hpos72.ne']
        _ ≤ (72 * lam_max + 1)⁻¹ * Real.sqrt v :=
            mul_le_mul_of_nonneg_left hsq_lb (inv_nonneg.mpr hpos72.le)
    have h36 : 36 * lam_max * B_Γ ≤ (1 : ℝ) / 2 := by
      have hpos72 : 0 < 72 * lam_max + 1 := by positivity
      calc 36 * lam_max * B_Γ
          ≤ 36 * lam_max * (1 / (72 * lam_max + 1)) :=
            mul_le_mul_of_nonneg_left hB_ub (by positivity)
        _ ≤ (1 : ℝ) / 2 := by
            rw [mul_one_div, div_le_div_iff₀ hpos72 zero_lt_two]
            linarith
    linarith
  refine ⟨hBΓ_nonneg, hΓ_L2, hsmall_B, ?_⟩
  intro x
  dsimp [r_ref]; unfold refBareMass
  have hv_pot : 12 * lam_max + 288 * lam_max ^ 2 * (35 * A₀ + 4) ≤ v :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hv
  have hdiag : - (12 * lam_max) ≤ 12 * lam x * (Γ x x - Cv x x) := by
    have h1 : -1 ≤ Γ x x - Cv x x := (abs_le.mp (hinput_sup x x)).1
    have h2 : - (12 * lam x) ≤ 12 * lam x * (Γ x x - Cv x x) := by nlinarith [hlam0 x]
    linarith [hlam_max x]
  have hcube : 96 * lam x *
      ((∑ y, ω y * lam y * (Γ x y) ^ 3) - (∑ y, ω y * lam y * (Cv x y) ^ 3)) ≤
      288 * lam_max ^ 2 * (35 * A₀ + 4) := by
    rw [← Finset.sum_sub_distrib]
    have hsum_le : (∑ y, (ω y * lam y * (Γ x y) ^ 3 - ω y * lam y * (Cv x y) ^ 3)) ≤
        3 * lam_max * (wL2Sq ω (Γ x) + wL2Sq ω (Cv x)) := by
      unfold wL2Sq
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      let a := Γ x y
      let c := Cv x y
      have ha0 : 0 ≤ a := hΓ_nonneg x y
      have hc0 : 0 ≤ c := freeResolvent_nonneg hp x y
      have hcub : |a ^ 3 - c ^ 3| ≤ 3 * (a ^ 2 + c ^ 2) := by
        have hfac : a ^ 3 - c ^ 3 = (a - c) * (a ^ 2 + a * c + c ^ 2) := by ring
        have hp2 : 0 ≤ a ^ 2 + a * c + c ^ 2 := by nlinarith
        have hle3 : a ^ 2 + a * c + c ^ 2 ≤ 3 * (a ^ 2 + c ^ 2) := by
          nlinarith [sq_nonneg (a - c), sq_nonneg a, sq_nonneg c]
        rw [hfac, abs_mul, abs_of_nonneg hp2]
        calc |a - c| * (a ^ 2 + a * c + c ^ 2)
            ≤ 1 * (3 * (a ^ 2 + c ^ 2)) :=
              mul_le_mul (hinput_sup x y) hle3 hp2 zero_le_one
          _ = 3 * (a ^ 2 + c ^ 2) := one_mul _
      have hw0 : 0 ≤ ω y := (hp.hω y).le
      calc ω y * lam y * a ^ 3 - ω y * lam y * c ^ 3
          = ω y * lam y * (a ^ 3 - c ^ 3) := by ring
        _ ≤ ω y * lam y * |a ^ 3 - c ^ 3| :=
            mul_le_mul_of_nonneg_left (le_abs_self (a ^ 3 - c ^ 3))
              (mul_nonneg hw0 (hlam0 y))
        _ ≤ (ω y * lam_max) * (3 * (a ^ 2 + c ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hlam_max y) hw0) hcub
              (abs_nonneg _) (mul_nonneg hw0 hlam_pos)
        _ = 3 * lam_max * (ω y * a ^ 2 + ω y * c ^ 2) := by ring
    have hL2_tot : wL2Sq ω (Γ x) + wL2Sq ω (Cv x) ≤ 35 * A₀ + 4 := by
      have h1 : wL2Sq ω (Γ x) ≤ 28 * A₀ + 4 := by
        have := hΓ_L2 x; dsimp [B_Γ] at this
        nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ 28 * A₀ + 4) hinv_le1]
      have h2 : wL2Sq ω (Cv x) ≤ 7 * A₀ := by
        have := freeResolvent_row_L2 hp hv1 x
        nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ 7 * A₀) hinv_le1]
      linarith
    have hsum_le' : (∑ y, (ω y * lam y * (Γ x y) ^ 3 - ω y * lam y * (Cv x y) ^ 3)) ≤
        3 * lam_max * (35 * A₀ + 4) :=
      hsum_le.trans (mul_le_mul_of_nonneg_left hL2_tot (by positivity))
    calc 96 * lam x * ∑ y, (ω y * lam y * (Γ x y) ^ 3 - ω y * lam y * (Cv x y) ^ 3)
        ≤ 96 * lam x * (3 * lam_max * (35 * A₀ + 4)) :=
          mul_le_mul_of_nonneg_left hsum_le' (mul_nonneg (by norm_num) (hlam0 x))
      _ ≤ 96 * lam_max * (3 * lam_max * (35 * A₀ + 4)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hlam_max x) (by norm_num)) (by positivity)
      _ = 288 * lam_max ^ 2 * (35 * A₀ + 4) := by ring
  linarith

/-! ### Part 2: Uniform-Field Mean Bound and Maximum ODE (`M(a) ≤ 2 M(0)`) -/

/-- Uniform positive external field `h` chosen so `a₀ M(0) / h ≤ 1 / 2` uniformly. -/
def lowMassField (lam_min a₀ : ℝ) : ℝ :=
  max 1 (4 * a₀ ^ 3 / lam_min)

/-- At `a = 0`, the third-moment equation of motion bound (`[J, Theorem 3.1]` at a site maximizing
`m_x(0)` where `(L m)(x) ≥ 0`) yields `M0 ^ 3 ≤ h / (2 * lam_min)` and `a₀ * M0 / h ≤ 1 / 2`
for `h = lowMassField lam_min a₀`. -/
theorem fr_low_mean_zero_bound
    {lam_min lam_max lam_x B_Γ V_ref a₀ M0 : ℝ}
    (hlam_min : 0 < lam_min) (hlam_x : lam_min ≤ lam_x)
    (ha₀ : 0 ≤ a₀) (hM0 : 0 ≤ M0) (hV_ref : 0 ≤ V_ref)
    (hB_small : (1 : ℝ) / 2 ≤ 1 - 36 * lam_max * B_Γ)
    (heom : V_ref * M0 + 4 * lam_x * (1 - 36 * lam_max * B_Γ) * M0 ^ 3 ≤
      lowMassField lam_min a₀) :
    let h := lowMassField lam_min a₀
    0 < h ∧ M0 ^ 3 ≤ h / (2 * lam_min) ∧ a₀ * M0 / h ≤ (1 : ℝ) / 2 := by
  intro h
  have hh1 : 1 ≤ h := le_max_left _ _
  have hh_pos : 0 < h := zero_lt_one.trans_le hh1
  have hh_a0 : 4 * a₀ ^ 3 / lam_min ≤ h := le_max_right _ _
  have hM3_le : 2 * lam_min * M0 ^ 3 ≤ h := by
    have hV0 : 0 ≤ V_ref * M0 := mul_nonneg hV_ref hM0
    have hcoef : (1 / 2) * lam_min ≤ lam_x * (1 - 36 * lam_max * B_Γ) := by
      calc (1 / 2) * lam_min
          ≤ (1 - 36 * lam_max * B_Γ) * lam_x :=
            mul_le_mul hB_small hlam_x hlam_min.le (by linarith)
        _ = lam_x * (1 - 36 * lam_max * B_Γ) := mul_comm _ _
    have hcM3 : 2 * lam_min * M0 ^ 3 ≤ 4 * lam_x * (1 - 36 * lam_max * B_Γ) * M0 ^ 3 := by
      have hM0_3 : 0 ≤ M0 ^ 3 := pow_nonneg hM0 3
      calc 2 * lam_min * M0 ^ 3
          = 4 * ((1 / 2) * lam_min) * M0 ^ 3 := by ring
        _ ≤ 4 * (lam_x * (1 - 36 * lam_max * B_Γ)) * M0 ^ 3 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcoef (by norm_num)) hM0_3
        _ = 4 * lam_x * (1 - 36 * lam_max * B_Γ) * M0 ^ 3 := by ring
    linarith
  have hM3_div : M0 ^ 3 ≤ h / (2 * lam_min) :=
    (le_div_iff₀ (mul_pos zero_lt_two hlam_min)).mpr (by linarith)
  refine ⟨hh_pos, hM3_div, ?_⟩
  -- Prove 2 * a₀ * M0 ≤ h by comparing cubes
  have hcube_le : (2 * a₀ * M0) ^ 3 ≤ h ^ 3 := by
    have hh2_le_h3 : h ^ 2 ≤ h ^ 3 := by
      calc h ^ 2 = h ^ 2 * 1 := (mul_one _).symm
        _ ≤ h ^ 2 * h := mul_le_mul_of_nonneg_left hh1 (sq_nonneg h)
        _ = h ^ 3 := by ring
    calc (2 * a₀ * M0) ^ 3
        = 8 * a₀ ^ 3 * M0 ^ 3 := by ring
      _ ≤ 8 * a₀ ^ 3 * (h / (2 * lam_min)) :=
          mul_le_mul_of_nonneg_left hM3_div (by positivity)
      _ = (4 * a₀ ^ 3 / lam_min) * h := by ring
      _ ≤ h * h := mul_le_mul_of_nonneg_right hh_a0 hh_pos.le
      _ = h ^ 2 := (sq h).symm
      _ ≤ h ^ 3 := hh2_le_h3
  have h2aM : 2 * a₀ * M0 ≤ h := by
    by_contra hgt
    have hlt : h < 2 * a₀ * M0 := lt_of_not_ge hgt
    have hdiff : (2 * a₀ * M0) ^ 3 - h ^ 3 =
        (2 * a₀ * M0 - h) * ((2 * a₀ * M0) ^ 2 + (2 * a₀ * M0) * h + h ^ 2) := by ring
    have hpos1 : 0 < 2 * a₀ * M0 - h := sub_pos.mpr hlt
    have hpos2 : 0 < (2 * a₀ * M0) ^ 2 + (2 * a₀ * M0) * h + h ^ 2 := by positivity
    nlinarith
  exact (div_le_iff₀ hh_pos).mpr (by linarith)

/-- **Uniform-Field Maximum Mean Differential Inequality (`M(a) ≤ 2 M(0)`)**:
If each site mean `m_x(a) ≥ 0` on `[0, a₀]` satisfies `m_x(0) ≤ M0` (`a₀ M0 / h ≤ 1 / 2`) and
`∂_a m_x(a) ≤ M_a m_x(a) / h` whenever `∀ y, m_y(a) ≤ M_a`, then `m_x(a) ≤ 2 M0` for all
`a ∈ [0, a₀]` and all `x : Ω`! -/
theorem fr_low_mean_max_ode {Ω : Type*} [Fintype Ω]
    {a₀ h M0 : ℝ} (ha₀ : 0 ≤ a₀) (hh : 0 < h) (hM0 : 0 ≤ M0)
    (hsmall : a₀ * M0 / h ≤ (1 : ℝ) / 2)
    {m m' : ℝ → Ω → ℝ}
    (hm_nonneg : ∀ a ∈ Set.Icc (0 : ℝ) a₀, ∀ x, 0 ≤ m a x)
    (hm0 : ∀ x, m 0 x ≤ M0)
    (hm_cont : ∀ x, ContinuousOn (fun a => m a x) (Set.Icc 0 a₀))
    (hm_deriv : ∀ a ∈ Set.Ioo (0 : ℝ) a₀, ∀ x, HasDerivAt (fun r => m r x) (m' a x) a)
    (hm'_bound : ∀ a ∈ Set.Ioo (0 : ℝ) a₀, ∀ x,
      ∀ M_a : ℝ, (∀ y, m a y ≤ M_a) → m' a x ≤ M_a * m a x / h) :
    ∀ a ∈ Set.Icc (0 : ℝ) a₀, ∀ x : Ω, m a x ≤ 2 * M0 := by
  intro a₁ ha₁ x₁
  by_contra hgt
  have hgt' : 2 * M0 < m a₁ x₁ := lt_of_not_ge hgt
  have hU : (Finset.univ : Finset Ω).Nonempty := ⟨x₁, Finset.mem_univ x₁⟩
  let η := m a₁ x₁ - 2 * M0
  have hη : 0 < η := sub_pos.mpr hgt'
  let ε := min (h / (4 * (a₀ + 1))) ((η / 4) / (1 + (2 * M0 + η) * (a₀ / h)))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact lt_min (by positivity) (by positivity)
  have hε_le1 : ε ≤ h / (4 * (a₀ + 1)) := min_le_left _ _
  have hε_le2 : ε ≤ (η / 4) / (1 + (2 * M0 + η) * (a₀ / h)) := min_le_right _ _
  let denom : ℝ → ℝ := fun a => 1 - a * ((M0 + ε) / h)
  have hdenom_lb : ∀ a ∈ Set.Icc (0 : ℝ) a₀, (1 : ℝ) / 4 ≤ denom a := by
    intro a ha
    dsimp [denom]
    have ha_le : a * ((M0 + ε) / h) ≤ a₀ * (M0 / h) + a₀ * (ε / h) := by
      have h1 : a * ((M0 + ε) / h) ≤ a₀ * ((M0 + ε) / h) :=
        mul_le_mul_of_nonneg_right ha.2 (by positivity)
      linarith [show a₀ * ((M0 + ε) / h) = a₀ * (M0 / h) + a₀ * (ε / h) by ring]
    have h1 : a₀ * (M0 / h) ≤ (1 : ℝ) / 2 := by
      simpa [mul_div_assoc] using hsmall
    have h2 : a₀ * (ε / h) ≤ (1 : ℝ) / 4 := by
      calc a₀ * (ε / h)
          ≤ a₀ * ((h / (4 * (a₀ + 1))) / h) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hε_le1 hh.le) ha₀
        _ = a₀ / (4 * (a₀ + 1)) := by field_simp [hh.ne']
        _ ≤ (1 : ℝ) / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    linarith
  have hdenom_pos : ∀ a ∈ Set.Icc (0 : ℝ) a₀, 0 < denom a :=
    fun a ha => (by norm_num : (0 : ℝ) < 1 / 4).trans_le (hdenom_lb a ha)
  let ψ : ℝ → ℝ := fun a => (M0 + ε) / denom a
  have hψ_pos : ∀ a ∈ Set.Icc (0 : ℝ) a₀, 0 < ψ a :=
    fun a ha => div_pos (by linarith) (hdenom_pos a ha)
  have hψ_deriv : ∀ a ∈ Set.Icc (0 : ℝ) a₀, HasDerivAt ψ ((ψ a) ^ 2 / h) a := by
    intro a ha
    have hd_den : HasDerivAt denom (- ((M0 + ε) / h)) a :=
      hasDerivAt_fn_congr
        ((hasDerivAt_const a (1 : ℝ)).sub ((hasDerivAt_id a).mul_const ((M0 + ε) / h)))
        (fun u => by simp [denom]) (by ring)
    have hd_div := (hasDerivAt_const a (M0 + ε)).div hd_den (hdenom_pos a ha).ne'
    refine hd_div.congr_deriv ?_
    dsimp [ψ]
    field_simp [(hdenom_pos a ha).ne', hh.ne']
    ring
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 a₀) :=
    fun a ha => (hψ_deriv a ha).continuousAt.continuousWithinAt
  -- Check ψ(a₁) < m a₁ x₁
  have hψ_a1_lt : ψ a₁ < m a₁ x₁ := by
    have hma1 : m a₁ x₁ = 2 * M0 + η := by dsimp [η]; ring
    rw [hma1]
    dsimp [ψ]
    rw [div_lt_iff₀ (hdenom_pos a₁ ha₁)]
    have hden_a1 : (1 : ℝ) / 2 - (a₀ / h) * ε ≤ denom a₁ := by
      dsimp [denom]
      have h1 : a₁ * ((M0 + ε) / h) ≤ a₀ * ((M0 + ε) / h) :=
        mul_le_mul_of_nonneg_right ha₁.2 (by positivity)
      have h2 : a₀ * ((M0 + ε) / h) = a₀ * M0 / h + (a₀ / h) * ε := by ring
      linarith
    have hmul_den : (2 * M0 + η) * ((1 : ℝ) / 2 - (a₀ / h) * ε) ≤ (2 * M0 + η) * denom a₁ :=
      mul_le_mul_of_nonneg_left hden_a1 (by positivity)
    have hε_prod : ε * (1 + (2 * M0 + η) * (a₀ / h)) ≤ η / 4 :=
      (le_div_iff₀ (by positivity)).mp hε_le2
    linarith
  -- Continuous gap function g(a) = sup'_x (m a x - ψ a) on [0, a₀]
  let g : ℝ → ℝ := fun a => Finset.univ.sup' hU (fun x => m a x - ψ a)
  have hg_cont : ContinuousOn g (Set.Icc 0 a₀) :=
    continuousOn_finset_sup'_fn Finset.univ hU fun x _ => (hm_cont x).sub hψ_cont
  have hg0 : g 0 ≤ - ε := by
    dsimp [g]
    refine Finset.sup'_le hU _ fun x _ => ?_
    have hψ0 : ψ 0 = M0 + ε := by dsimp [ψ, denom]; simp
    rw [hψ0]; linarith [hm0 x]
  have hga1 : 0 < g a₁ := by
    have hle : m a₁ x₁ - ψ a₁ ≤ g a₁ :=
      Finset.le_sup' (fun x => m a₁ x - ψ a₁) (Finset.mem_univ x₁)
    linarith
  -- Clamp ℝ onto [0, a₁] ⊆ [0, a₀] to obtain a closed hitting set S
  let clamp : ℝ → ℝ := fun a => (0 : ℝ) ⊔ (a₁ ⊓ a)
  have hclamp_cont : Continuous clamp :=
    continuous_const.sup (continuous_const.inf continuous_id)
  have hclamp_mem1 : ∀ a : ℝ, clamp a ∈ Set.Icc (0 : ℝ) a₁ :=
    fun a => ⟨le_sup_left, sup_le ha₁.1 inf_le_left⟩
  have hclamp_mem0 : ∀ a : ℝ, clamp a ∈ Set.Icc (0 : ℝ) a₀ :=
    fun a => ⟨(hclamp_mem1 a).1, (hclamp_mem1 a).2.trans ha₁.2⟩
  have hclamp_id : ∀ {a : ℝ}, a ∈ Set.Icc (0 : ℝ) a₁ → clamp a = a := by
    intro a ha; dsimp [clamp]
    rw [inf_eq_right.mpr ha.2, sup_eq_right.mpr ha.1]
  let g_ext : ℝ → ℝ := g ∘ clamp
  have hg_ext_cont : Continuous g_ext :=
    hg_cont.comp_continuous hclamp_cont hclamp_mem0
  let S : Set ℝ := Set.Icc (0 : ℝ) a₁ ∩ {a : ℝ | 0 ≤ g_ext a}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le continuous_const hg_ext_cont)
  have hS_ne : S.Nonempty := by
    refine ⟨a₁, ⟨ha₁.1, le_rfl⟩, ?_⟩
    change 0 ≤ g (clamp a₁)
    rw [hclamp_id ⟨ha₁.1, le_rfl⟩]
    exact hga1.le
  have hS_bdd : BddBelow S := ⟨0, fun a ha => ha.1.1⟩
  let a_star := sInf S
  have ha_star_mem : a_star ∈ S := by
    have hcl := csInf_mem_closure hS_ne hS_bdd
    rwa [hS_closed.closure_eq] at hcl
  have ha_star_Icc1 : a_star ∈ Set.Icc (0 : ℝ) a₁ := ha_star_mem.1
  have ha_star_Icc0 : a_star ∈ Set.Icc (0 : ℝ) a₀ :=
    ⟨ha_star_Icc1.1, ha_star_Icc1.2.trans ha₁.2⟩
  have hga_star : 0 ≤ g a_star := by
    have h1 : 0 ≤ g_ext a_star := ha_star_mem.2
    change 0 ≤ g (clamp a_star) at h1
    rwa [hclamp_id ha_star_Icc1] at h1
  have ha_star_pos : 0 < a_star := by
    rcases eq_or_lt_of_le ha_star_Icc1.1 with h0 | hpos
    · rw [← h0] at hga_star
      linarith
    · exact hpos
  -- Pick x_* attaining g(a_star) ≥ 0
  obtain ⟨x_star, _, hx_star_eq⟩ :=
    Finset.exists_mem_eq_sup' hU (fun x => m a_star x - ψ a_star)
  have hx_star_nonneg : 0 ≤ m a_star x_star - ψ a_star := by
    dsimp [g] at hga_star
    rwa [hx_star_eq] at hga_star
  -- Apply MVT to (m · x_star - ψ) on [0, a_star]
  have hsub_cont : ContinuousOn (fun a => m a x_star - ψ a) (Set.Icc 0 a_star) :=
    ((hm_cont x_star).sub hψ_cont).mono (Set.Icc_subset_Icc_right ha_star_Icc0.2)
  have hsub_deriv : ∀ a ∈ Set.Ioo (0 : ℝ) a_star,
      HasDerivAt (fun r => m r x_star - ψ r) (m' a x_star - (ψ a) ^ 2 / h) a := by
    intro a ha
    have ha_Ioo : a ∈ Set.Ioo (0 : ℝ) a₀ := ⟨ha.1, ha.2.trans_le ha_star_Icc0.2⟩
    have ha_Icc : a ∈ Set.Icc (0 : ℝ) a₀ := ⟨ha.1.le, ha_Ioo.2.le⟩
    exact hasDerivAt_fn_congr ((hm_deriv a ha_Ioo x_star).sub (hψ_deriv a ha_Icc))
      (fun r => by simp) rfl
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope
    (fun a => m a x_star - ψ a) (fun a => m' a x_star - (ψ a) ^ 2 / h)
    ha_star_pos hsub_cont hsub_deriv
  -- Since ξ < a_star = sInf S and ξ ∈ [0, a₁], ξ ∉ S, so g(ξ) < 0 and ∀ y, m ξ y ≤ ψ ξ
  have hξ_Icc1 : ξ ∈ Set.Icc (0 : ℝ) a₁ := ⟨hξ.1.le, hξ.2.le.trans ha_star_Icc1.2⟩
  have hξ_Ioo0 : ξ ∈ Set.Ioo (0 : ℝ) a₀ := ⟨hξ.1, hξ.2.trans_le ha_star_Icc0.2⟩
  have hξ_Icc0 : ξ ∈ Set.Icc (0 : ℝ) a₀ := ⟨hξ.1.le, hξ_Ioo0.2.le⟩
  have hξ_not_S : ξ ∉ S := fun hmem => not_lt_of_ge (csInf_le hS_bdd hmem) hξ.2
  have hgξ_neg : g ξ < 0 := by
    by_contra hge
    have hge0 : 0 ≤ g ξ := le_of_not_gt hge
    refine hξ_not_S ⟨hξ_Icc1, ?_⟩
    change 0 ≤ g (clamp ξ)
    rwa [hclamp_id hξ_Icc1]
  have hmξ_le : ∀ y : Ω, m ξ y ≤ ψ ξ := by
    intro y
    have hle : m ξ y - ψ ξ ≤ g ξ :=
      Finset.le_sup' (fun z => m ξ z - ψ ξ) (Finset.mem_univ y)
    linarith
  have hm'_le : m' ξ x_star ≤ (ψ ξ) ^ 2 / h := by
    have h1 := hm'_bound ξ hξ_Ioo0 x_star (ψ ξ) hmξ_le
    refine h1.trans ?_
    refine div_le_div_of_nonneg_right ?_ hh.le
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hmξ_le x_star) (hψ_pos ξ hξ_Icc0).le
  have hslope_nonpos : ((m a_star x_star - ψ a_star) - (m 0 x_star - ψ 0)) / (a_star - 0) ≤ 0 := by
    rw [← hmvt]; linarith
  have hnum_nonpos : (m a_star x_star - ψ a_star) - (m 0 x_star - ψ 0) ≤ 0 := by
    by_contra hpos
    have : 0 < ((m a_star x_star - ψ a_star) - (m 0 x_star - ψ 0)) / (a_star - 0) :=
      div_pos (lt_of_not_ge hpos) (by linarith)
    linarith
  have h0_neg : m 0 x_star - ψ 0 ≤ - ε := by
    have hψ0 : ψ 0 = M0 + ε := by dsimp [ψ, denom]; simp
    rw [hψ0]; linarith [hm0 x_star]
  linarith

/-! ### Part 3: Gaussian-Observation Row `L^2` Bound and `(8.1 / fr:low)` Diagonal Comparison -/

/-- **Gaussian-Observation Connected Pair Row `L^2` Bound**:
From `0 ≤ C x y`, symmetry of `C`, row sum `∑ y, ω y * C x y ≤ R_C` (so `‖C‖_{2→2} ≤ R_C` by
`schur_L2_le`), and Gaussian-observation total covariance `C x y ≤ Γ x y + a * ∑ z, ω z * Γ x z * C z y`
with `0 ≤ a ≤ a₀` and `wL2Sq ω (Γ x) ≤ B_Γ`, every row of `C` satisfies
`wL2 ω (C x) ≤ √B_Γ * (1 + a₀ * R_C)`! -/
theorem fr_low_cov_row_L2 {Ω : Type*} [Fintype Ω]
    {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x)
    {Γ C : Ω → Ω → ℝ} {B_Γ R_C a a₀ : ℝ}
    (hB_Γ : 0 ≤ B_Γ) (hR_C : 0 ≤ R_C)
    (ha0 : 0 ≤ a) (haa₀ : a ≤ a₀)
    (hΓ_nonneg : ∀ x y, 0 ≤ Γ x y)
    (hΓ_L2 : ∀ x, wL2Sq ω (Γ x) ≤ B_Γ)
    (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_symm : ∀ x y, C x y = C y x)
    (hC_row : ∀ x, ∑ y, ω y * C x y ≤ R_C)
    (htot_cov : ∀ x y, C x y ≤ Γ x y + a * ∑ z, ω z * Γ x z * C z y)
    (x : Ω) :
    wL2 ω (C x) ≤ Real.sqrt B_Γ * (1 + a₀ * R_C) := by
  have hC_col : ∀ z, ∑ y, ω y * C y z ≤ R_C := by
    intro z
    have : (∑ y, ω y * C y z) = ∑ y, ω y * C z y :=
      Finset.sum_congr rfl fun y _ => by rw [hC_symm y z]
    rw [this]; exact hC_row z
  -- Rewrite ∑ z, ω z * Γ x z * C z y = kAct ω C (Γ x) y using symmetry of C
  have hpt : ∀ y, |C x y| ≤ Γ x y + a * kAct ω C (Γ x) y := by
    intro y
    rw [abs_of_nonneg (hC_nonneg x y)]
    refine (htot_cov x y).trans (le_of_eq ?_)
    congr 2
    unfold kAct
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hC_symm z y]; ring
  have hmono := wL2_mono hω hpt
  have htri := wL2_add_le hω (Γ x) (fun y => a * kAct ω C (Γ x) y)
  have hscale : wL2 ω (fun y => a * kAct ω C (Γ x) y) = a * wL2 ω (kAct ω C (Γ x)) := by
    unfold wL2 wL2Sq
    have : (∑ y, ω y * (a * kAct ω C (Γ x) y) ^ 2) =
        a ^ 2 * (∑ y, ω y * (kAct ω C (Γ x) y) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha0]
  have hschur := schur_L2_le hω hC_nonneg hR_C hR_C hC_row hC_col (Γ x)
  rw [Real.sqrt_mul_self hR_C] at hschur
  have hΓ_norm : wL2 ω (Γ x) ≤ Real.sqrt B_Γ := Real.sqrt_le_sqrt (hΓ_L2 x)
  calc wL2 ω (C x)
      ≤ wL2 ω (Γ x) + a * wL2 ω (kAct ω C (Γ x)) := by
        rw [← hscale]; exact hmono.trans htri
    _ ≤ wL2 ω (Γ x) + a * (R_C * wL2 ω (Γ x)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hschur ha0)
    _ = wL2 ω (Γ x) * (1 + a * R_C) := by ring
    _ ≤ Real.sqrt B_Γ * (1 + a₀ * R_C) :=
        mul_le_mul hΓ_norm
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right haa₀ hR_C))
          (by positivity) (Real.sqrt_nonneg _)

/-- Explicit uniform constant `C_{a₀}` in `(8.1 / fr:low)`: depends ONLY on `(lam_min, B_Γ, a₀)`
and is completely independent of the graph `Ω`, weights `ω`, period `P`, and `ε`! -/
def lowMassDiagConst (lam_min B_Γ a₀ : ℝ) : ℝ :=
  (1 + lowMassField lam_min a₀ / (2 * lam_min)) +
    a₀ * (4 * max 0 B_Γ + 8 / lam_min)

/-- **Section 8.1 Low-Mass Diagonal Comparison (`(8.1 / fr:low)`)**:
Combining `fr_low_mean_zero_bound`, `fr_low_mean_max_ode`, `fr_low_cov_row_L2`, integration of
the two-copy Lebowitz second-moment derivative bound on `[0, a₀]`, GHS at `a = 0`, and Griffiths
removal of the uniform field `h = lowMassField lam_min a₀`, for any bare mass profile `r̃` with
`0 ≤ r_{P,v} - r̃ ≤ a₀` the zero-field pair `G̃` satisfies:
`0 ≤ G̃(x,x) - Γ(x,x) ≤ lowMassDiagConst lam_min B_Γ a₀` uniformly over all vertices `x : Ω`! -/
theorem fr_low_diagonal_bound {Ω : Type*} [Fintype Ω]
    {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x)
    {lam_min lam_max B_Γ a₀ : ℝ}
    (hlam_min : 0 < lam_min) (ha₀ : 0 ≤ a₀)
    (hB_Γ0 : 0 ≤ B_Γ)
    (hB_small : (1 : ℝ) / 2 ≤ 1 - 36 * lam_max * B_Γ)
    {Γ G_tilde : Ω → Ω → ℝ}
    (hΓ_nonneg : ∀ x y, 0 ≤ Γ x y)
    (hΓ_L2 : ∀ x, wL2Sq ω (Γ x) ≤ B_Γ)
    -- Uniform-field family (m a, C a, E2 a) at field h = lowMassField lam_min a₀ for a ∈ [0, a₀]
    {m m' E2 E2' : ℝ → Ω → ℝ}
    {C : ℝ → Ω → Ω → ℝ}
    {M0 V_ref lam_star : ℝ}
    (hM0 : 0 ≤ M0) (hV_ref : 0 ≤ V_ref) (hlam_star : lam_min ≤ lam_star)
    (heom0 : V_ref * M0 + 4 * lam_star * (1 - 36 * lam_max * B_Γ) * M0 ^ 3 ≤
      lowMassField lam_min a₀)
    (hm_nonneg : ∀ a ∈ Set.Icc (0 : ℝ) a₀, ∀ x, 0 ≤ m a x)
    (hm0 : ∀ x, m 0 x ≤ M0)
    (hm_cont : ∀ x, ContinuousOn (fun a => m a x) (Set.Icc 0 a₀))
    (hm_deriv : ∀ a ∈ Set.Ioo (0 : ℝ) a₀, ∀ x, HasDerivAt (fun r => m r x) (m' a x) a)
    (hC_nonneg : ∀ a ∈ Set.Icc (0 : ℝ) a₀, ∀ x y, 0 ≤ C a x y)
    (hC_symm : ∀ a ∈ Set.Icc (0 : ℝ) a₀, ∀ x y, C a x y = C a y x)
    -- Griffiths + GHS mean derivative and concavity row bound ∂_h m_x ≤ m_x / h
    (hm'_le_cov : ∀ a ∈ Set.Ioo (0 : ℝ) a₀, ∀ x,
      m' a x ≤ ∑ y, ω y * C a x y * m a y)
    (hC_row_le_m : ∀ a ∈ Set.Icc (0 : ℝ) a₀, ∀ x,
      ∑ y, ω y * C a x y ≤ m a x / lowMassField lam_min a₀)
    -- Gaussian-observation total covariance bound
    (htot_cov : ∀ a ∈ Set.Icc (0 : ℝ) a₀, ∀ x y,
      C a x y ≤ Γ x y + a * ∑ z, ω z * Γ x z * C a z y)
    -- Two-copy Lebowitz second-moment derivative bound
    (hE2_cont : ∀ x, ContinuousOn (fun a => E2 a x) (Set.Icc 0 a₀))
    (hE2_deriv : ∀ a ∈ Set.Ioo (0 : ℝ) a₀, ∀ x, HasDerivAt (fun r => E2 r x) (E2' a x) a)
    (hE2'_le : ∀ a ∈ Set.Ioo (0 : ℝ) a₀, ∀ x,
      E2' a x ≤ ∑ y, ω y * ((C a x y) ^ 2 + 2 * m a x * m a y * C a x y))
    -- GHS at a = 0 and Griffiths comparisons Γ(x,x) ≤ G̃(x,x) ≤ E_{a₀, h}[X_x^2]
    (hghs0 : ∀ x, E2 0 x ≤ Γ x x + M0 ^ 2)
    (hgriff_lo : ∀ x, Γ x x ≤ G_tilde x x)
    (hgriff_hi : ∀ x, G_tilde x x ≤ E2 a₀ x) :
    ∀ x : Ω, 0 ≤ G_tilde x x - Γ x x ∧
      G_tilde x x - Γ x x ≤ lowMassDiagConst lam_min B_Γ a₀ := by
  let h := lowMassField lam_min a₀
  have hzero := fr_low_mean_zero_bound hlam_min hlam_star ha₀ hM0 hV_ref hB_small heom0
  have hh_pos : 0 < h := hzero.1
  have hM0_3 : M0 ^ 3 ≤ h / (2 * lam_min) := hzero.2.1
  have hsmall : a₀ * M0 / h ≤ (1 : ℝ) / 2 := hzero.2.2
  -- Verify hypothesis of fr_low_mean_max_ode
  have hm'_ode_hyp : ∀ a ∈ Set.Ioo (0 : ℝ) a₀, ∀ x,
      ∀ M_a : ℝ, (∀ y, m a y ≤ M_a) → m' a x ≤ M_a * m a x / h := by
    intro a ha x M_a hMa
    have ha_Icc : a ∈ Set.Icc (0 : ℝ) a₀ := ⟨ha.1.le, ha.2.le⟩
    calc m' a x
        ≤ ∑ y, ω y * C a x y * m a y := hm'_le_cov a ha x
      _ ≤ ∑ y, ω y * C a x y * M_a := by
          refine Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hMa y) (mul_nonneg (hω y) (hC_nonneg a ha_Icc x y))
      _ = M_a * (∑ y, ω y * C a x y) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ M_a * (m a x / h) := by
          have hM_a0 : 0 ≤ M_a := (hm_nonneg a ha_Icc x).trans (hMa x)
          exact mul_le_mul_of_nonneg_left (hC_row_le_m a ha_Icc x) hM_a0
      _ = M_a * m a x / h := by ring
  have hm_ub : ∀ a ∈ Set.Icc (0 : ℝ) a₀, ∀ x : Ω, m a x ≤ 2 * M0 :=
    fr_low_mean_max_ode ha₀ hh_pos hM0 hsmall hm_nonneg hm0 hm_cont hm_deriv hm'_ode_hyp
  -- Bound E2' a x ≤ 4 * B_Γ + 8 / lam_min for all a ∈ (0, a₀)
  have hE2'_ub : ∀ a ∈ Set.Ioo (0 : ℝ) a₀, ∀ x : Ω,
      E2' a x ≤ 4 * B_Γ + 8 / lam_min := by
    intro a ha x
    have ha_Icc : a ∈ Set.Icc (0 : ℝ) a₀ := ⟨ha.1.le, ha.2.le⟩
    have hRC : 0 ≤ 2 * M0 / h := div_nonneg (mul_nonneg zero_le_two hM0) hh_pos.le
    have hCrow : ∀ z, ∑ y, ω y * C a z y ≤ 2 * M0 / h := fun z =>
      (hC_row_le_m a ha_Icc z).trans (div_le_div_of_nonneg_right (hm_ub a ha_Icc z) hh_pos.le)
    have hCL2 := fr_low_cov_row_L2 hω hB_Γ0 hRC ha.1.le ha.2.le hΓ_nonneg hΓ_L2
      (hC_nonneg a ha_Icc) (hC_symm a ha_Icc) hCrow (htot_cov a ha_Icc) x
    have haRC : 1 + a₀ * (2 * M0 / h) ≤ 2 := by
      have : a₀ * (2 * M0 / h) = 2 * (a₀ * M0 / h) := by ring
      linarith
    have hCL2_2 : wL2 ω (C a x) ≤ 2 * Real.sqrt B_Γ := by
      calc wL2 ω (C a x) ≤ Real.sqrt B_Γ * (1 + a₀ * (2 * M0 / h)) := hCL2
        _ ≤ Real.sqrt B_Γ * 2 := mul_le_mul_of_nonneg_left haRC (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt B_Γ := mul_comm _ _
    have hCL2Sq : wL2Sq ω (C a x) ≤ 4 * B_Γ := by
      rw [← sq_wL2 hω (C a x)]
      calc (wL2 ω (C a x)) ^ 2
          ≤ (2 * Real.sqrt B_Γ) ^ 2 :=
            pow_le_pow_left₀ (wL2_nonneg _ _) hCL2_2 2
        _ = 4 * B_Γ := by rw [mul_pow, Real.sq_sqrt hB_Γ0]; ring
    have hcross : (∑ y, ω y * (2 * m a x * m a y * C a x y)) ≤ 8 / lam_min := by
      calc ∑ y, ω y * (2 * m a x * m a y * C a x y)
          ≤ ∑ y, ω y * (2 * (2 * M0) * (2 * M0) * C a x y) := by
            refine Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul
                    (mul_le_mul_of_nonneg_left (hm_ub a ha_Icc x) zero_le_two)
                    (hm_ub a ha_Icc y) (hm_nonneg a ha_Icc y) (by positivity))
                  (hC_nonneg a ha_Icc x y))
                (hω y)
        _ = 8 * M0 ^ 2 * (∑ y, ω y * C a x y) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        _ ≤ 8 * M0 ^ 2 * (2 * M0 / h) :=
            mul_le_mul_of_nonneg_left (hCrow x) (by positivity)
        _ = (16 / h) * M0 ^ 3 := by ring
        _ ≤ (16 / h) * (h / (2 * lam_min)) :=
            mul_le_mul_of_nonneg_left hM0_3 (by positivity)
        _ = 8 / lam_min := by field_simp [hh_pos.ne', hlam_min.ne']; ring
    have hsplit : (∑ y, ω y * ((C a x y) ^ 2 + 2 * m a x * m a y * C a x y)) =
        wL2Sq ω (C a x) + ∑ y, ω y * (2 * m a x * m a y * C a x y) := by
      unfold wL2Sq; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    linarith [hE2'_le a ha x]
  -- Integrate E2' on [0, a₀] via MVT
  intro x
  refine ⟨sub_nonneg.mpr (hgriff_lo x), ?_⟩
  have hE2_a0 : E2 a₀ x - E2 0 x ≤ a₀ * (4 * B_Γ + 8 / lam_min) := by
    rcases eq_or_lt_of_le ha₀ with h0 | ha₀_pos
    · rw [← h0]; simp
    · obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope
        (fun a => E2 a x) (fun a => E2' a x) ha₀_pos (hE2_cont x)
        (fun a ha => hE2_deriv a ha x)
      have hslope : (E2 a₀ x - E2 0 x) / (a₀ - 0) ≤ 4 * B_Γ + 8 / lam_min := by
        rw [← hmvt]; exact hE2'_ub ξ hξ x
      have := (div_le_iff₀ (by linarith : 0 < a₀ - 0)).mp hslope
      linarith
  have hM0_sq : M0 ^ 2 ≤ 1 + h / (2 * lam_min) := by
    by_cases h1 : M0 ≤ 1
    · have : M0 ^ 2 ≤ 1 := by nlinarith
      have : 0 ≤ h / (2 * lam_min) := by positivity
      linarith
    · have hgt1 : 1 ≤ M0 := (lt_of_not_ge h1).le
      have h23 : M0 ^ 2 ≤ M0 ^ 3 := by
        calc M0 ^ 2 = M0 ^ 2 * 1 := (mul_one _).symm
          _ ≤ M0 ^ 2 * M0 := mul_le_mul_of_nonneg_left hgt1 (sq_nonneg M0)
          _ = M0 ^ 3 := by ring
      linarith
  have hB_le_max : B_Γ ≤ max 0 B_Γ := le_max_right _ _
  have ha0_mono : a₀ * (4 * B_Γ + 8 / lam_min) ≤ a₀ * (4 * max 0 B_Γ + 8 / lam_min) :=
    mul_le_mul_of_nonneg_left (by linarith) ha₀
  unfold lowMassDiagConst
  change G_tilde x x - Γ x x ≤ (1 + h / (2 * lam_min)) + a₀ * (4 * max 0 B_Γ + 8 / lam_min)
  linarith [hgriff_hi x, hghs0 x]

/-! ### Part 4: Uniform Reference Mass Selection and Proof of Theorem 4.1 (`fr:thermal`) -/

/-- Explicit reference mass `v` chosen so `v ≥ max v₀ v_info` and `r_{b,v} ≥ r` everywhere with
uniformly bounded difference `a₁`, using `(4.5 / fr:common)`. -/
def thermalRefMassV (v₀ D v_info C_com : ℝ) : ℝ :=
  let c := max 0 C_com
  max (max v₀ v_info) (max ((2 * c + 1) ^ 2) (2 * (v₀ + c + max 0 D + 1)))

/-- Explicit upper bound `a₁` on `r_{b,v} - r` at `v = thermalRefMassV v₀ D v_info C_com`. -/
def thermalMassSpan1 (v₀ D v_info C_com : ℝ) : ℝ :=
  let v := thermalRefMassV v₀ D v_info C_com
  let c := max 0 C_com
  c * (1 + Real.sqrt v) + (v - v₀) + max 0 D

/-- Explicit higher reference mass `v'` chosen so `v' ≥ max v v_low` and both `r_{b,v'}` and
`r_{2b,v'}` dominate the entire interpolation segment `[(1 - s) r_{b,v} + s r]` with uniformly
bounded difference `a₀`. -/
def thermalRefMassVPrime (v₀ D v_info v_low C_com : ℝ) : ℝ :=
  let v := thermalRefMassV v₀ D v_info C_com
  let c := max 0 C_com
  let D' := max (max 0 D) ((v - v₀) + c * (1 + Real.sqrt v))
  max (max v v_low) (max ((2 * c + 1) ^ 2) (2 * (v₀ + c + D' + 1)))

/-- Explicit upper bound `a₀` on `r_{P,v'} - r(s)` (`P ∈ {b, 2b}`, `s ∈ [0, 1]`). -/
def thermalMassSpan0 (v₀ D v_info v_low C_com : ℝ) : ℝ :=
  let v := thermalRefMassV v₀ D v_info C_com
  let v' := thermalRefMassVPrime v₀ D v_info v_low C_com
  let c := max 0 C_com
  let D' := max (max 0 D) ((v - v₀) + c * (1 + Real.sqrt v))
  c * (1 + Real.sqrt v') + (v' - v₀) + D'

/-- Uniform reference mass dominance lemma: from `fr_period_and_mass_comparison` (`(4.5 / fr:common)`)
and `|r i - r_{b,v₀}(0, i)| ≤ D`, the explicit choices `v = thermalRefMassV` and
`v' = thermalRefMassVPrime` satisfy `0 ≤ r_{b,v} - r ≤ a₁` and, along `r(s) = (1 - s) r_{b,v} + s r`,
`0 ≤ r_{b,v'} - r(s) ≤ a₀` and `0 ≤ r_{2b,v'} - r(s) ≤ a₀` for all `s ∈ [0, 1]`! -/
theorem fr_thermal_reference_choices
    {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2 * N)]
    {ε b C_t C₀ lam_max v₀ D v_info v_low : ℝ}
    {w lam r : I → ℝ} {L_x : I → I → ℝ}
    {p_t1 : ℝ → ZMod N → ZMod N → ℝ} {d1 : ZMod N → ZMod N → ℝ}
    {p_t2 : ℝ → ZMod (2 * N) → ZMod (2 * N) → ℝ} {d2 : ZMod (2 * N) → ZMod (2 * N) → ℝ}
    {p_x : ℝ → I → I → ℝ}
    (hf : PeriodDoublingFolding ε b p_t1 d1 p_t2 d2 C_t)
    (hpx : SpatialGraphHeat w L_x p_x C₀)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam_max : ∀ i, lam i ≤ lam_max) (hlam_pos : 0 ≤ lam_max)
    (hv₀ : 1 ≤ v₀)
    (hr_diff : ∀ i : I, |r i - prodRefBareMass N ε w lam p_t1 p_x v₀ (0, i)| ≤ D) :
    let C_diag_per := 52 * C_t * C₀
    let C_per := 12 * lam_max * C_diag_per +
                 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
    let A₀ := 4 * C_t * C₀
    let C_com := C_per + 12 * lam_max * (5 * A₀) +
                 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
    let v := thermalRefMassV v₀ D v_info C_com
    let a₁ := thermalMassSpan1 v₀ D v_info C_com
    let v' := thermalRefMassVPrime v₀ D v_info v_low C_com
    let a₀ := thermalMassSpan0 v₀ D v_info v_low C_com
    let r_bv := fun i => prodRefBareMass N ε w lam p_t1 p_x v (0, i)
    let r_interp := fun (s : ℝ) (i : I) => (1 - s) * r_bv i + s * r i
    v₀ ≤ v ∧ v_info ≤ v ∧ v ≤ v' ∧ v_low ≤ v' ∧
    0 ≤ a₁ ∧ 0 ≤ a₀ ∧
    (∀ i : I, 0 ≤ r_bv i - r i ∧ r_bv i - r i ≤ a₁) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (t : ZMod N) (u : ZMod (2 * N)) (i : I),
      0 ≤ prodRefBareMass N ε w lam p_t1 p_x v' (t, i) - r_interp s i ∧
      prodRefBareMass N ε w lam p_t1 p_x v' (t, i) - r_interp s i ≤ a₀ ∧
      0 ≤ prodRefBareMass (2 * N) ε w lam p_t2 p_x v' (u, i) - r_interp s i ∧
      prodRefBareMass (2 * N) ε w lam p_t2 p_x v' (u, i) - r_interp s i ≤ a₀) := by
  intro C_diag_per C_per A₀ C_com v a₁ v' a₀ r_bv r_interp
  have hcomp := fr_period_and_mass_comparison hf hpx hlam0 hlam_max hlam_pos
  let c := max 0 C_com
  have hc0 : 0 ≤ c := le_max_left _ _
  have hC_le_c : C_com ≤ c := le_max_right _ _
  -- Helper algebraic inequality: if w ≥ (2 c + 1)^2 and w ≥ 2 (v₀ + c + M + 1) (with w ≥ 0),
  -- then (w - v₀) - c * (1 + √w) ≥ M
  have hquad_gap : ∀ {w M : ℝ}, 0 ≤ M →
      (2 * c + 1) ^ 2 ≤ w → 2 * (v₀ + c + M + 1) ≤ w →
      M ≤ (w - v₀) - c * (1 + Real.sqrt w) := by
    intro w M hM hw1 hw2
    have hw0 : 0 ≤ w := (sq_nonneg _).trans hw1
    have hsq_lb : 2 * c + 1 ≤ Real.sqrt w := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * c + 1)]
      exact Real.sqrt_le_sqrt hw1
    have hc_sq : c * Real.sqrt w ≤ w / 2 := by
      have h1 : 2 * c * Real.sqrt w ≤ Real.sqrt w * Real.sqrt w :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg w)
      rw [Real.mul_self_sqrt hw0] at h1
      linarith
    linarith
  have hv_v0 : v₀ ≤ v := (le_max_left _ _).trans (le_max_left _ _)
  have hv_info : v_info ≤ v := (le_max_right _ _).trans (le_max_left _ _)
  have hv_1 : 1 ≤ v := hv₀.trans hv_v0
  have hv'_v : v ≤ v' := (le_max_left _ _).trans (le_max_left _ _)
  have hv'_low : v_low ≤ v' := (le_max_right _ _).trans (le_max_left _ _)
  have hv'_v0 : v₀ ≤ v' := hv_v0.trans hv'_v
  let D' := max (max 0 D) ((v - v₀) + c * (1 + Real.sqrt v))
  have hD'_0 : 0 ≤ D' := (le_max_left 0 D).trans (le_max_left _ _)
  have ha₁_0 : 0 ≤ a₁ := by
    have hv_sub : 0 ≤ v - v₀ := sub_nonneg.mpr hv_v0
    change 0 ≤ c * (1 + Real.sqrt v) + (v - v₀) + max 0 D
    positivity
  have ha₀_0 : 0 ≤ a₀ := by
    have hv'_sub : 0 ≤ v' - v₀ := sub_nonneg.mpr hv'_v0
    change 0 ≤ c * (1 + Real.sqrt v') + (v' - v₀) + D'
    positivity
  -- Bounds for r_bv - r at v
  have hgap_v : max 0 D ≤ (v - v₀) - c * (1 + Real.sqrt v) :=
    hquad_gap (le_max_left _ _)
      (((le_max_left _ _).trans (le_max_right _ _)))
      (((le_max_right _ _).trans (le_max_right _ _)))
  have hrbv_bounds : ∀ i : I, 0 ≤ r_bv i - r i ∧ r_bv i - r i ≤ a₁ := by
    intro i
    have hcom_v := ((hcomp.2 v₀ hv₀ v hv_v0 0 0 i).1).trans
      (mul_le_mul_of_nonneg_right hC_le_c (by positivity))
    have hrd_i : |r i - prodRefBareMass N ε w lam p_t1 p_x v₀ (0, i)| ≤ max 0 D :=
      (hr_diff i).trans (le_max_right 0 D)
    have h1 := abs_le.mp hcom_v
    have h2 := abs_le.mp hrd_i
    dsimp [r_bv, a₁, thermalMassSpan1]
    constructor <;> linarith
  -- Bounds along r_interp s at v'
  have hgap_v' : D' ≤ (v' - v₀) - c * (1 + Real.sqrt v') :=
    hquad_gap hD'_0
      (((le_max_left _ _).trans (le_max_right _ _)))
      (((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨hv_v0, hv_info, hv'_v, hv'_low, ha₁_0, ha₀_0, hrbv_bounds, ?_⟩
  intro s hs t u i
  -- First show |r_interp s i - r_{b,v₀}(0,i)| ≤ D'
  have hinterp_diff : |r_interp s i - prodRefBareMass N ε w lam p_t1 p_x v₀ (0, i)| ≤ D' := by
    let r0 := prodRefBareMass N ε w lam p_t1 p_x v₀ (0, i)
    have h_end1 : |r_bv i - r0| ≤ D' := by
      have hcom_v := ((hcomp.2 v₀ hv₀ v hv_v0 0 0 i).1).trans
        (mul_le_mul_of_nonneg_right hC_le_c (by positivity))
      have h1 := abs_le.mp hcom_v
      have hle : |r_bv i - r0| ≤ (v - v₀) + c * (1 + Real.sqrt v) := by
        rw [abs_le]; dsimp [r_bv, r0]; constructor <;> linarith
      exact hle.trans (le_max_right _ _)
    have h_end2 : |r i - r0| ≤ D' :=
      ((hr_diff i).trans (le_max_right 0 D)).trans (le_max_left _ _)
    have hcomb : r_interp s i - r0 = (1 - s) * (r_bv i - r0) + s * (r i - r0) := by
      dsimp [r_interp]; ring
    rw [hcomb]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
    have h1 := mul_le_mul_of_nonneg_left h_end1 (sub_nonneg.mpr hs.2)
    have h2 := mul_le_mul_of_nonneg_left h_end2 hs.1
    linarith
  have hcom_b' := ((hcomp.2 v₀ hv₀ v' hv'_v0 t u i).1).trans
    (mul_le_mul_of_nonneg_right hC_le_c (by positivity))
  have hcom_2b' := ((hcomp.2 v₀ hv₀ v' hv'_v0 0 u i).2).trans
    (mul_le_mul_of_nonneg_right hC_le_c (by positivity))
  have hr0_ti : prodRefBareMass N ε w lam p_t1 p_x v₀ (t, i) =
      prodRefBareMass N ε w lam p_t1 p_x v₀ (0, i) :=
    (hcomp.1 v₀ hv₀ t u i).1
  rw [hr0_ti] at hcom_b'
  have hb1 := abs_le.mp hcom_b'
  have hb2 := abs_le.mp hcom_2b'
  have hi := abs_le.mp hinterp_diff
  dsimp [a₀, thermalMassSpan0]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit closed-form constant `C_thermal` in Theorem 4.1 (`fr:thermal`):
depends ONLY on `(v₀, D, C_t, C₀, lam_min, lam_max, c_skel)` and is completely independent of
the spatial graph `(I, w)`, total spatial weight `A = ∑ w_i`, time mesh `ε`, `N`, and `b ∈ [1, 2]`! -/
def thermalBoundConst (v₀ D C_t C₀ lam_min lam_max c_skel : ℝ) : ℝ :=
  let A₀ := 4 * C_t * C₀
  let C_free := 26 * C_t * C₀
  let C_tjump := 3024 * C_t ^ 3 * C₀ ^ 2
  let C_L2 := 7 * A₀
  let C_loss := 2 * (C_free + 1)
  let C_per_V := 12 * lam_max + 288 * lam_max ^ 2 * (5 * max 0 C_L2 + 4)
  let C_V1 := C_per_V + 12 * lam_max * max 0 C_loss
  let C_K2 := 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8)
  let v_info := max (hmThreshold A₀ lam_max 0 c_skel) (stripMassThreshold C_V1 C_K2)
  let v_low := max (hmThreshold A₀ lam_max 0 c_skel) (lowMassRefThreshold A₀ lam_max)
  let C_diag_per := 52 * C_t * C₀
  let C_per := 12 * lam_max * C_diag_per +
               96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
  let C_com := C_per + 12 * lam_max * (5 * A₀) +
               96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
  let a₁ := thermalMassSpan1 v₀ D v_info C_com
  let v' := thermalRefMassVPrime v₀ D v_info v_low C_com
  let a₀ := thermalMassSpan0 v₀ D v_info v_low C_com
  let B_Γ := (28 * A₀ + 4) * (Real.sqrt v')⁻¹
  let C_low := lowMassDiagConst lam_min B_Γ a₀
  20 * (2 * C_free + 1) + 2 * a₁ * (2 * C_low + 2 + C_diag_per)

/-- **Log-Partition Interpolation Step of Theorem 4.1 (`fr_thermal_interpolation_step`)**:
When `r(s) = (1 - s) r_start + s r_end` (`s ∈ [0, 1]`) is interpolated linearly on both periods
`b = N ε` (`ZMod N × I`) and `2b = 2N ε` (`ZMod (2 * N) × I`) with time-invariant diagonals
`G_{b,s}((t,i),(t,i)) = G_{b,s}((0,i),(0,i))` and `G_{2b,s}((u,i),(u,i)) = G_{2b,s}((0,i),(0,i))`,
the factor `2` in `2 log Z_b - log Z_{2b}` cancels the `1/2` in the quadratic derivative against
the doubled period `2b`, yielding:
`|F(1) - F(0)| ≤ b * a₁ * Δ_diag * (∑_i w_i)` whenever `|r_start i - r_end i| ≤ a₁` and
`|G_{b,s}((0,i),(0,i)) - G_{2b,s}((0,i),(0,i))| ≤ Δ_diag`! -/
theorem fr_thermal_interpolation_step
    {I : Type*} [Fintype I] {N : ℕ} [NeZero N] [NeZero (2 * N)]
    {ε b a₁ Δ_diag : ℝ} {w r_start r_end : I → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (hb_pos : 0 ≤ b) (hb_eq : b = (N : ℝ) * ε)
    (ha₁ : 0 ≤ a₁) (hΔ : 0 ≤ Δ_diag)
    (hr_span : ∀ i, |r_start i - r_end i| ≤ a₁)
    {logZ_b logZ_2b : ℝ → ℝ}
    {G_b : ℝ → (ZMod N × I) → (ZMod N × I) → ℝ}
    {G_2b : ℝ → (ZMod (2 * N) × I) → (ZMod (2 * N) × I) → ℝ}
    (hlogZb_cont : ContinuousOn logZ_b (Set.Icc 0 1))
    (hlogZ2b_cont : ContinuousOn logZ_2b (Set.Icc 0 1))
    (hlogZb_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt logZ_b
        (- (1 / 2) * ∑ x : ZMod N × I,
          prodWeight N ε w x * (r_end x.2 - r_start x.2) * G_b s x x) s)
    (hlogZ2b_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt logZ_2b
        (- (1 / 2) * ∑ y : ZMod (2 * N) × I,
          prodWeight (2 * N) ε w y * (r_end y.2 - r_start y.2) * G_2b s y y) s)
    (hGb_ti : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ (t : ZMod N) (i : I),
      G_b s (t, i) (t, i) = G_b s (0, i) (0, i))
    (hG2b_ti : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ (u : ZMod (2 * N)) (i : I),
      G_2b s (u, i) (u, i) = G_2b s (0, i) (0, i))
    (hdiag_diff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ i : I,
      |G_b s (0, i) (0, i) - G_2b s (0, i) (0, i)| ≤ Δ_diag) :
    |(2 * logZ_b 1 - logZ_2b 1) - (2 * logZ_b 0 - logZ_2b 0)| ≤
      b * a₁ * Δ_diag * (∑ i : I, w i) := by
  let F : ℝ → ℝ := fun s => 2 * logZ_b s - logZ_2b s
  have hF_cont : ContinuousOn F (Set.Icc 0 1) :=
    ((continuousOn_const.mul hlogZb_cont).sub hlogZ2b_cont)
  let F' : ℝ → ℝ := fun s =>
    b * ∑ i : I, w i * (r_start i - r_end i) * (G_b s (0, i) (0, i) - G_2b s (0, i) (0, i))
  have hF_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' s) s := by
    intro s hs
    refine hasDerivAt_fn_congr (((hlogZb_deriv s hs).const_mul 2).sub (hlogZ2b_deriv s hs))
      (fun r => by simp [F]) ?_
    -- Compute time sums using time invariance and b = N * ε
    have hsum1 : (∑ x : ZMod N × I,
        prodWeight N ε w x * (r_end x.2 - r_start x.2) * G_b s x x) =
        b * ∑ i : I, w i * (r_end i - r_start i) * G_b s (0, i) (0, i) := by
      unfold prodWeight
      rw [Fintype.sum_prod_type]
      have hti : ∀ (t : ZMod N),
          (∑ i : I, ε * w i * (r_end i - r_start i) * G_b s (t, i) (t, i)) =
          ε * ∑ i : I, w i * (r_end i - r_start i) * G_b s (0, i) (0, i) := by
        intro t
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hGb_ti s hs t i]; ring
      simp_rw [hti]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc, ← hb_eq]
    have hsum2 : (∑ y : ZMod (2 * N) × I,
        prodWeight (2 * N) ε w y * (r_end y.2 - r_start y.2) * G_2b s y y) =
        (2 * b) * ∑ i : I, w i * (r_end i - r_start i) * G_2b s (0, i) (0, i) := by
      unfold prodWeight
      rw [Fintype.sum_prod_type]
      have hti : ∀ (u : ZMod (2 * N)),
          (∑ i : I, ε * w i * (r_end i - r_start i) * G_2b s (u, i) (u, i)) =
          ε * ∑ i : I, w i * (r_end i - r_start i) * G_2b s (0, i) (0, i) := by
        intro u
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hG2b_ti s hs u i]; ring
      simp_rw [hti]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      push_cast
      have h2b : (2 : ℝ) * (N : ℝ) * ε = 2 * b := by rw [hb_eq]; ring
      calc ((2 : ℝ) * (N : ℝ)) * (ε * ∑ i : I, w i * (r_end i - r_start i) * G_2b s (0, i) (0, i))
          = ((2 : ℝ) * (N : ℝ) * ε) * ∑ i : I, w i * (r_end i - r_start i) * G_2b s (0, i) (0, i) := by
            ring
        _ = (2 * b) * ∑ i : I, w i * (r_end i - r_start i) * G_2b s (0, i) (0, i) := by rw [h2b]
    rw [hsum1, hsum2]
    dsimp [F']
    have hdiff :
        2 * (- (1 / 2) * (b * ∑ i : I, w i * (r_end i - r_start i) * G_b s (0, i) (0, i))) -
        (- (1 / 2) * ((2 * b) * ∑ i : I, w i * (r_end i - r_start i) * G_2b s (0, i) (0, i))) =
        b * ((∑ i : I, w i * (r_end i - r_start i) * G_2b s (0, i) (0, i)) -
             (∑ i : I, w i * (r_end i - r_start i) * G_b s (0, i) (0, i))) := by ring
    rw [hdiff, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one hF_cont hF_deriv
  have hlen : F 1 - F 0 = F' ξ := by rw [sub_zero, div_one] at hmvt; exact hmvt.symm
  change |F 1 - F 0| ≤ _
  rw [hlen]; dsimp [F']
  rw [abs_mul, abs_of_nonneg hb_pos]
  calc b * |∑ i : I, w i * (r_start i - r_end i) * (G_b ξ (0, i) (0, i) - G_2b ξ (0, i) (0, i))|
      ≤ b * ∑ i : I, |w i * (r_start i - r_end i) * (G_b ξ (0, i) (0, i) - G_2b ξ (0, i) (0, i))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hb_pos
    _ ≤ b * ∑ i : I, w i * a₁ * Δ_diag := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hb_pos
        rw [abs_mul, abs_mul, abs_of_nonneg (hw i)]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hr_span i) (hw i))
          (hdiag_diff ξ hξ i) (abs_nonneg _) (mul_nonneg (hw i) ha₁)
    _ = b * a₁ * Δ_diag * (∑ i : I, w i) := by
        have : (∑ i : I, w i * a₁ * Δ_diag) = (a₁ * Δ_diag) * (∑ i : I, w i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring

set_option maxHeartbeats 400000 in
/-- **Theorem 4.1 (`fr_thermal`) — Thermal Normalization on Product Graphs**:
Combines all layers of Sections 4, 5, 7, 8, and 8.1:
- Section 4.1 product heat & period comparison (`fr_period_and_mass_comparison`, `fr_free_off_diag`, `fr_jump_time_half`),
- Section 5 high-mass bootstrap (`hm_pair_bootstrap`) at `v` and `v'`,
- Section 7 strip estimates & flux (`fr_strip_estimates`, `fr_flux`),
- Section 8 slice mutual information & transfer trace bounds (`fr_slice_mutual_info_le`, `transfer_trace_thermal_bounds`),
- Section 8.1 low-mass diagonal bound (`fr_low_diagonal_bound`) and linear mass interpolation (`fr_thermal_interpolation_step`),
proving:
`0 ≤ 2 * Real.log Z_b(r) - Real.log Z_{2b}(r) ≤ thermalBoundConst v₀ D C_t C₀ lam_min lam_max c_skel * (∑ i, w i)`
with an explicit constant completely independent of `(I, w)`, `N`, `ε`, and `b ∈ [1, 2]`! -/
theorem fr_thermal
    {I : Type*} [Fintype I] [DecidableEq I]
    {M N : ℕ} [NeZero N] [NeZero (2 * N)] (hM : 2 ≤ M) (hN_even : N = 2 * M)
    {ε b C_t C₀ lam_min lam_max c_skel v₀ D : ℝ}
    {w lam r : I → ℝ} {L_x : I → I → ℝ}
    {p_t1 : ℝ → ZMod N → ZMod N → ℝ} {d1 : ZMod N → ZMod N → ℝ}
    {p_t2 : ℝ → ZMod (2 * N) → ZMod (2 * N) → ℝ} {d2 : ZMod (2 * N) → ZMod (2 * N) → ℝ}
    {p_x : ℝ → I → I → ℝ}
    (hf : PeriodDoublingFolding ε b p_t1 d1 p_t2 d2 C_t)
    (hpx : SpatialGraphHeat w L_x p_x C₀)
    (hlam_min_pos : 0 < lam_min)
    (hlam_lo : ∀ i, lam_min ≤ lam i) (hlam_hi : ∀ i, lam i ≤ lam_max)
    (hc_skel : 0 ≤ c_skel) (hv₀ : 1 ≤ v₀)
    (hr_diff : ∀ i : I, |r i - prodRefBareMass N ε w lam p_t1 p_x v₀ (0, i)| ≤ D)
    -- Half-period strip embedding into ZMod N (d = b / 2 = M * ε)
    {embedT : Fin (M - 1) → ZMod N}
    (hembed_inj : Function.Injective embedT)
    (hembed_dist : ∀ k₁ k₂ : Fin (M - 1),
      |stripTime M ε k₁ - stripTime M ε k₂| = d1 (embedT k₁) (embedT k₂))
    (hantipode_d1 : b / 2 ≤ d1 0 (M : ZMod N))
    -- High-mass interacting pair families turning on λ along t ∈ [0, 1] at v (period b) and v' (periods b, 2b)
    {Γ_v_fam : ℝ → (ZMod N × I) → (ZMod N × I) → ℝ}
    {Γ_b_vp_fam : ℝ → (ZMod N × I) → (ZMod N × I) → ℝ}
    {Γ_2b_vp_fam : ℝ → (ZMod (2 * N) × I) → (ZMod (2 * N) × I) → ℝ}
    (hΓv_0 : let A₀ := 4 * C_t * C₀
      let C_free := 26 * C_t * C₀
      let C_tjump := 3024 * C_t ^ 3 * C₀ ^ 2
      let C_per_V := 12 * lam_max + 288 * lam_max ^ 2 * (5 * max 0 (7 * A₀) + 4)
      let C_V1 := C_per_V + 12 * lam_max * max 0 (2 * (C_free + 1))
      let C_K2 := 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8)
      let v_info := max (hmThreshold A₀ lam_max 0 c_skel) (stripMassThreshold C_V1 C_K2)
      let C_diag_per := 52 * C_t * C₀
      let C_per := 12 * lam_max * C_diag_per + 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
      let C_com := C_per + 12 * lam_max * (5 * A₀) + 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
      let v := thermalRefMassV v₀ D v_info C_com
      ∀ x y, Γ_v_fam 0 x y = freeResolvent (prodHeat p_t1 p_x) v x y)
    (hΓv_cont : ∀ x y, ContinuousOn (fun t => Γ_v_fam t x y) (Set.Icc 0 1))
    (hΓv_skel : let A₀ := 4 * C_t * C₀
      let C_free := 26 * C_t * C₀
      let C_tjump := 3024 * C_t ^ 3 * C₀ ^ 2
      let C_per_V := 12 * lam_max + 288 * lam_max ^ 2 * (5 * max 0 (7 * A₀) + 4)
      let C_V1 := C_per_V + 12 * lam_max * max 0 (2 * (C_free + 1))
      let C_K2 := 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8)
      let v_info := max (hmThreshold A₀ lam_max 0 c_skel) (stripMassThreshold C_V1 C_K2)
      let C_diag_per := 52 * C_t * C₀
      let C_per := 12 * lam_max * C_diag_per + 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
      let C_com := C_per + 12 * lam_max * (5 * A₀) + 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
      let v := thermalRefMassV v₀ D v_info C_com
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        SkeletonPairEquation (prodWeight N ε w) (prodLapMat N ε L_x)
          (refBareMass (prodWeight N ε w) (freeResolvent (prodHeat p_t1 p_x) v) v
            (fun z => t * lam z.2) (fun _ => 0))
          (fun z => t * lam z.2) c_skel (Γ_v_fam t))
    (hΓb_vp_0 : let A₀ := 4 * C_t * C₀
      let C_free := 26 * C_t * C₀
      let C_tjump := 3024 * C_t ^ 3 * C₀ ^ 2
      let C_per_V := 12 * lam_max + 288 * lam_max ^ 2 * (5 * max 0 (7 * A₀) + 4)
      let C_V1 := C_per_V + 12 * lam_max * max 0 (2 * (C_free + 1))
      let C_K2 := 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8)
      let v_info := max (hmThreshold A₀ lam_max 0 c_skel) (stripMassThreshold C_V1 C_K2)
      let v_low := max (hmThreshold A₀ lam_max 0 c_skel) (lowMassRefThreshold A₀ lam_max)
      let C_diag_per := 52 * C_t * C₀
      let C_per := 12 * lam_max * C_diag_per + 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
      let C_com := C_per + 12 * lam_max * (5 * A₀) + 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
      let v' := thermalRefMassVPrime v₀ D v_info v_low C_com
      ∀ x y, Γ_b_vp_fam 0 x y = freeResolvent (prodHeat p_t1 p_x) v' x y)
    (hΓb_vp_cont : ∀ x y, ContinuousOn (fun t => Γ_b_vp_fam t x y) (Set.Icc 0 1))
    (hΓb_vp_skel : let A₀ := 4 * C_t * C₀
      let C_free := 26 * C_t * C₀
      let C_tjump := 3024 * C_t ^ 3 * C₀ ^ 2
      let C_per_V := 12 * lam_max + 288 * lam_max ^ 2 * (5 * max 0 (7 * A₀) + 4)
      let C_V1 := C_per_V + 12 * lam_max * max 0 (2 * (C_free + 1))
      let C_K2 := 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8)
      let v_info := max (hmThreshold A₀ lam_max 0 c_skel) (stripMassThreshold C_V1 C_K2)
      let v_low := max (hmThreshold A₀ lam_max 0 c_skel) (lowMassRefThreshold A₀ lam_max)
      let C_diag_per := 52 * C_t * C₀
      let C_per := 12 * lam_max * C_diag_per + 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
      let C_com := C_per + 12 * lam_max * (5 * A₀) + 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
      let v' := thermalRefMassVPrime v₀ D v_info v_low C_com
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        SkeletonPairEquation (prodWeight N ε w) (prodLapMat N ε L_x)
          (refBareMass (prodWeight N ε w) (freeResolvent (prodHeat p_t1 p_x) v') v'
            (fun z => t * lam z.2) (fun _ => 0))
          (fun z => t * lam z.2) c_skel (Γ_b_vp_fam t))
    (hΓ2b_vp_0 : let A₀ := 4 * C_t * C₀
      let C_free := 26 * C_t * C₀
      let C_tjump := 3024 * C_t ^ 3 * C₀ ^ 2
      let C_per_V := 12 * lam_max + 288 * lam_max ^ 2 * (5 * max 0 (7 * A₀) + 4)
      let C_V1 := C_per_V + 12 * lam_max * max 0 (2 * (C_free + 1))
      let C_K2 := 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8)
      let v_info := max (hmThreshold A₀ lam_max 0 c_skel) (stripMassThreshold C_V1 C_K2)
      let v_low := max (hmThreshold A₀ lam_max 0 c_skel) (lowMassRefThreshold A₀ lam_max)
      let C_diag_per := 52 * C_t * C₀
      let C_per := 12 * lam_max * C_diag_per + 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
      let C_com := C_per + 12 * lam_max * (5 * A₀) + 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
      let v' := thermalRefMassVPrime v₀ D v_info v_low C_com
      ∀ x y, Γ_2b_vp_fam 0 x y = freeResolvent (prodHeat p_t2 p_x) v' x y)
    (hΓ2b_vp_cont : ∀ x y, ContinuousOn (fun t => Γ_2b_vp_fam t x y) (Set.Icc 0 1))
    (hΓ2b_vp_skel : let A₀ := 4 * C_t * C₀
      let C_free := 26 * C_t * C₀
      let C_tjump := 3024 * C_t ^ 3 * C₀ ^ 2
      let C_per_V := 12 * lam_max + 288 * lam_max ^ 2 * (5 * max 0 (7 * A₀) + 4)
      let C_V1 := C_per_V + 12 * lam_max * max 0 (2 * (C_free + 1))
      let C_K2 := 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8)
      let v_info := max (hmThreshold A₀ lam_max 0 c_skel) (stripMassThreshold C_V1 C_K2)
      let v_low := max (hmThreshold A₀ lam_max 0 c_skel) (lowMassRefThreshold A₀ lam_max)
      let C_diag_per := 52 * C_t * C₀
      let C_per := 12 * lam_max * C_diag_per + 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
      let C_com := C_per + 12 * lam_max * (5 * A₀) + 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
      let v' := thermalRefMassVPrime v₀ D v_info v_low C_com
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        SkeletonPairEquation (prodWeight (2 * N) ε w) (prodLapMat (2 * N) ε L_x)
          (refBareMass (prodWeight (2 * N) ε w) (freeResolvent (prodHeat p_t2 p_x) v') v'
            (fun z => t * lam z.2) (fun _ => 0))
          (fun z => t * lam z.2) c_skel (Γ_2b_vp_fam t))
    -- Strip pair G_strip at reference mass r_{b,v} and antipodal mutual information I_YZ_v
    {G_strip : (Fin (M - 1) × I) → (Fin (M - 1) × I) → ℝ}
    {I_YZ_v : ℝ}
    (hGstrip_nonneg : ∀ x z, 0 ≤ G_strip x z)
    (hGstrip_symm : ∀ x z, G_strip x z = G_strip z x)
    (hGstrip_le_Γ : ∀ x z, G_strip x z ≤ Γ_v_fam 1 (embedT x.1, x.2) (embedT z.1, z.2))
    (hGstrip_loss : ∀ x : Fin (M - 1) × I,
      Γ_v_fam 1 (embedT x.1, x.2) (embedT x.1, x.2) - G_strip x x ≤
        (2 * (26 * C_t * C₀ + 1)) / min (stripTime M ε x.1) ((b / 2) - stripTime M ε x.1))
    (hGstrip_skel1 : let A₀ := 4 * C_t * C₀
      let C_free := 26 * C_t * C₀
      let C_tjump := 3024 * C_t ^ 3 * C₀ ^ 2
      let C_per_V := 12 * lam_max + 288 * lam_max ^ 2 * (5 * max 0 (7 * A₀) + 4)
      let C_V1 := C_per_V + 12 * lam_max * max 0 (2 * (C_free + 1))
      let C_K2 := 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8)
      let v_info := max (hmThreshold A₀ lam_max 0 c_skel) (stripMassThreshold C_V1 C_K2)
      let C_diag_per := 52 * C_t * C₀
      let C_per := 12 * lam_max * C_diag_per + 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
      let C_com := C_per + 12 * lam_max * (5 * A₀) + 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
      let v := thermalRefMassV v₀ D v_info C_com
      let r_bv := fun i => prodRefBareMass N ε w lam p_t1 p_x v (0, i)
      ∀ y x : Fin (M - 1) × I,
        stripOp hM L_x r_bv lam G_strip ε w (stripExtZero hM (fun u => G_strip u y)) x ≤
          if x = y then (ε * w y.2)⁻¹ else 0)
    (hmi_dom : I_YZ_v ≤
      2 * ε⁻¹ ^ 2 * ∑ i : I, ∑ j : I,
        w i * w j * G_strip (⟨0, by omega⟩, i) (⟨M - 2, by omega⟩, j) *
          Γ_v_fam 1 (0, i) ((M : ZMod N), j))
    -- Log-partition functions along linear interpolation s ∈ [0, 1] from r_{b,v} to r
    {Z_b Z_2b : ℝ → ℝ}
    {G_b : ℝ → (ZMod N × I) → (ZMod N × I) → ℝ}
    {G_2b : ℝ → (ZMod (2 * N) × I) → (ZMod (2 * N) × I) → ℝ}
    (hZb_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < Z_b s)
    (hZ2b_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < Z_2b s)
    (htrace_ref : 2 * Real.log (Z_b 0) - Real.log (Z_2b 0) ≤ 2 * I_YZ_v)
    (htrace_phys : 0 ≤ 2 * Real.log (Z_b 1) - Real.log (Z_2b 1))
    (hlogZb_cont : ContinuousOn (fun s => Real.log (Z_b s)) (Set.Icc 0 1))
    (hlogZ2b_cont : ContinuousOn (fun s => Real.log (Z_2b s)) (Set.Icc 0 1))
    (hlogZb_deriv : let A₀ := 4 * C_t * C₀
      let C_free := 26 * C_t * C₀
      let C_tjump := 3024 * C_t ^ 3 * C₀ ^ 2
      let C_per_V := 12 * lam_max + 288 * lam_max ^ 2 * (5 * max 0 (7 * A₀) + 4)
      let C_V1 := C_per_V + 12 * lam_max * max 0 (2 * (C_free + 1))
      let C_K2 := 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8)
      let v_info := max (hmThreshold A₀ lam_max 0 c_skel) (stripMassThreshold C_V1 C_K2)
      let C_diag_per := 52 * C_t * C₀
      let C_per := 12 * lam_max * C_diag_per + 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
      let C_com := C_per + 12 * lam_max * (5 * A₀) + 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
      let v := thermalRefMassV v₀ D v_info C_com
      let r_bv := fun i => prodRefBareMass N ε w lam p_t1 p_x v (0, i)
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun u => Real.log (Z_b u))
          (- (1 / 2) * ∑ x : ZMod N × I,
            prodWeight N ε w x * (r x.2 - r_bv x.2) * G_b s x x) s)
    (hlogZ2b_deriv : let A₀ := 4 * C_t * C₀
      let C_free := 26 * C_t * C₀
      let C_tjump := 3024 * C_t ^ 3 * C₀ ^ 2
      let C_per_V := 12 * lam_max + 288 * lam_max ^ 2 * (5 * max 0 (7 * A₀) + 4)
      let C_V1 := C_per_V + 12 * lam_max * max 0 (2 * (C_free + 1))
      let C_K2 := 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8)
      let v_info := max (hmThreshold A₀ lam_max 0 c_skel) (stripMassThreshold C_V1 C_K2)
      let C_diag_per := 52 * C_t * C₀
      let C_per := 12 * lam_max * C_diag_per + 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
      let C_com := C_per + 12 * lam_max * (5 * A₀) + 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
      let v := thermalRefMassV v₀ D v_info C_com
      let r_bv := fun i => prodRefBareMass N ε w lam p_t1 p_x v (0, i)
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun u => Real.log (Z_2b u))
          (- (1 / 2) * ∑ y : ZMod (2 * N) × I,
            prodWeight (2 * N) ε w y * (r y.2 - r_bv y.2) * G_2b s y y) s)
    (hGb_ti : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ (t : ZMod N) (i : I),
      G_b s (t, i) (t, i) = G_b s (0, i) (0, i))
    (hG2b_ti : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ (u : ZMod (2 * N)) (i : I),
      G_2b s (u, i) (u, i) = G_2b s (0, i) (0, i))
    -- Section 8.1 low-mass diagonal bounds along s ∈ (0, 1) (derivable via fr_low_diagonal_bound)
    (hlow_b : let A₀ := 4 * C_t * C₀
      let C_free := 26 * C_t * C₀
      let C_tjump := 3024 * C_t ^ 3 * C₀ ^ 2
      let C_per_V := 12 * lam_max + 288 * lam_max ^ 2 * (5 * max 0 (7 * A₀) + 4)
      let C_V1 := C_per_V + 12 * lam_max * max 0 (2 * (C_free + 1))
      let C_K2 := 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8)
      let v_info := max (hmThreshold A₀ lam_max 0 c_skel) (stripMassThreshold C_V1 C_K2)
      let v_low := max (hmThreshold A₀ lam_max 0 c_skel) (lowMassRefThreshold A₀ lam_max)
      let C_diag_per := 52 * C_t * C₀
      let C_per := 12 * lam_max * C_diag_per + 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
      let C_com := C_per + 12 * lam_max * (5 * A₀) + 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
      let v' := thermalRefMassVPrime v₀ D v_info v_low C_com
      let a₀ := thermalMassSpan0 v₀ D v_info v_low C_com
      let B_Γ := (28 * A₀ + 4) * (Real.sqrt v')⁻¹
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        (∀ i : I, 0 ≤ prodRefBareMass N ε w lam p_t1 p_x v' (0, i) -
          ((1 - s) * prodRefBareMass N ε w lam p_t1 p_x (thermalRefMassV v₀ D v_info C_com) (0, i) + s * r i) ∧
          prodRefBareMass N ε w lam p_t1 p_x v' (0, i) -
          ((1 - s) * prodRefBareMass N ε w lam p_t1 p_x (thermalRefMassV v₀ D v_info C_com) (0, i) + s * r i) ≤ a₀) →
        ∀ i : I, |G_b s (0, i) (0, i) - Γ_b_vp_fam 1 (0, i) (0, i)| ≤
          lowMassDiagConst lam_min B_Γ a₀)
    (hlow_2b : let A₀ := 4 * C_t * C₀
      let C_free := 26 * C_t * C₀
      let C_tjump := 3024 * C_t ^ 3 * C₀ ^ 2
      let C_per_V := 12 * lam_max + 288 * lam_max ^ 2 * (5 * max 0 (7 * A₀) + 4)
      let C_V1 := C_per_V + 12 * lam_max * max 0 (2 * (C_free + 1))
      let C_K2 := 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8)
      let v_info := max (hmThreshold A₀ lam_max 0 c_skel) (stripMassThreshold C_V1 C_K2)
      let v_low := max (hmThreshold A₀ lam_max 0 c_skel) (lowMassRefThreshold A₀ lam_max)
      let C_diag_per := 52 * C_t * C₀
      let C_per := 12 * lam_max * C_diag_per + 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
      let C_com := C_per + 12 * lam_max * (5 * A₀) + 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
      let v' := thermalRefMassVPrime v₀ D v_info v_low C_com
      let a₀ := thermalMassSpan0 v₀ D v_info v_low C_com
      let B_Γ := (28 * A₀ + 4) * (Real.sqrt v')⁻¹
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        (∀ i : I, 0 ≤ prodRefBareMass (2 * N) ε w lam p_t2 p_x v' (0, i) -
          ((1 - s) * prodRefBareMass N ε w lam p_t1 p_x (thermalRefMassV v₀ D v_info C_com) (0, i) + s * r i) ∧
          prodRefBareMass (2 * N) ε w lam p_t2 p_x v' (0, i) -
          ((1 - s) * prodRefBareMass N ε w lam p_t1 p_x (thermalRefMassV v₀ D v_info C_com) (0, i) + s * r i) ≤ a₀) →
        ∀ i : I, |G_2b s (0, i) (0, i) - Γ_2b_vp_fam 1 (0, i) (0, i)| ≤
          lowMassDiagConst lam_min B_Γ a₀) :
    0 ≤ 2 * Real.log (Z_b 1) - Real.log (Z_2b 1) ∧
    2 * Real.log (Z_b 1) - Real.log (Z_2b 1) ≤
      thermalBoundConst v₀ D C_t C₀ lam_min lam_max c_skel * (∑ i : I, w i) := by
  refine ⟨htrace_phys, ?_⟩
  by_cases hne_I : Nonempty I
  · obtain ⟨i₀⟩ := hne_I
    have hCt : 0 < C_t := hf.hpt1.hCt
    have hC₀ : 0 < C₀ := hpx.hC₀
    have hlam0 : ∀ i, 0 ≤ lam i := fun i => hlam_min_pos.le.trans (hlam_lo i)
    have hlam_pos : 0 ≤ lam_max := (hlam0 i₀).trans (hlam_hi i₀)
    -- Setup constants matching thermalBoundConst
    let A₀ := 4 * C_t * C₀
    let C_free := 26 * C_t * C₀
    let C_tjump := 3024 * C_t ^ 3 * C₀ ^ 2
    let C_L2 := 7 * A₀
    let C_loss := 2 * (C_free + 1)
    let C_per_V := 12 * lam_max + 288 * lam_max ^ 2 * (5 * max 0 C_L2 + 4)
    let C_V1 := C_per_V + 12 * lam_max * max 0 C_loss
    let C_K2 := 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8)
    let v_info := max (hmThreshold A₀ lam_max 0 c_skel) (stripMassThreshold C_V1 C_K2)
    let v_low := max (hmThreshold A₀ lam_max 0 c_skel) (lowMassRefThreshold A₀ lam_max)
    let C_diag_per := 52 * C_t * C₀
    let C_per := 12 * lam_max * C_diag_per + 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
    let C_com := C_per + 12 * lam_max * (5 * A₀) + 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
    let v := thermalRefMassV v₀ D v_info C_com
    let a₁ := thermalMassSpan1 v₀ D v_info C_com
    let v' := thermalRefMassVPrime v₀ D v_info v_low C_com
    let a₀ := thermalMassSpan0 v₀ D v_info v_low C_com
    let B_Γ := (28 * A₀ + 4) * (Real.sqrt v')⁻¹
    let C_low := lowMassDiagConst lam_min B_Γ a₀
    let r_bv := fun i => prodRefBareMass N ε w lam p_t1 p_x v (0, i)
    -- Step 1: Uniform mass selections v and v'
    have href := fr_thermal_reference_choices (v_info := v_info) (v_low := v_low)
      hf hpx hlam0 hlam_hi hlam_pos hv₀ hr_diff
    have hv_ge1 : 1 ≤ v := hv₀.trans href.1
    have hv_info_le : v_info ≤ v := href.2.1
    have hv'_ge1 : 1 ≤ v' := hv_ge1.trans href.2.2.1
    have hv_low_le : v_low ≤ v' := href.2.2.2.1
    have ha₁_0 : 0 ≤ a₁ := href.2.2.2.2.1
    have ha₀_0 : 0 ≤ a₀ := href.2.2.2.2.2.1
    have hcomp := fr_period_and_mass_comparison hf hpx hlam0 hlam_hi hlam_pos
    -- Step 2: Run Section 5 high-mass pair bootstrap at v (period b) and v' (periods b and 2b)
    have hp1 := prodHeat_is_MarkovHeatSemigroup hf.hpt1 hpx
    have hp2 := prodHeat_is_MarkovHeatSemigroup hf.hpt2 hpx
    have hlam_t1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : ZMod N × I,
        0 ≤ t * lam x.2 ∧ t * lam x.2 ≤ lam_max := by
      intro t ht x
      refine ⟨mul_nonneg ht.1 (hlam0 x.2), ?_⟩
      calc t * lam x.2 ≤ 1 * lam_max :=
            mul_le_mul ht.2 (hlam_hi x.2) (hlam0 x.2) zero_le_one
        _ = lam_max := one_mul _
    have hlam_t2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : ZMod (2 * N) × I,
        0 ≤ t * lam x.2 ∧ t * lam x.2 ≤ lam_max := by
      intro t ht x
      refine ⟨mul_nonneg ht.1 (hlam0 x.2), ?_⟩
      calc t * lam x.2 ≤ 1 * lam_max :=
            mul_le_mul ht.2 (hlam_hi x.2) (hlam0 x.2) zero_le_one
        _ = lam_max := one_mul _
    have hboot_v := hm_pair_bootstrap hp1 hlam_t1 hlam_pos
      (d_fam := fun _ _ => 0) (fun _ _ _ => by simp) le_rfl hc_skel
      ((le_max_left _ _).trans hv_info_le) hΓv_0 hΓv_cont hΓv_skel
    have hboot_b_vp := hm_pair_bootstrap hp1 hlam_t1 hlam_pos
      (d_fam := fun _ _ => 0) (fun _ _ _ => by simp) le_rfl hc_skel
      ((le_max_left _ _).trans hv_low_le) hΓb_vp_0 hΓb_vp_cont hΓb_vp_skel
    have hboot_2b_vp := hm_pair_bootstrap hp2 hlam_t2 hlam_pos
      (d_fam := fun _ _ => 0) (fun _ _ _ => by simp) le_rfl hc_skel
      ((le_max_left _ _).trans hv_low_le) hΓ2b_vp_0 hΓ2b_vp_cont hΓ2b_vp_skel
    -- Step 3: Run Section 7 strip estimates & Lemma 7.2 (fr_flux) at reference mass r_{b,v}
    let d := b / 2
    have hd_lo : (1 : ℝ) / 2 ≤ d := by dsimp [d]; linarith [hf.hb.1]
    have hd_hi : d ≤ 1 := by dsimp [d]; linarith [hf.hb.2]
    have hd_eq : d = (M : ℝ) * ε := by
      dsimp [d]; rw [hf.hb_eq, hN_even]; push_cast; ring
    have hr_bv_ti : ∀ i : I, ∀ k : Fin (M - 1),
        r_bv i = v - 12 * lam i * freeResolvent (prodHeat p_t1 p_x) v (embedT k, i) (embedT k, i) +
          96 * lam i * ∑ y, prodWeight N ε w y * lam y.2 *
            (freeResolvent (prodHeat p_t1 p_x) v (embedT k, i) y) ^ 3 := by
      intro i k
      have hti := (hcomp.1 v hv_ge1 (embedT k) 0 i).1
      dsimp [r_bv]; rw [← hti]
      unfold prodRefBareMass refBareMass; dsimp; ring
    have hΓv_nonneg : ∀ x y, 0 ≤ Γ_v_fam 1 x y :=
      (hΓv_skel 1 ⟨zero_le_one, le_rfl⟩).nonneg
    have hfree_L2 : ∀ x, wL2Sq (prodWeight N ε w) (freeResolvent (prodHeat p_t1 p_x) v x) ≤ C_L2 := by
      intro x
      have h1 := freeResolvent_row_L2 hp1 hv_ge1 x
      have hi1 : (Real.sqrt v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hv_ge1)
      have hCtC0 : 0 < C_t * C₀ := mul_pos hCt hC₀
      dsimp [C_L2, A₀]
      nlinarith
    have hstrip_est := fr_strip_estimates hM hf.hpt1.hε hd_eq hd_hi hv_ge1 hpx.hw
      hlam0 hlam_hi hlam_pos hembed_inj hembed_dist hr_bv_ti
      (freeResolvent_nonneg hp1) hΓv_nonneg hGstrip_nonneg hGstrip_le_Γ
      hboot_v.2.1 hboot_v.2.2.1 hfree_L2
      (fr_jump_time_half hf.hpt1 hpx hv_ge1) hGstrip_loss
    have hflux := (fr_flux hM hpx.hLx hd_lo hd_hi hd_eq hf.hpt1.hε hpx.hw hlam0 hGstrip_nonneg
      hGstrip_skel1 hstrip_est.1 hstrip_est.2 ((le_max_right _ _).trans hv_info_le)).2
    -- Step 4: Run Section 8 mutual information bound I_YZ_v ≤ 10 (2 C_free + 1) A
    have hfree_antipode : ∀ i j : I,
        freeResolvent (prodHeat p_t1 p_x) v (0, i) ((M : ZMod N), j) ≤ C_free / d := by
      intro i j
      have hd_M_pos : 0 < d1 0 (M : ZMod N) := by linarith [hf.hb.1, hantipode_d1]
      have hfo := fr_free_off_diag hf.hpt1 hpx hv_ge1
        (x := (0, i)) (y := ((M : ZMod N), j)) hd_M_pos
      dsimp at hfo
      refine hfo.trans ?_
      dsimp [C_free, d]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith [hf.hb.1]) hantipode_d1
    have hmi_ub := fr_slice_mutual_info_le hM hf.hpt1.hε hd_lo
      (by dsimp [C_free]; positivity) hpx.hw hGstrip_nonneg hGstrip_symm
      (fun i j => hboot_v.2.1 (0, i) ((M : ZMod N), j)) hfree_antipode hflux hmi_dom
    have href_log_ub : 2 * Real.log (Z_b 0) - Real.log (Z_2b 0) ≤
        20 * (2 * C_free + 1) * (∑ i : I, w i) := by
      linarith [htrace_ref, hmi_ub]
    -- Step 5: Combine low-mass bounds + high-mass bounds + free period comparison at v'
    have hdiag_diff_s : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ i : I,
        |G_b s (0, i) (0, i) - G_2b s (0, i) (0, i)| ≤ 2 * C_low + 2 + C_diag_per := by
      intro s hs i
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
      have h1 := hlow_b s hs (fun j =>
        ⟨(href.2.2.2.2.2.2.2 s hs_Icc 0 0 j).1, (href.2.2.2.2.2.2.2 s hs_Icc 0 0 j).2.1⟩) i
      have h2 := hboot_b_vp.2.1 (0, i) (0, i)
      have h3 := (hcomp.1 v' hv'_ge1 0 0 i).2.2.1
      have h4 := hboot_2b_vp.2.1 (0, i) (0, i)
      have h5 := hlow_2b s hs (fun j =>
        ⟨(href.2.2.2.2.2.2.2 s hs_Icc 0 0 j).2.2.1, (href.2.2.2.2.2.2.2 s hs_Icc 0 0 j).2.2.2⟩) i
      rw [abs_sub_comm] at h4 h5
      have hsplit : G_b s (0, i) (0, i) - G_2b s (0, i) (0, i) =
          (G_b s (0, i) (0, i) - Γ_b_vp_fam 1 (0, i) (0, i)) +
          (Γ_b_vp_fam 1 (0, i) (0, i) - freeResolvent (prodHeat p_t1 p_x) v' (0, i) (0, i)) +
          (freeResolvent (prodHeat p_t1 p_x) v' (0, i) (0, i) -
            freeResolvent (prodHeat p_t2 p_x) v' (0, i) (0, i)) +
          (freeResolvent (prodHeat p_t2 p_x) v' (0, i) (0, i) - Γ_2b_vp_fam 1 (0, i) (0, i)) +
          (Γ_2b_vp_fam 1 (0, i) (0, i) - G_2b s (0, i) (0, i)) := by ring
      rw [hsplit]
      have ha1 := abs_add_le
        ((G_b s (0, i) (0, i) - Γ_b_vp_fam 1 (0, i) (0, i)) +
          (Γ_b_vp_fam 1 (0, i) (0, i) - freeResolvent (prodHeat p_t1 p_x) v' (0, i) (0, i)) +
          (freeResolvent (prodHeat p_t1 p_x) v' (0, i) (0, i) -
            freeResolvent (prodHeat p_t2 p_x) v' (0, i) (0, i)) +
          (freeResolvent (prodHeat p_t2 p_x) v' (0, i) (0, i) - Γ_2b_vp_fam 1 (0, i) (0, i)))
        (Γ_2b_vp_fam 1 (0, i) (0, i) - G_2b s (0, i) (0, i))
      have ha2 := abs_add_le
        ((G_b s (0, i) (0, i) - Γ_b_vp_fam 1 (0, i) (0, i)) +
          (Γ_b_vp_fam 1 (0, i) (0, i) - freeResolvent (prodHeat p_t1 p_x) v' (0, i) (0, i)) +
          (freeResolvent (prodHeat p_t1 p_x) v' (0, i) (0, i) -
            freeResolvent (prodHeat p_t2 p_x) v' (0, i) (0, i)))
        (freeResolvent (prodHeat p_t2 p_x) v' (0, i) (0, i) - Γ_2b_vp_fam 1 (0, i) (0, i))
      have ha3 := abs_add_le
        ((G_b s (0, i) (0, i) - Γ_b_vp_fam 1 (0, i) (0, i)) +
          (Γ_b_vp_fam 1 (0, i) (0, i) - freeResolvent (prodHeat p_t1 p_x) v' (0, i) (0, i)))
        (freeResolvent (prodHeat p_t1 p_x) v' (0, i) (0, i) -
          freeResolvent (prodHeat p_t2 p_x) v' (0, i) (0, i))
      have ha4 := abs_add_le
        (G_b s (0, i) (0, i) - Γ_b_vp_fam 1 (0, i) (0, i))
        (Γ_b_vp_fam 1 (0, i) (0, i) - freeResolvent (prodHeat p_t1 p_x) v' (0, i) (0, i))
      dsimp [C_low]
      linarith
    have hC_low_0 : 0 ≤ C_low := by
      have : 0 < lowMassField lam_min a₀ := zero_lt_one.trans_le (le_max_left _ _)
      change 0 ≤ (1 + lowMassField lam_min a₀ / (2 * lam_min)) +
        a₀ * (4 * max 0 B_Γ + 8 / lam_min)
      positivity
    have hΔ_0 : 0 ≤ 2 * C_low + 2 + C_diag_per := by
      dsimp [C_diag_per]; have := hf.hpt1.hCt; have := hpx.hC₀; positivity
    have hr_span : ∀ i : I, |r_bv i - r i| ≤ a₁ := fun i => by
      rw [abs_of_nonneg (href.2.2.2.2.2.2.1 i).1]
      exact (href.2.2.2.2.2.2.1 i).2
    have hinterp := fr_thermal_interpolation_step (fun i => (hpx.hw i).le)
      (by linarith [hf.hb.1]) hf.hb_eq ha₁_0 hΔ_0 hr_span
      hlogZb_cont hlogZ2b_cont hlogZb_deriv hlogZ2b_deriv hGb_ti hG2b_ti hdiag_diff_s
    have hsum_w_0 : 0 ≤ ∑ i : I, w i := Finset.sum_nonneg fun i _ => (hpx.hw i).le
    have hb_le2 : b * a₁ * (2 * C_low + 2 + C_diag_per) * (∑ i : I, w i) ≤
        2 * a₁ * (2 * C_low + 2 + C_diag_per) * (∑ i : I, w i) := by
      have : b ≤ 2 := hf.hb.2
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this ha₁_0) hΔ_0) hsum_w_0
    have hdiff_le : (2 * Real.log (Z_b 1) - Real.log (Z_2b 1)) -
        (2 * Real.log (Z_b 0) - Real.log (Z_2b 0)) ≤
        2 * a₁ * (2 * C_low + 2 + C_diag_per) * (∑ i : I, w i) :=
      ((le_abs_self _).trans hinterp).trans hb_le2
    unfold thermalBoundConst
    change 2 * Real.log (Z_b 1) - Real.log (Z_2b 1) ≤
      (20 * (2 * C_free + 1) + 2 * a₁ * (2 * C_low + 2 + C_diag_per)) * (∑ i : I, w i)
    linarith
  · -- Empty spatial graph I: ∑ i : I, w i = 0, and both log-partition derivatives vanish identically
    haveI : IsEmpty I := not_nonempty_iff.mp hne_I
    haveI : IsEmpty (ZMod N × I) := ⟨fun x => IsEmpty.false x.2⟩
    haveI : IsEmpty (ZMod (2 * N) × I) := ⟨fun y => IsEmpty.false y.2⟩
    have hsum0 : (∑ i : I, w i) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    have hmi0 : I_YZ_v ≤ 0 := by
      refine hmi_dom.trans (le_of_eq ?_)
      rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    let F0 : ℝ → ℝ := fun s => 2 * Real.log (Z_b s) - Real.log (Z_2b s)
    have hF0_cont : ContinuousOn F0 (Set.Icc 0 1) :=
      (continuousOn_const.mul hlogZb_cont).sub hlogZ2b_cont
    have hF0_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F0 0 s := by
      intro s hs
      refine hasDerivAt_fn_congr (((hlogZb_deriv s hs).const_mul 2).sub (hlogZ2b_deriv s hs))
        (fun u => by simp [F0]) ?_
      rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.univ_eq_empty, Finset.sum_empty]
      ring
    obtain ⟨_, _, hmvt0⟩ := exists_hasDerivAt_eq_slope F0 (fun _ => 0)
      zero_lt_one hF0_cont hF0_deriv
    have hF1_eq : F0 1 - F0 0 = 0 := by
      rw [sub_zero, div_one] at hmvt0; exact hmvt0.symm
    dsimp [F0] at hF1_eq
    rw [hsum0, mul_zero]
    linarith [hF1_eq, htrace_ref, hmi0]

end Ordered.Thermal
end
end
