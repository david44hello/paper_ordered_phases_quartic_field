-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltBackGrowth

/-! Continuity in time and boundedness of the drift at a fixed graph. The constants here depend on the graph. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical InnerProductSpace
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

section BackPath
variable {k : ℕ} {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}
  {κ β a v : Fin k → ℝ} {A₀ M A c : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem back_resolvent_bound (h : MarkovHeatSemigroup G.w L T A₀) {t : ℝ} (ht : t ≥ 1)
    (i j : Fin k) : |freeResolvent T t i j| ≤ (G.w j)⁻¹ := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  have h₁ : G.w j * freeResolvent T t i j ≤ 1/t := by
    rw [← freeResolvent_row_sum h hp i]
    exact Finset.single_le_sum (f := fun j => G.w j * freeResolvent T t i j)
      (fun l _ => mul_nonneg (h.hω l).le (freeResolvent_nonneg h i l)) (Finset.mem_univ j)
  rw [abs_of_nonneg (freeResolvent_nonneg h i j),← one_div,le_div_iff₀' (h.hω j)]
  exact h₁.trans ((div_le_one hp).mpr ht)

theorem back_resolvent_continuous (h : MarkovHeatSemigroup G.w L T A₀) (i j : Fin k) :
    ContinuousOn (fun t => freeResolvent T t i j) (Ici 1) := by
  unfold freeResolvent
  refine continuousOn_of_dominated (bound := fun s => (G.w j)⁻¹ * Real.exp (-1*s)) ?_ ?_
    ((integrableOn_exp_neg_mul_Ioi one_pos 0).const_mul _) ?_
  · intro t _
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (h.continuous_p i j)).aestronglyMeasurable
  · intro t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs : 0 < s := hs
    have ht : 1 ≤ t := ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (h.nonneg s hs.le i j)),
      mul_comm (G.w j)⁻¹]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (h.le_inv_weight hs.le i j)
      (h.nonneg s hs.le i j) (Real.exp_pos _).le
    nlinarith
  · exact .of_forall fun s => by fun_prop

theorem back_process_resolvent [IsProbabilityMeasure P] (h : MarkovHeatSemigroup G.w L T A₀)
    (i j : Fin k) : BackProcess P (fun t _ => freeResolvent T t i j) :=
  .coefficient (back_resolvent_continuous h i j) fun _ ht => back_resolvent_bound h ht i j

theorem back_process_square [IsProbabilityMeasure P] (h : MarkovHeatSemigroup G.w L T A₀)
    (i j : Fin k) : BackProcess P (fun t _ => square G T t i j) := by
  unfold square
  exact .sum _ fun l => ((BackProcess.const _).mul (back_process_resolvent h i l)).mul
    (back_process_resolvent h l j)

theorem back_process_X {h : MarkovHeatSemigroup G.w L T A₀} (F : Flow G h κ β Ω P) (i : Fin k) :
    BackProcess P (fun t x => F.X t x i) where
  meas := (measurable_pi_apply i).comp (F.joint.1.comp
    ((measurable_fst.max measurable_const).prodMk measurable_snd))
  curve s hs := BackProcess.curve_of_square (f := fun t x => F.X t x i)
    ((measurable_pi_apply i).comp (F.joint.1.comp
      ((measurable_fst.max measurable_const).prodMk measurable_snd)))
    (fun t ht => ((F.moments 2 i).choose_spec t ht).1.1) hs (by
      rcases eq_or_lt_of_le (show (1:ℝ) ≤ s from hs) with h | h
      · subst h
        exact (F.continuous 1 le_rfl i).1
      · exact ((F.continuous s hs i).2.2 h).1.mono_left nhdsWithin_le_nhds)
  moments q := by
    obtain ⟨m,hm⟩ := F.moments q i
    exact ⟨m,fun t ht => ⟨(hm t ht).1.1,(hm t ht).2.1⟩⟩

theorem back_process_g {h : MarkovHeatSemigroup G.w L T A₀} (F : Flow G h κ β Ω P) (i : Fin k) :
    BackProcess P (fun t x => F.g t x i) where
  meas := (measurable_pi_apply i).comp (F.joint.2.2.comp
    ((measurable_fst.max measurable_const).prodMk measurable_snd))
  curve s hs := BackProcess.curve_of_square (f := fun t x => F.g t x i)
    ((measurable_pi_apply i).comp (F.joint.2.2.comp
      ((measurable_fst.max measurable_const).prodMk measurable_snd)))
    (fun t ht => ((F.moments 2 i).choose_spec t ht).1.2.2) hs (by
      rcases eq_or_lt_of_le (show (1:ℝ) ≤ s from hs) with h | h
      · subst h
        exact (F.continuous 1 le_rfl i).2.1
      · exact ((F.continuous s hs i).2.2 h).2.mono_left nhdsWithin_le_nhds)
  moments q := by
    obtain ⟨m,hm⟩ := F.moments q i
    exact ⟨m,fun t ht => ⟨(hm t ht).1.2.2,(hm t ht).2.2.2⟩⟩

section Closure
variable [IsProbabilityMeasure P] {S : ℝ → Scale.Graph (Fin k)} {H : ℝ → Fin k → Fin k → ℝ}
  {X g : ℝ → Ω → Fin k → ℝ}

/-- Coefficients of the scale graphs which are constant in time, or processes. -/
structure BackCoefficients (P : Measure Ω) (S : ℝ → Scale.Graph (Fin k)) : Prop where
  w : ∀ i, BackProcess P (fun t _ => (S t).w i)
  lam : ∀ i, BackProcess P (fun t _ => (S t).lam i)
  b : ∀ i, BackProcess P (fun t _ => (S t).b i)
  C : ∀ i j, BackProcess P (fun t _ => (S t).C i j)
  K : ∀ i j, BackProcess P (fun t _ => (S t).K i j)

variable (hS : BackCoefficients P S) (hX : ∀ i, BackProcess P (fun t x => X t x i))
include hS hX

theorem back_process_deriv₁ (i : Fin k) :
    BackProcess P (fun t x => (S t).deriv₁ i (X t x i)) := by
  unfold Scale.Graph.deriv₁ Scale.Graph.D Scale.Graph.Q
  exact ((((BackProcess.const 4).mul (hS.lam i)).mul (((hX i).pow 3).sub
    (((BackProcess.const 3).mul ((hS.C i i).sub (hS.K i i))).mul (hX i))))).add
      (((BackProcess.const 2).mul (hS.b i)).mul (hX i))

theorem back_process_deriv₂ (i : Fin k) :
    BackProcess P (fun t x => (S t).deriv₂ i (X t x i)) := by
  unfold Scale.Graph.deriv₂ Scale.Graph.D Scale.Graph.Q
  exact (((BackProcess.const 12).mul (hS.lam i)).mul (((hX i).pow 2).sub
    ((hS.C i i).sub (hS.K i i)))).add ((BackProcess.const 2).mul (hS.b i))

theorem back_process_third (i : Fin k) :
    BackProcess P (fun t x => Polynomial.third (S t) i (X t x i)) := by
  unfold Polynomial.third
  exact ((BackProcess.const 24).mul (hS.lam i)).mul (hX i)

omit hX in
theorem back_process_cube {u : Fin k → ℝ → Ω → ℝ} (hu : ∀ i, BackProcess P (u i)) (i j : Fin k) :
    BackProcess P (fun t x => Polynomial.cube (S t) i j (u i t x) (u j t x)) := by
  unfold Polynomial.cube
  exact ((((hS.C i j).pow 3).sub ((hS.K i j).pow 3)).mul (hu i)).add
    (((hS.K i j).pow 3).mul ((hu i).sub (hu j)))

theorem back_process_p (i : Fin k) :
    BackProcess P (fun t x => Polynomial.p (S t) (X t x) i) := back_process_deriv₁ hS hX i

theorem back_process_r (i : Fin k) :
    BackProcess P (fun t x => Polynomial.r (S t) (X t x) i) := by
  unfold Polynomial.r Scale.single Polynomial.row
  exact .sum _ fun j => (hS.w j).mul
    (((((((BackProcess.const 96).mul (hS.lam i)).mul (hS.lam j)).mul
      (back_process_cube hS (u := fun i t x => X t x i) hX i j)).sub
      (((hS.K i j).mul (back_process_deriv₂ hS hX i)).mul (back_process_deriv₁ hS hX j)))).sub
      (((((hS.K i j).pow 2).div_const 2).mul (back_process_third hS hX i)).mul
        (back_process_deriv₂ hS hX j)))

theorem back_process_hessian {u : ℝ → Ω → Fin k → ℝ} (hu : ∀ i, BackProcess P (fun t x => u t x i))
    (i : Fin k) : BackProcess P (fun t x => Polynomial.hessian (S t) (X t x) (u t x) i) := by
  unfold Polynomial.hessian Scale.single Polynomial.hessianRow
  exact .sum _ fun j => (hS.w j).mul
    ((((((BackProcess.const 96).mul (hS.lam i)).mul (hS.lam j)).mul
      (back_process_cube hS (u := fun i t x => u t x i) hu i j)).sub
      ((hS.K i j).mul ((((back_process_third hS hX i).mul (hu i)).mul (back_process_deriv₁ hS hX j)).add
        (((back_process_deriv₂ hS hX i).mul (back_process_deriv₂ hS hX j)).mul (hu j))))).sub
      ((((hS.K i j).pow 2).div_const 2).mul
        (((((BackProcess.const 24).mul (hS.lam i)).mul (hu i)).mul (back_process_deriv₂ hS hX j)).add
          (((back_process_third hS hX i).mul (back_process_third hS hX j)).mul (hu j)))))

omit hX in
theorem back_process_act (hH : ∀ i j, BackProcess P (fun t _ => H t i j))
    {u : ℝ → Ω → Fin k → ℝ} (hu : ∀ i, BackProcess P (fun t x => u t x i)) (i : Fin k) :
    BackProcess P (fun t x => Weighted.act (S t).w (H t) (u t x) i) := by
  unfold Weighted.act
  exact .sum _ fun j => ((hS.w j).mul (hH i j)).mul (hu j)

theorem back_process_total (hH : ∀ i j, BackProcess P (fun t _ => H t i j))
    (hg : ∀ i, BackProcess P (fun t x => g t x i)) (i : Fin k) :
    BackProcess P (fun t x => backTotal (S t) (H t) (X t x) (g t x) i) := by
  unfold backTotal
  exact ((back_process_deriv₂ hS hX i).mul (back_process_act hS hH
    (fun l => (hg l).sub (back_process_p hS hX l)) i)).add
      (back_process_hessian hS hX (back_process_act hS hH hg) i)

end Closure

theorem back_coefficients [IsProbabilityMeasure P] (h : MarkovHeatSemigroup G.w L T A₀) :
    BackCoefficients P (scaled G T κ β h.symm) where
  w _ := .const _
  lam _ := .const _
  b _ := .const _
  C _ _ := .const _
  K i j := back_process_resolvent h i j

theorem back_path (hs : Setting G L T κ β a v A₀ M A c) (F : Flow G hs.heat κ β Ω P) :
    let S := scaled G T κ β hs.heat.symm
    let H := square G T
    (Continuous fun t => backLp G v P M fun x =>
      backTotal (S (max t 1)) (H (max t 1)) (F.X (max t 1) x) (F.g (max t 1) x)) ∧
    (∃ m, ∀ t ≥ 1, BackSize G v P M 2 (fun x => backRest (S t) (F.X t x) (F.g t x)) m) ∧
    Measurable (fun z : ℝ × (Fin k × Ω) =>
      backTotal (S (max z.1 1)) (H (max z.1 1)) (F.X (max z.1 1) z.2.2) (F.g (max z.1 1) z.2.2) z.2.1) := by
  intro S H
  have := F.prob
  have hw := hs.heat.hω
  have hv (i) := (hs.weight.positive i).1
  have hM := hs.weight.mass_pos
  have hS : BackCoefficients P S := back_coefficients hs.heat
  have hX := back_process_X F
  have hg := back_process_g F
  have ht := back_process_total (H := H) hS hX (back_process_square hs.heat) hg
  refine ⟨back_process_continuous hw hv hM ht,?_,back_process_joint ht⟩
  exact back_process_size hw hv hM (f := fun i t x => backRest (S t) (F.X t x) (F.g t x) i)
    fun i => (hg i).sub ((back_process_p hS hX i).add (back_process_r hS hX i))

/-- All moments of the endpoint. The quartic weight dominates every polynomial. -/
theorem back_ends (hs : Setting G L T κ β a v A₀ M A c) (F : Flow G hs.heat κ β Ω P) (q : ℕ)
    (i : Fin k) : Integrable (fun x => |F.Φ x i|^q) P := by
  have := F.prob
  have := hs.prob
  have hw := hs.heat.hω
  have hc : 0 < c := hs.heat.hA₀.trans_le hs.heat_le
  have hκ (i) : 0 < κ i := (inv_pos.mpr hc).trans_le (hs.quartic i).1
  let D (y : Fin k → ℝ) := G.weightFn κ β y / G.Z κ β
  have hZ : 0 ≤ G.Z κ β := integral_nonneg fun y => (Real.exp_pos _).le
  have hD (y) : 0 ≤ D y := div_nonneg (Real.exp_pos _).le hZ
  have hDm : Measurable D := (G.weight_meas κ β).div_const _
  have hDi : Integrable D G.μ := (G.weight_int κ β hκ).div_const _
  have hlaw : P.map F.Φ = G.μ.withDensity fun y => ENNReal.ofReal (D y) := by
    refine Measure.ext fun s h => ?_
    rw [withDensity_apply _ h,Measure.map_apply F.measurable h,
      ← ofReal_integral_eq_lintegral_ofReal hDi.integrableOn (.of_forall hD),← ofReal_measureReal]
    congr 1
    have h₁ := F.gibbs (s.indicator 1) (measurable_one.indicator h)
    have h₂ : (∫ x, s.indicator (1 : (Fin k → ℝ) → ℝ) (F.Φ x) ∂P) = P.real (F.Φ ⁻¹' s) := by
      rw [← integral_indicator_one (F.measurable h)]
      rfl
    rw [← h₂,h₁,← integral_div,← integral_indicator h]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ s <;> simp [hy,D]
  let b (j : Fin k) := β j - if j = i then (G.w i)⁻¹ else 0
  have hb (y : Fin k → ℝ) : G.weightFn κ β y * Real.exp (y i^2) =
      Real.exp (G.C i i) * G.weightFn κ b y := by
    unfold Collars.Grid.weightFn
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    have h : G.action κ β y - G.action κ b y = y i^2 - G.C i i := by
      unfold Collars.Grid.action Scale.single
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp only [b,Scale.wick,if_true,Bool.false_eq_true,if_false]
        have := (hw i).ne'
        field_simp
        ring
      · intro j _ hj
        simp only [b,hj,if_false,sub_zero,sub_self]
      · simp
    linarith
  have hpow (y : ℝ) : |y|^q ≤ (q.factorial:ℝ) * Real.exp 1 * Real.exp (y^2) := by
    have h := Real.pow_div_factorial_le_exp _ (abs_nonneg y) q
    rw [div_le_iff₀ (by positivity),mul_comm] at h
    refine h.trans ?_
    rw [mul_assoc,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [sq_nonneg (|y| - 1),sq_abs y]
  have hmoment : Integrable (fun y : Fin k → ℝ => |y i|^q) (P.map F.Φ) := by
    rw [hlaw,integrable_withDensity_iff hDm.ennreal_ofReal (.of_forall fun y => ENNReal.ofReal_lt_top)]
    refine ((G.weight_int κ b hκ).const_mul
      ((q.factorial:ℝ) * Real.exp 1 * Real.exp (G.C i i) / G.Z κ β)).mono'
      (by have := hDm; fun_prop) (.of_forall fun y => ?_)
    rw [ENNReal.toReal_ofReal (hD y),Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) (hD y))]
    calc
      _ ≤ (q.factorial:ℝ) * Real.exp 1 * Real.exp (y i^2) * D y :=
        mul_le_mul_of_nonneg_right (hpow _) (hD y)
      _ = (q.factorial:ℝ) * Real.exp 1 / G.Z κ β * (G.weightFn κ β y * Real.exp (y i^2)) := by
        unfold D; ring
      _ = _ := by rw [hb]; ring
  exact (integrable_map_measure hmoment.aestronglyMeasurable F.measurable.aemeasurable).mp hmoment

/-- The gradient at the endpoint and along the path are square integrable. -/
theorem back_endpoint (hs : Setting G L T κ β a v A₀ M A c) (F : Flow G hs.heat κ β Ω P) :
    MemLp (fun z : Fin k × Ω => Polynomial.p (final G κ β) (F.Φ z.2) z.1 +
      Polynomial.r (final G κ β) (F.Φ z.2) z.1) 2 (local' G v P M) ∧
    ∀ t ≥ 1, MemLp (fun z : Fin k × Ω => F.X t z.2 z.1) 2 (local' G v P M) ∧
      MemLp (fun z : Fin k × Ω => F.Y t z.2 z.1) 2 (local' G v P M) ∧
      MemLp (fun z : Fin k × Ω => F.g t z.2 z.1) 2 (local' G v P M) := by
  have := F.prob
  have hw := hs.heat.hω
  have hv (i) := (hs.weight.positive i).1
  have hM := hs.weight.mass_pos
  have hS : BackCoefficients P (fun _ => final G κ β) :=
    ⟨fun _ => .const _,fun _ => .const _,fun _ => .const _,fun _ _ => .const _,fun _ _ => .const _⟩
  have hΦ (i) : BackProcess P (fun _ x => F.Φ x i) :=
    .fixed ((measurable_pi_apply i).comp F.measurable) (back_ends hs F · i)
  refine ⟨back_process_mem hw hv hM (f := fun i _ x => Polynomial.p (final G κ β) (F.Φ x) i +
    Polynomial.r (final G κ β) (F.Φ x) i) (fun i => (back_process_p hS (X := fun _ => F.Φ) hΦ i).add
      (back_process_r hS (X := fun _ => F.Φ) hΦ i)) le_rfl,fun t ht => ⟨?_,?_,?_⟩⟩
  · exact back_process_mem hw hv hM (back_process_X F) ht
  · exact back_mem_of hw hv hM (fun i => (measurable_pi_apply i).comp
      (F.joint.2.1.comp measurable_prodMk_left)) fun i => ((F.moments 2 i).choose_spec t ht).1.2.1
  · exact back_process_mem hw hv hM (back_process_g F) ht

/-- The drift of the path as an integrable function of time, for the coupling identity. -/
theorem back_coupling (hs : Setting G L T κ β a v A₀ M A c) (F : Flow G hs.heat κ β Ω P)
    {B : ℝ → Lp ℝ 2 (local' G v P M) →L[ℝ] Lp ℝ 2 (local' G v P M)}
    (hB : ∀ t ≥ 1, ∀ f, B t f =ᵐ[local' G v P M] fun z => ∑ j, G.w j * square G T t z.1 j * f (j,z.2)) :
    ∀ t ≥ 1, backLp G v P M (F.X t) - backLp G v P M (F.Y t) =
      -∫ s in Ioc 1 t, B s (backLp G v P M (F.g s)) := by
  intro t ht
  have := F.prob
  have hw := hs.heat.hω
  have hv (i) := (hs.weight.positive i).1
  have hM := hs.weight.mass_pos
  have := back_finite (G := G) (v := v) (P := P) (M := M)
  obtain ⟨-,hmem⟩ := back_endpoint hs F
  let f (i : Fin k) (s : ℝ) (x : Ω) := ∑ j, G.w j * square G T s i j * F.g s x j
  have hf (i) : BackProcess P (f i) := .sum _ fun j =>
    ((BackProcess.const _).mul (back_process_square hs.heat i j)).mul (back_process_g F j)
  have he (s : ℝ) (h : 1 ≤ s) : B s (backLp G v P M (F.g s)) = backLp G v P M fun x i => f i s x := by
    refine Lp.ext (((hB s h _).trans ?_).trans (back_class (back_process_mem hw hv hM hf h)).symm)
    have hg := (back_ae hw hv hM).mp (back_class (hmem s h).2.2)
    refine (back_ae hw hv hM).mpr fun i => ?_
    filter_upwards [ae_all_iff.mpr hg] with x hx
    exact Finset.sum_congr rfl fun j _ => by rw [hx j]
  have hs₀ (s : ℝ) (h : s ∈ Ioc 1 t) : max s 1 = s := max_eq_left h.1.le
  have hint : IntegrableOn (fun s => B s (backLp G v P M (F.g s))) (Ioc 1 t) := by
    refine ((back_process_continuous hw hv hM hf).integrableOn_Ioc (a := 1) (b := t)).congr_fun
      (fun s h => ?_) measurableSet_Ioc
    simp only [hs₀ s h]
    exact (he s h.1.le).symm
  have hI := back_integral (φ := fun s (z : Fin k × Ω) => f z.1 (max s 1) z.2) measurableSet_Ioc
      (back_process_joint hf) hint fun s h => by
    simp only [hs₀ s h]
    rw [he s h.1.le]
    exact back_class (back_process_mem hw hv hM hf h.1.le)
  refine Lp.ext ?_
  have hX := back_class (hmem t ht).1
  have hY := back_class (hmem t ht).2.1
  have hd : ∀ᵐ z ∂local' G v P M, F.X t z.2 z.1 - F.Y t z.2 z.1 =
      -∫ s in Ioc 1 t, f z.1 s z.2 :=
    (back_ae hw hv hM).mpr fun i => by filter_upwards [F.drift] with x hx using hx t ht i
  filter_upwards [Lp.coeFn_sub (backLp G v P M (F.X t)) (backLp G v P M (F.Y t)),
    Lp.coeFn_neg (∫ s in Ioc 1 t, B s (backLp G v P M (F.g s))),hX,hY,hd,hI] with z h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,h₂,Pi.sub_apply,Pi.neg_apply,h₃,h₄,h₅,h₆]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun s h => by simp only [hs₀ s h]

end BackPath

end Ordered.Profile.Built
end
