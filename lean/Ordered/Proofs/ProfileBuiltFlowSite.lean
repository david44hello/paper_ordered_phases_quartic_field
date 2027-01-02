-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlow
public import Ordered.Proofs.ProfileBuiltFlowModes
public import Ordered.Proofs.ProfileBuiltFlowSame

/-! From mode coordinates to sites: the free law of the terminal field, the
exponential moments of Gaussian vectors, and the action with its gradient. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Profile.Built.FlowSite
open ScaleEvolution Thermal FlowPath Collars

section Exponential
variable {I : Type} [Fintype I]

lemma coord_white (k : I) : Test (fun y : I → ℝ => y k) :=
  test_of (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k) fun _ => rfl

/-- Exponential moments of independent centered normals. -/
lemma normal_exp (d a : I → ℝ) :
    Integrable (fun y : I → ℝ => Real.exp (∑ k, a k * y k)) (independentNormal d) ∧
      (∫ y, Real.exp (∑ k, a k * y k) ∂independentNormal d) =
        Real.exp ((∑ k, a k ^ 2 * ((d k).toNNReal : ℝ))/2) := by
  have he (y : I → ℝ) : Real.exp (∑ k, a k * y k) = ∏ k, Real.exp (a k * y k) := Real.exp_sum _ _
  simp_rw [he]
  unfold independentNormal
  have hi (k : I) : Integrable (fun y : ℝ => Real.exp (a k * y)) (gaussianReal 0 (d k).toNNReal) :=
    integrable_exp_mul_gaussianReal (a k)
  refine ⟨Integrable.fintype_prod (f := fun k y => Real.exp (a k * y)) hi,?_⟩
  rw [integral_fintype_prod_eq_prod (f := fun k y => Real.exp (a k * y))]
  have hm (k : I) : (∫ y, Real.exp (a k * y) ∂gaussianReal 0 (d k).toNNReal) =
      Real.exp (a k ^ 2 * ((d k).toNNReal : ℝ)/2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := (d k).toNNReal)) (a k)
    unfold mgf at h
    simp only [id_eq] at h
    rw [h]
    congr 1
    ring
  simp_rw [hm]
  rw [← Real.exp_sum,Finset.sum_div]

end Exponential

variable {k : ℕ} {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}

abbrev Modes' (k : ℕ) := ScaleEvolution.Modes (Fin k → ℝ) (Fin k)

lemma synth_apply (M : Modes' k) (y : Fin k → ℝ) (i : Fin k) :
    M.synth y i = ∑ l, y l * M.b l i := by
  change (∑ l, y l • M.b l) i = _
  simp [Finset.sum_apply]

/-- The quadratic form of the graph is diagonal in the modes. -/
lemma quadratic_modes (hL : GraphLaplacian G.w L) (F : FlowModes.Frame G.w L T) (y : Fin k → ℝ) :
    quadratic G.w (conductance G L) (F.M.synth y) = PhysicalSpin.Noise.energy F.M.mass y := by
  let x := F.M.synth y
  have h₁ : (∑ i, ∑ j, conductance G L i j * (x i - x j)^2) =
      2 * ∑ i, G.w i * x i * matAct L x i := by
    have e₁ : (∑ i, ∑ j, conductance G L i j * (x i - x j)^2) =
        ∑ i, ∑ j, (2 * (G.w i * x i * (L i j * x j)) - G.w i * x i ^ 2 * L i j -
          x j ^ 2 * (G.w j * L j i)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← hL.symm i j]
      unfold conductance
      split_ifs with h
      · subst h; ring
      · ring
    rw [e₁]
    simp_rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j => x j ^ 2 * (G.w j * L j i))]
    simp_rw [← Finset.mul_sum,hL.row_sum_zero]
    simp [matAct]
  have h₂ (i) : matAct L x i = ∑ l, y l * ((F.M.mass l - 1) * F.M.b l i) := by
    unfold matAct x
    simp_rw [synth_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← F.eigen l i]
    unfold matAct
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h₃ : (∑ i, G.w i * x i ^ 2) + ∑ i, G.w i * x i * matAct L x i = ∑ l, F.M.mass l * y l ^ 2 := by
    have e₁ : (∑ i, G.w i * x i ^ 2) + ∑ i, G.w i * x i * matAct L x i =
        ∑ i, G.w i * x i * ∑ l, y l * F.M.mass l * F.M.b l i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h₂,sq,← mul_assoc,← mul_add]
      congr 1
      change F.M.synth y i + _ = _
      rw [synth_apply,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e₁]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hp := F.M.project F.ortho y l
    calc (∑ i, G.w i * x i * (y l * F.M.mass l * F.M.b l i)) =
        y l * F.M.mass l * ∑ i, G.w i * F.M.b l i * x i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [show (∑ i, G.w i * F.M.b l i * x i) = y l from hp]; ring
  unfold quadratic PhysicalSpin.Noise.energy
  change ((∑ i, G.w i * x i ^ 2) + (∑ i, ∑ j, conductance G L i j * (x i - x j)^2)/2)/2 = _
  rw [h₁,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),h₃,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The free law of the graph is the law of the terminal field. -/
theorem terminal_law (hL : GraphLaplacian G.w L) (hf : Free G (conductance G L))
    (F : FlowModes.Frame G.w L T) (B : Input F.M μ) : μ.map B.Φ = G.μ := by
  have hG := hf.prob
  obtain ⟨z,hz⟩ := hf.density
  let Q := fun x => Real.exp (-quadratic G.w (conductance G L) x)
  have hQc : Continuous Q := by unfold Q quadratic; fun_prop
  have hu : z * (volume.withDensity fun x => ENNReal.ofReal (Q x)) univ = 1 := by
    have := hG.measure_univ
    rw [hz] at this
    simpa using this
  have hz0 : z ≠ 0 := by rintro rfl; simp at hu
  have hzt : z ≠ ∞ := by
    rintro rfl
    rcases eq_or_ne ((volume.withDensity fun x => ENNReal.ofReal (Q x)) univ) 0 with h | h
    · rw [h,mul_zero] at hu; exact zero_ne_one hu
    · rw [ENNReal.top_mul h] at hu; exact ENNReal.top_ne_one hu
  have hzp : 0 < z.toReal := ENNReal.toReal_pos hz0 hzt
  let g := fun x => z.toReal * Q x
  have hg : G.μ = tilt volume g := by
    rw [hz]
    unfold tilt
    rw [← withDensity_smul _ hQc.measurable.ennreal_ofReal]
    congr 1
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,g]
    rw [ENNReal.ofReal_mul hzp.le,ENNReal.ofReal_toReal hzt]
  have hY : μ.map B.Y = tilt volume (PhysicalSpin.Noise.pdf F.M.mass) := by
    rw [B.Y_law]
    have h := PhysicalSpin.Noise.gaussian F.M.pos
    have hv : PhysicalSpin.Noise.var F.M.mass = fun i => (F.M.r 0 i).toNNReal := by
      funext i; simp [PhysicalSpin.Noise.var,Modes.r]
    rw [hv] at h
    exact h.symm
  have hmap : μ.map B.Φ = tilt ((tilt volume (PhysicalSpin.Noise.pdf F.M.mass)).map
      F.M.synth.toLinearMap) (fun _ => 1) := by
    rw [← hY]
    have h1 : tilt ((μ.map B.Y).map F.M.synth.toLinearMap) (fun _ => (1:ℝ)) =
        (μ.map B.Y).map F.M.synth.toLinearMap := by unfold tilt; simp
    rw [h1]
    exact (Measure.map_map F.M.synth.continuous.measurable B.my).symm
  have hΦ : Measurable B.Φ := F.M.synth.continuous.measurable.comp B.my
  have hp : IsProbabilityMeasure (μ.map B.Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  rw [hmap] at hp ⊢
  rw [hg] at hG ⊢
  have hn := PhysicalSpin.Noise.norm_pos F.M.pos
  refine linear_tilt (c := (PhysicalSpin.Noise.norm F.M.mass)⁻¹ * z.toReal⁻¹)
    (Modes.synth_det F.ortho) (PhysicalSpin.Noise.pdf_cont _).measurable
    (fun _ => (PhysicalSpin.Noise.pdf_pos F.M.pos _).le) (hQc.const_mul _ |>.measurable)
    measurable_const (by positivity) (fun y => ?_) hp hG
  have he := quadratic_modes hL F y
  change (PhysicalSpin.Noise.norm F.M.mass)⁻¹ * Real.exp (-PhysicalSpin.Noise.energy F.M.mass y) * 1 =
    _ * (z.toReal * Real.exp (-quadratic G.w (conductance G L) (F.M.synth y)))
  rw [he]
  field_simp

variable (G) (κ β : Fin k → ℝ)

/-- The derivative of the action in volume coordinates. -/
def force (x : Fin k → ℝ) (i : Fin k) :=
  Polynomial.p (final G κ β) x i + Polynomial.r (final G κ β) x i

def well (M : Modes' k) (y : Fin k → ℝ) := G.action κ β (M.synth y)

lemma site_test (M : Modes' k) (i : Fin k) : Test (fun y => M.synth y i) :=
  test_of ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).comp M.synth) fun _ => rfl

lemma force_eq (x : Fin k → ℝ) (i : Fin k) : force G κ β x i =
    κ i * (4 * x i ^ 3 - 12 * G.C i i * x i) + (β i + 48 * κ i * G.cube κ i) * (2 * x i) := by
  unfold force Polynomial.p Polynomial.r Scale.single Polynomial.row Polynomial.cube Scale.Graph.deriv₁
    final Collars.Grid.cube
  simp only [Scale.Graph.D,Scale.Graph.Q,Pi.zero_apply,sub_zero]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,zero_div,sub_zero,add_zero]
  have : (∑ j, G.w j * (96 * κ i * κ j * (G.C i j ^ 3 * x i))) =
      96 * κ i * x i * ∑ j, G.w j * (κ j * G.C i j ^ 3) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  ring

lemma force_test (M : Modes' k) (i : Fin k) : Test (fun y => force G κ β (M.synth y) i) := by
  simp_rw [force_eq]
  have h := site_test M i
  exact ((Test.const (κ i)).mul (((Test.const 4).mul (h.pow 3)).sub
    ((Test.const (12 * G.C i i)).mul h))).add
      ((Test.const (β i + 48 * κ i * G.cube κ i)).mul ((Test.const 2).mul h))

lemma well_test (M : Modes' k) : Test (well G κ β M) := by
  unfold well Collars.Grid.action Scale.single
  refine Test.sum fun i => (Test.const _).mul (((Test.const _).mul ?_).add ((Test.const _).mul ?_))
  · simp only [Scale.wick,ite_true]
    exact (((site_test M i).pow 4).sub ((Test.const (6 * G.C i i)).mul ((site_test M i).pow 2))).add
      (Test.const _)
  · simp only [Scale.wick,Bool.false_eq_true,ite_false]
    exact ((site_test M i).pow 2).sub (Test.const _)

lemma well_valid (hκ : ∀ i, 0 < κ i) (M : Modes' k) : Well (well G κ β M) := by
  refine ⟨well_test G κ β M,
    ∑ i, G.w i * floorCost (G.C i i) (κ i) (β i + 48 * κ i * G.cube κ i),fun y => ?_⟩
  unfold well Collars.Grid.action Scale.single
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (wick_floor (hκ i) _ _ _) (G.weight i)

lemma synth_line (M : Modes' k) (y : Fin k → ℝ) (l : Fin k) (t : ℝ) (i : Fin k) :
    M.synth (y + t • e l) i = M.synth y i + t * M.b l i := by
  have h : M.synth (e l) i = M.b l i := by
    rw [synth_apply]
    simp [e,Pi.single_apply]
  rw [map_add,map_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h]

/-- The gradient of the interaction in the modes. -/
theorem well_deriv (M : Modes' k) (l : Fin k) (y : Fin k → ℝ) :
    D (e l) (well G κ β M) y = ∑ i, G.w i * M.b l i * force G κ β (M.synth y) i := by
  have h₁ := line (well G κ β M) (well_test G κ β M).diff y (e l)
  refine h₁.unique ?_
  unfold well Collars.Grid.action Scale.single
  simp_rw [synth_line]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hx : HasDerivAt (fun t : ℝ => M.synth y i + t * M.b l i) (M.b l i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (M.b l i)).const_add (M.synth y i)
  have h := ((((hx.pow 4).sub ((hx.pow 2).const_mul (6 * G.C i i))).add_const (3 * G.C i i ^ 2)
    ).const_mul (κ i)).add (((hx.pow 2).sub_const (G.C i i)).const_mul
      (β i + 48 * κ i * G.cube κ i)) |>.const_mul (G.w i)
  simp only [Scale.wick,ite_true,Bool.false_eq_true,ite_false]
  convert h using 1
  rw [force_eq]
  simp
  ring

end Ordered.Profile.Built.FlowSite
end
