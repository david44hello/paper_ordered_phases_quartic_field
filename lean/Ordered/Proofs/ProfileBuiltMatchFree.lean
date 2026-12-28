-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFrame

/-! The massive Gaussian of given volumes and conductances is the free law of the scale process, and its covariance is the resolvent. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open ScaleEvolution Charts

variable {I : Type} [Fintype I] {G : Mesh I} {M : Modes (I → ℝ) I}

theorem match_synth (M : Modes (I → ℝ) I) (y : I → ℝ) (i : I) : M.synth y i = ∑ k, y k * M.b k i := by
  change (∑ k, y k • M.b k) i = _
  simp [Finset.sum_apply]

theorem match_op (hG : G.Valid) (ho : M.Orthonormal G.w) (hC : M.kernel 0 = hG.C) (y : I → ℝ) :
    G.op (M.synth y) = M.synth (fun k => M.mass k * y k) := by
  let z := M.synth (fun k => M.mass k * y k)
  have h : hG.iso.symm z = M.synth y := by
    funext i
    rw [hG.represent,← hC,match_synth]
    have he (j : I) : G.w j * M.kernel 0 i j * z j =
        ∑ k, M.r 0 k * M.b k i * (G.w j * M.b k j * z j) := by
      unfold Modes.kernel
      rw [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [he]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum,M.project ho]
    have hm := (M.pos k).ne'
    simp only [Modes.r,add_zero]
    field_simp
  rw [← h]
  exact hG.solve z

theorem match_energy (hG : G.Valid) (ho : M.Orthonormal G.w) (hC : M.kernel 0 = hG.C) (y : I → ℝ) :
    PhysicalSpin.Noise.energy M.mass y = quadratic G.w G.c (M.synth y) := by
  let x := M.synth y
  let z := M.synth (fun k => M.mass k * y k)
  have h₁ : G.pair x (G.op x) = ∑ k, M.mass k * y k ^ 2 := by
    rw [match_op hG ho hC]
    change ∑ i, G.w i * x i * z i = _
    have he (i : I) : G.w i * x i * z i = ∑ k, y k * (G.w i * M.b k i * z i) := by
      change G.w i * M.synth y i * z i = _
      rw [match_synth,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [he]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum,M.project ho]
    ring
  have h₂ := hG.integration_by_parts x x
  rw [h₁] at h₂
  have h₃ : quadratic G.w G.c x = (G.pair x x + G.form x x)/2 := by
    unfold quadratic Mesh.pair Mesh.form
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [h₃,← h₂,PhysicalSpin.Noise.energy,Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem match_quadratic_meas (w : I → ℝ) (J : I → I → ℝ) :
    Measurable (fun x : I → ℝ => Real.exp (-quadratic w J x)) := by
  unfold quadratic; fun_prop

theorem match_normal (hG : G.Valid) (ho : M.Orthonormal G.w) (hC : M.kernel 0 = hG.C) :
    ∃ r : ℝ≥0∞, M.normal (M.r 0) = r • volume.withDensity
      (fun x => ENNReal.ofReal (Real.exp (-quadratic G.w G.c x))) := by
  let c := (PhysicalSpin.Noise.norm M.mass)⁻¹
  let g := fun x : I → ℝ => Real.exp (-quadratic G.w G.c x)
  let L := M.synth.toLinearMap
  have hc : 0 ≤ c := (inv_pos.mpr (PhysicalSpin.Noise.norm_pos M.pos)).le
  have hl : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hg : Measurable g := match_quadratic_meas _ _
  have hh : independentNormal (M.r 0) = PhysicalSpin.Noise.law M.mass := by
    rw [PhysicalSpin.Noise.gaussian M.pos]
    simp only [independentNormal,PhysicalSpin.Noise.var,Modes.r,add_zero]
  have hd : PhysicalSpin.Noise.law M.mass = tilt volume ((fun x => c * g x) ∘ L) := by
    unfold PhysicalSpin.Noise.law tilt
    congr 1
    funext y
    change ENNReal.ofReal (c * Real.exp (-PhysicalSpin.Noise.energy M.mass y)) = _
    rw [match_energy hG ho hC]
    rfl
  refine ⟨ENNReal.ofReal |(LinearMap.det L)⁻¹| * ENNReal.ofReal c,?_⟩
  change (independentNormal (M.r 0)).map L = _
  rw [hh,hd,map_tilt hl (hg.const_mul c),
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (Modes.synth_det ho),mul_smul]
  have he : tilt volume (fun x => c * g x) = ENNReal.ofReal c • tilt volume g := by
    unfold tilt
    rw [← withDensity_smul _ hg.ennreal_ofReal]
    congr 1
    funext x
    exact ENNReal.ofReal_mul hc
  change tilt (ENNReal.ofReal _ • volume) (fun x => c * g x) = _ • (_ • tilt volume g)
  rw [← he]
  exact withDensity_smul_measure _ _

theorem match_covariance (M : Modes (I → ℝ) I) (i j : I) :
    (∫ x, x i * x j ∂M.normal (M.r 0)) = M.kernel 0 i j := by
  have hs := white_standard I
  have hl (l : I) : Test (fun y : I → ℝ => y l) :=
    Test.linear (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) l)
  have h₂ (k l : I) : (∫ y, y k * y l ∂white I) = if k = l then 1 else 0 := by
    rw [hs.parts k _ (hl l)]
    have hd (y : I → ℝ) : D (e k) (fun y : I → ℝ => y l) y = if k = l then 1 else 0 := by
      change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) l) y (e k) = _
      rw [ContinuousLinearMap.fderiv]
      change (Pi.single k (1:ℝ) : I → ℝ) l = _
      rw [Pi.single_apply]
      simp only [eq_comm]
    simp_rw [hd]
    rw [integral_const,probReal_univ,one_smul]
  have hi (k l : I) : Integrable (fun y : I → ℝ => y k * y l) (white I) :=
    hs.moment _ ((hl k).mul (hl l))
  have hr (k : I) : 0 ≤ M.r 0 k := (M.r_pos le_rfl k).le
  have hm : Measurable (fun y : I → ℝ => fun k => Real.sqrt (M.r 0 k) * y k) := by fun_prop
  rw [Modes.normal,← white_scale (M.r 0) hr,Measure.map_map M.synth.continuous.measurable hm,
    integral_map (M.synth.continuous.measurable.comp hm).aemeasurable
      (by fun_prop : Measurable fun x : I → ℝ => x i * x j).aestronglyMeasurable]
  have he (y : I → ℝ) : (M.synth ∘ fun y k => Real.sqrt (M.r 0 k) * y k) y i *
      (M.synth ∘ fun y k => Real.sqrt (M.r 0 k) * y k) y j =
      ∑ k, ∑ l, (Real.sqrt (M.r 0 k) * M.b k i * (Real.sqrt (M.r 0 l) * M.b l j)) * (y k * y l) := by
    simp only [Function.comp_apply,match_synth]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => (hi k l).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (fun l _ => (hi k l).const_mul _)]
  simp_rw [integral_const_mul,h₂]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (hr k)]
  ring

theorem match_quadratic_off {w : I → ℝ} {J J' : I → I → ℝ} (h : ∀ i j, i ≠ j → J i j = J' i j) :
    quadratic w J = quadratic w J' := by
  funext x
  unfold quadratic
  congr 3
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · simp [he]
  · rw [h i j he]

/-- The free law on a graph of the scale process, and its covariance. -/
theorem match_free {k : ℕ} {G : Collars.Grid (Fin k)} {J : Fin k → Fin k → ℝ} (hF : Free G J)
    {d a b : ℝ} (D : Physical.Data (Fin k) d a b) (hw : D.G.w = G.w)
    (hc : ∀ i j, i ≠ j → D.G.c i j = J i j) :
    G.μ = (D.concrete (le_refl (1:ℝ))).M.normal ((D.concrete (le_refl (1:ℝ))).M.r 0) ∧
      G.C = D.valid.C := by
  let M := (D.concrete (le_refl (1:ℝ))).M
  have ho : M.Orthonormal D.G.w := (D.concrete (le_refl (1:ℝ))).ortho
  have hC : M.kernel 0 = D.valid.C := (D.concrete (le_refl (1:ℝ))).massOne
  obtain ⟨r,hr⟩ := match_normal D.valid ho hC
  obtain ⟨z,hz⟩ := hF.density
  rw [hw,match_quadratic_off hc] at hr
  let T : Measure (Fin k → ℝ) := volume.withDensity
    (fun x => ENNReal.ofReal (Real.exp (-quadratic G.w J x)))
  have hp := hF.prob
  have hq : IsProbabilityMeasure (M.normal (M.r 0)) := by
    unfold Modes.normal independentNormal
    exact (Measure.isProbabilityMeasure_map_iff M.synth.continuous.measurable.aemeasurable).mpr
      inferInstance
  have h₁ : z * T univ = 1 := by
    have h := measure_univ (μ := G.μ)
    rwa [hz] at h
  have h₂ : r * T univ = 1 := by
    have h := measure_univ (μ := M.normal (M.r 0))
    rwa [hr] at h
  have he : z = r := by
    rw [ENNReal.eq_inv_of_mul_eq_one_left h₁,ENNReal.eq_inv_of_mul_eq_one_left h₂]
  have hμ : G.μ = M.normal (M.r 0) := by rw [hz,hr,he]
  refine ⟨hμ,funext fun i => funext fun j => ?_⟩
  rw [hF.cov,hμ,match_covariance,hC]

end Ordered.Profile.Built
end
