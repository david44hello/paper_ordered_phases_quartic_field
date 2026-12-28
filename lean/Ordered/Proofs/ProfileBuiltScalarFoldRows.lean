-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarFoldLaw
public import Ordered.Proofs.ProfileBuiltScalarFoldCut
public import Ordered.Proofs.ProfileBuiltScalarFoldFourLimit
public import Ordered.Proofs.ProfileBuiltFoldTri

/-! The pointwise statements about the three corrected rows in the form used by the assembly. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts Curvature Collars Pressure QuarticField

variable (P : Charts.Physical) {v : E} (a : Motion.Axes v) (S : P.HeatFamily (factor P)) (s : Bool)

/-- The uniform bound of the corrected fourth row and of the diagonal difference. -/
theorem scalarFold_four_bound (c A₀ : ℝ) : ∃ B : ℝ, ∀ᶠ n in atTop, ∀ Y : P.Folded a (factor P) n c,
    Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀ → ∀ s x, Y.InnerOf (1/4) s (Y.vertex x) →
      |Y.valid.C (Y.vertex x) (Y.vertex x) - QuarticField.green n 0| ≤ B ∧ |Y.sf_row4 (Y.vertex x)| ≤ B := by
  obtain ⟨r,hre,hr⟩ : ∃ r : ℝ, r = 1/40 ∧ 0 < r := ⟨1/40,rfl,by norm_num⟩
  have hw : 20*width ≤ (1/5:ℝ) := by norm_num [width]
  have hroom : (1/5:ℝ) + 2*r ≤ 1/4 := by rw [hre]; norm_num
  let F := factor P
  let ν := P.coordMeasure F
  let M := CubicWindow.Flat.compareConst A₀ r
  let K := Charts.Physical.sf_fourConst A₀ r
  obtain ⟨B₀,hB₀,h₀⟩ := P.sf_inv_uniform a false F
  obtain ⟨B₁,hB₁,h₁⟩ := P.sf_inv_uniform a true F
  obtain ⟨T,hT⟩ := CubicWindow.tail_bounded hr
  obtain ⟨T₄,hT₄⟩ : ∃ T : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ r/2 → |CubicWindow.sf_tail4 h r| ≤ T := by
    obtain ⟨K,-,hK⟩ := CubicWindow.sf_major4 hr
    refine ⟨∫ x : CubicWindow.Pt, K*(1+‖x‖)^(-(6:ℝ)),fun h hh h1 h2 => ?_⟩
    exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => norm_nonneg _) (CubicWindow.major_int K) (ae_of_all _ (hK h hh h1 h2)))
  let I := ν.real univ + (ν.real univ + B₀.toReal + B₁.toReal)
  refine ⟨|M| + |K| * I + |T₄| + 4*|M| * |T|,?_⟩
  have hs : Tendsto QuarticField.mesh atTop (𝓝 0) := Charts.Physical.cubic_mesh_limit
  filter_upwards [hs.eventually (gt_mem_nhds (by positivity : (0:ℝ) < min (1/20) (r/4)))] with n hn Y hY s x hx
  have hm := QuarticField.mesh_pos n
  rw [lt_min_iff] at hn
  have hn1 : 4*QuarticField.mesh n ≤ 1/5 := by linarith [hn.1]
  have hn2 : 4*QuarticField.mesh n ≤ r := by linarith [hn.2]
  have hd := P.sf_delta width_pos (width_small P) s Y hY hw hr hroom hn1 hn2 hx
  have hI0 : 0 ≤ I := by positivity
  have hdM : |Y.delta x| ≤ |M| := hd.trans (le_abs_self _)
  refine ⟨?_,?_⟩
  · have : 0 ≤ |K| * I + |T₄| + 4*|M| * |T| := by positivity
    change |Y.delta x| ≤ _
    linarith
  have hsplit := P.sf_four_mesh width_pos (width_small P) s Y hw hr hroom hn1 hn2
    (by linarith [hn.1]) hx
  have hint : |∫ y, P.sf_four width_pos (width_small P) s r Y x y ∂ν| ≤ |K| * I := by
    have hi := P.sf_major_integrable s a F x
    have hinv : (∫ y, P.sf_inv s a x y^2*Real.sqrt (P.sf_inv s a x y) ∂ν) ≤ B₀.toReal + B₁.toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => by
        have := P.sf_inv_nn (a := a) s x y; positivity) hi.1.aestronglyMeasurable]
      cases s
      · exact (ENNReal.toReal_mono hB₀ (h₀ x)).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
      · exact (ENNReal.toReal_mono hB₁ (h₁ x)).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
    calc _ ≤ ∫ y, |K| * (1 + (1 + P.sf_inv s a x y^2*Real.sqrt (P.sf_inv s a x y))) ∂ν := by
          refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
            (ae_of_all _ fun y => norm_nonneg (P.sf_four width_pos (width_small P) s r Y x y))
            (((integrable_const 1).add ((integrable_const 1).add hi.1)).const_mul _) ?_)
          filter_upwards [P.sf_distinct s a F x] with y hy
          refine (P.sf_four_bound width_pos (width_small P) s Y hw hr hroom hn1 hn2 hY hx hy).trans ?_
          have h3 := Charts.Physical.sf_square_le (P.sf_inv_nn (a := a) s x y)
          refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
          change 1 + P.sf_inv s a x y^2 ≤ 1 + (1 + P.sf_inv s a x y^2*Real.sqrt (P.sf_inv s a x y))
          linarith
      _ = |K| * (ν.real univ + (ν.real univ + ∫ y, P.sf_inv s a x y^2*Real.sqrt (P.sf_inv s a x y) ∂ν)) := by
          rw [integral_const_mul]
          have e1 := integral_add (μ := ν) (integrable_const (1:ℝ)) ((integrable_const (1:ℝ)).add hi.1)
          have e2 := integral_add (μ := ν) (integrable_const (1:ℝ)) hi.1
          simp only [Pi.add_apply,integral_const,smul_eq_mul,mul_one] at e1 e2
          rw [e1,e2]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by change _ ≤ I; linarith) (abs_nonneg _)
  have h4 := hT₄ _ hm (by linarith [hn.1]) (by linarith [hn.2])
  have h3 := hT _ hm (by linarith [hn.1]) (by linarith [hn.2])
  have h5 : |4*Y.delta x*CubicWindow.cubeTail (QuarticField.mesh n) r| ≤ 4*|M| * |T| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdM (by norm_num)) (h3.trans (le_abs_self _))
      (abs_nonneg _) (by positivity)
  refine (le_of_eq (congrArg abs hsplit)).trans ?_
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hint
    (h4.trans (le_abs_self _)))) h5).trans ?_)
  linarith [abs_nonneg M]

end Ordered.Profile.Built
end
