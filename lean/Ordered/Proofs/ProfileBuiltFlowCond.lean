-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowEvolve

/-! Conditional expectations of polynomials of the terminal field given the
path. They are explicit quotients of Gaussian integrals, jointly continuous in
time and position. Integration by parts gives the second form of the gradient. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.Profile.Built.FlowPath
open ScaleEvolution

variable {I : Type} [Fintype I]

abbrev Pt (I : Type) := (I → ℝ) × (I → ℝ)

lemma shift_apply (p : Pt I) (y : I → ℝ) (k : I) :
    ScaleEvolution.shift (e (I := I)) p y k = p.1 k + p.2 k * y k := by
  simp [ScaleEvolution.shift,e,Finset.sum_apply,Pi.single_apply]

/-- Gaussian average of u·exp(-V) with mean p.1 and standard deviations p.2. -/
def avgV (V u : (I → ℝ) → ℝ) (p : Pt I) : ℝ :=
  ∫ y, u (ScaleEvolution.shift e p y) * Real.exp (-V (ScaleEvolution.shift e p y)) ∂white I

def meanV (V u : (I → ℝ) → ℝ) (p : Pt I) : ℝ := avgV V u p / avgV V (fun _ => 1) p

section Averages
variable {V : (I → ℝ) → ℝ} (hV : Well V) {u v : (I → ℝ) → ℝ}

lemma shift_test (hu : Test u) (p : Pt I) : Test (fun y => u (ScaleEvolution.shift e p y)) :=
  (hu.translate e).right p

lemma split_continuous {F : Pt I → (I → ℝ) → ℝ} (hF : Split F) {w : Pt I → (I → ℝ) → ℝ}
    {c : ℝ} (hw : ∀ y, Continuous (fun p => w p y)) (hm : ∀ p, Continuous (w p))
    (hb : ∀ p y, |w p y| ≤ c) :
    (∀ p, Integrable (fun y => F p y * w p y) (white I)) ∧
      Continuous (fun p => ∫ y, F p y * w p y ∂white I) := by
  induction hF with
  | @pure f g hf hg =>
    have hi := ((white_standard I).moment g hg).norm.mul_const c
    have hb' (p y) : ‖g y * w p y‖ ≤ ‖g y‖ * c := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb p y) (norm_nonneg _)
    have hj (p) : Integrable (fun y => g y * w p y) (white I) :=
      hi.mono' (hg.smooth.continuous.mul (hm p)).aestronglyMeasurable (ae_of_all _ (hb' p))
    refine ⟨fun p => ?_,?_⟩
    · simpa only [mul_assoc] using (hj p).const_mul (f p)
    · simp_rw [mul_assoc,integral_const_mul]
      refine hf.smooth.continuous.mul (continuous_of_dominated
        (fun p => (hj p).aestronglyMeasurable) (fun p => ae_of_all _ (hb' p)) hi
        (ae_of_all _ fun y => continuous_const.mul (hw y)))
  | add _ _ ih ik =>
    simp_rw [add_mul]
    refine ⟨fun p => (ih.1 p).add (ik.1 p),?_⟩
    simp_rw [fun p => integral_add (ih.1 p) (ik.1 p)]
    exact ih.2.add ik.2

/-- Gaussian integration by parts. -/
lemma white_parts {F : (I → ℝ) → ℝ} (hF : Differentiable ℝ F) (hi : Integrable F (white I))
    (k : I) (hj : Integrable (fun y => y k * F y) (white I))
    (hd : Integrable (fun y => D (e k) F y) (white I)) :
    (∫ y, y k * F y ∂white I) = ∫ y, D (e k) F y ∂white I := by
  let w : I → ℝ := fun _ => 1
  have hw (i) : 0 < w i := one_pos
  let g := PhysicalSpin.Noise.pdf w
  have hl : white I = volume.withDensity (fun y => ENNReal.ofReal (g y)) := by
    have h := PhysicalSpin.Noise.gaussian hw
    have hv : PhysicalSpin.Noise.var w = fun _ => 1 := by
      funext i; simp [PhysicalSpin.Noise.var,w]
    rw [hv] at h
    exact h.symm
  have hgm : Measurable fun y => ENNReal.ofReal (g y) :=
    (PhysicalSpin.Noise.pdf_cont w).measurable.ennreal_ofReal
  have hlt : ∀ᵐ y : I → ℝ, ENNReal.ofReal (g y) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hg0 (y) : (ENNReal.ofReal (g y)).toReal = g y :=
    ENNReal.toReal_ofReal (PhysicalSpin.Noise.pdf_pos hw y).le
  rw [hl] at hi hj hd ⊢
  rw [integrable_withDensity_iff_integrable_smul' hgm hlt] at hi hj hd
  rw [integral_withDensity_eq_integral_toReal_smul hgm hlt,
    integral_withDensity_eq_integral_toReal_smul hgm hlt]
  simp only [hg0,smul_eq_mul] at hi hj hd ⊢
  have hgd (y : I → ℝ) : HasFDerivAt g (g y • -(∑ i, y i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i)) y := by
    have h₁ : HasFDerivAt (fun y : I → ℝ => PhysicalSpin.Noise.energy w y)
        (∑ i, y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i) y := by
      unfold PhysicalSpin.Noise.energy
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).hasFDerivAt
        (x := y)).pow 2 |>.const_mul (w i/2)
      refine h.congr_fderiv ?_
      ext z
      simp [w]
      ring
    have h₂ := h₁.fun_neg.exp.const_mul (PhysicalSpin.Noise.norm w)⁻¹
    refine h₂.congr_fderiv ?_
    rw [smul_smul]
    rfl
  have hge (y) : fderiv ℝ g y (e k) = -(y k * g y) := by
    rw [(hgd y).fderiv]
    simp [e,Pi.single_apply]
    ring
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (I → ℝ)))
    (f := F) (g := g) (v := e k) (hd.congr (ae_of_all _ fun y => mul_comm _ _))
    (hj.neg.congr (ae_of_all _ fun y => by
      simp only [Pi.neg_apply]; rw [hge]; ring)) (hi.congr (ae_of_all _ fun y => mul_comm _ _))
    (fun y _ => hF y) (fun y _ => (hgd y).differentiableAt)
  simp_rw [hge] at h
  have e₁ : (∫ y, F y * -(y k * g y)) = -∫ y, g y * (y k * F y) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [e₁,neg_inj] at h
  rw [h]
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

include hV

lemma avg_basic (hu : Test u) :
    (∀ p, Integrable (fun y => u (ScaleEvolution.shift e p y) * Real.exp (-V (ScaleEvolution.shift e p y))) (white I)) ∧
      Continuous (avgV V u) := by
  obtain ⟨c,hc⟩ := hV.low
  have hs (y : I → ℝ) : Continuous (fun p : Pt I => ScaleEvolution.shift e p y) :=
    continuous_pi fun k => by simp_rw [shift_apply]; fun_prop
  have hs' (p : Pt I) : Continuous (fun y : I → ℝ => ScaleEvolution.shift e p y) :=
    continuous_pi fun k => by simp_rw [shift_apply]; fun_prop
  have hv := hV.test.smooth.continuous
  exact split_continuous (hu.translate e) (c := Real.exp c)
    (fun y => (hv.comp (hs y)).neg.rexp) (fun p => (hv.comp (hs' p)).neg.rexp)
    (fun p y => by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (hc _))

lemma avg_pos (p : Pt I) : 0 < avgV V (fun _ => 1) p := by
  have h := (avg_basic hV (Test.const 1)).1 p
  unfold avgV
  simp only [one_mul] at h ⊢
  exact integral_exp_pos h

lemma mean_continuous (hu : Test u) : Continuous (meanV V u) :=
  (avg_basic hV hu).2.div (avg_basic hV (Test.const 1)).2 fun p => (avg_pos hV p).ne'

lemma avg_add (hu : Test u) (hv : Test v) (p : Pt I) :
    avgV V (fun x => u x + v x) p = avgV V u p + avgV V v p := by
  unfold avgV
  simp_rw [add_mul]
  exact integral_add ((avg_basic hV hu).1 p) ((avg_basic hV hv).1 p)

omit hV in
lemma avg_scale (c : ℝ) (p : Pt I) : avgV V (fun x => c * u x) p = c * avgV V u p := by
  unfold avgV
  simp_rw [mul_assoc]
  exact integral_const_mul _ _

lemma mean_add (hu : Test u) (hv : Test v) (p : Pt I) :
    meanV V (fun x => u x + v x) p = meanV V u p + meanV V v p := by
  unfold meanV; rw [avg_add hV hu hv,add_div]

omit hV in
lemma mean_scale (c : ℝ) (p : Pt I) : meanV V (fun x => c * u x) p = c * meanV V u p := by
  unfold meanV; rw [avg_scale,mul_div_assoc]

lemma mean_const (c : ℝ) (p : Pt I) : meanV V (fun _ => c) p = c := by
  have h := mean_scale (V := V) (u := fun _ => 1) c p
  simp only [mul_one] at h
  rw [h]
  unfold meanV
  rw [div_self (avg_pos hV p).ne',mul_one]

omit hV in
lemma avg_nonneg (hu : ∀ x, 0 ≤ u x) (p : Pt I) : 0 ≤ avgV V u p :=
  integral_nonneg fun _ => mul_nonneg (hu _) (Real.exp_pos _).le

lemma mean_nonneg (hu : ∀ x, 0 ≤ u x) (p : Pt I) : 0 ≤ meanV V u p :=
  div_nonneg (avg_nonneg hu p) (avg_pos hV p).le

lemma mean_square (hu : Test u) (p : Pt I) : meanV V u p ^ 2 ≤ meanV V (fun x => u x ^ 2) p := by
  let c := meanV V u p
  have h := mean_nonneg hV (u := fun x => u x ^ 2 + ((-2*c) * u x + c^2))
    (fun x => by nlinarith [sq_nonneg (u x - c)]) p
  rw [mean_add hV (hu.pow 2) (((Test.const _).mul hu).add (Test.const _)),
    mean_add hV ((Test.const _).mul hu) (Test.const _),mean_scale,mean_const hV] at h
  change c^2 ≤ _
  have : meanV V u p = c := rfl
  rw [this] at h
  linarith

lemma mean_pow (hu : Test u) (p : Pt I) (n : ℕ) :
    meanV V u p ^ (2^(n+1)) ≤ meanV V (fun x => u x ^ (2^(n+1))) p := by
  induction n with
  | zero => simpa using mean_square hV hu p
  | succ n ih =>
    have h := mean_square hV (hu.pow (2^(n+1))) p
    have hz : 0 ≤ meanV V u p ^ (2^(n+1)) := by
      rw [pow_succ,pow_mul]; positivity
    have h' := pow_le_pow_left₀ hz ih 2
    simp only [← pow_mul,← pow_succ] at h h'
    exact h'.trans h


/-- The mean of the terminal field is the present position minus the
variance times the mean of the gradient. -/
lemma mean_gradient (p : Pt I) (k : I) :
    p.1 k - meanV V (fun x => x k) p = p.2 k ^ 2 * meanV V (D (e k) V) p := by
  have hx : Test (fun x : I → ℝ => x k) :=
    test_of (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k) fun _ => rfl
  let F := fun y => Real.exp (-V (ScaleEvolution.shift e p y))
  have hW := shift_test hV.test p
  have hF : Differentiable ℝ F := hW.diff.neg.exp
  have hD (y) : D (e k) F y = -(p.2 k * (D (e k) V (ScaleEvolution.shift e p y) * F y)) := by
    have hn := noiseD e hV.test p y k
    unfold D at hn ⊢
    have h := (hW.diff y).hasFDerivAt.fun_neg.exp.fderiv
    change fderiv ℝ F y (e k) = _
    rw [h]
    change Real.exp _ * -(fderiv ℝ (fun z => V (ScaleEvolution.shift e p z)) y (e k)) = _
    rw [hn]
    change Real.exp _ * _ = -(_ * (_ * Real.exp _))
    ring
  have i₀ := (avg_basic hV (Test.const 1)).1 p
  simp only [one_mul] at i₀
  have i₁ := (avg_basic hV hx).1 p
  have i₂ := (avg_basic hV (hV.test.dir (e k))).1 p
  have hdi : Integrable (fun y => D (e k) F y) (white I) := by
    simp_rw [hD]
    exact (i₂.const_mul _).neg
  obtain ⟨c,hc⟩ := hV.low
  have hy : Test (fun y : I → ℝ => y k) := hx
  have i₃ : Integrable (fun y => y k * F y) (white I) := by
    refine ((white_standard I).moment _ hy).mul_bdd (c := Real.exp c)
      hF.continuous.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (hc _)
  have hp := white_parts hF i₀ k i₃ hdi
  simp_rw [hD] at hp
  rw [integral_neg,integral_const_mul] at hp
  have ha : avgV V (fun x => x k) p = p.1 k * avgV V (fun _ => 1) p +
      p.2 k * ∫ y, y k * F y ∂white I := by
    unfold avgV
    simp_rw [shift_apply,one_mul]
    rw [← integral_const_mul,← integral_const_mul,← integral_add (i₀.const_mul _) (i₃.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [F]
    ring
  have hg : avgV V (D (e k) V) p = ∫ y, D (e k) V (ScaleEvolution.shift e p y) * F y ∂white I := rfl
  have hz := (avg_pos hV p).ne'
  unfold meanV
  rw [← mul_div_assoc,eq_div_iff hz,sub_mul,div_mul_cancel₀ _ hz,ha,hp,hg]
  ring

end Averages

section Conditional
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {M : Modes (I → ℝ) I} (B : Input M μ) {V : (I → ℝ) → ℝ}

/-- The normalized remainder of the terminal field. -/
def rest (s : ℝ) (x : Ω) (k : I) := (M.amp s k)⁻¹ * (B.Y x k - B.coord s x k)

omit [IsProbabilityMeasure μ] in
lemma rest_meas (s : ℝ) : Measurable (rest B s) := Measurable.of_eval fun k =>
  measurable_const.mul (((measurable_pi_apply k).comp B.my).sub
    ((measurable_pi_apply k).comp (B.coord_meas s)))

omit [Fintype I] in
lemma amp_pos (M : Modes (I → ℝ) I) {s : ℝ} (hs : 0 ≤ s) (k : I) : 0 < M.amp s k :=
  Real.sqrt_pos.mpr (M.r_pos hs k)

omit [IsProbabilityMeasure μ] in
lemma terminal_eq {s : ℝ} (hs : 0 ≤ s) (x : Ω) :
    B.Y x = ScaleEvolution.shift e (B.coord s x,M.amp s) (rest B s x) := by
  funext k
  rw [shift_apply]
  unfold rest
  rw [mul_inv_cancel_left₀ (amp_pos M hs k).ne']
  ring

lemma rest_free {s : ℝ} (hs : 0 ≤ s) : μ.map (rest B s) = white I ∧
    IndepFun (fun x (u : Icc (0:ℝ) s) => B.coord u x) (rest B s) μ := by
  let L := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
  have hY (i) : MemLp (fun x => B.Y x i) 2 μ := ((B.joint hs).fst.map_fun (L i)).memLp_two
  have hY0 (i) : (∫ x, B.Y x i ∂μ) = 0 := by
    change (∫ x, L i (B.Y x) ∂μ) = 0
    rw [(L i).integral_comp_comm (B.joint hs).fst.integrable,B.meanY,map_zero]
  have hX (u) (hu : 0 ≤ u) (i) := B.coord_L2 hu i
  have hXY (u) (hu : 0 ≤ u) (i j) :
      (∫ x, B.coord u x i * B.Y x j ∂μ) = (M.r 0 i - M.r u i) * e i j := by
    have hW : MemLp (fun x => B.W u x i) 2 μ := ((B.joint hu).snd.map_fun (L i)).memLp_two
    have he (x) : B.coord u x i * B.Y x j =
        (M.r u i * u) * (B.Y x i * B.Y x j) + M.r u i * (B.Y x j * B.W u x i) := by
      unfold Input.coord Modes.observe; ring
    simp_rw [he]
    have i₁ : Integrable (fun x => (M.r u i * u) * (B.Y x i * B.Y x j)) μ :=
      ((hY i).integrable_mul (hY j)).const_mul _
    have i₂ : Integrable (fun x => M.r u i * (B.Y x j * B.W u x i)) μ :=
      ((hY j).integrable_mul hW).const_mul _
    rw [integral_add i₁ i₂,integral_const_mul,integral_const_mul,B.yy,B.yw u hu]
    have h1 := M.pos i
    have h2 : M.mass i + u ≠ 0 := by positivity
    simp only [Modes.r,add_zero,mul_zero]
    field_simp
    ring
  have hjoint : HasGaussianLaw (rest B s) μ := by
    let R : ((I → ℝ) × (I → ℝ)) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun k =>
      (M.amp s k)⁻¹ • ((L k).comp (ContinuousLinearMap.fst ℝ _ _) -
        (L k).comp (M.obsMap s))
    exact (B.joint hs).map_fun R
  constructor
  · have h := diagonal_law (d := fun _ => 1) hjoint ?_ ?_
    · rw [h]; simp [independentNormal,white]
    · funext k
      have := (L k).integral_comp_comm hjoint.integrable
      change (∫ x, rest B s x k ∂μ) = L k (∫ x, rest B s x ∂μ) at this
      change L k (∫ x, rest B s x ∂μ) = 0
      rw [← this]
      unfold rest
      rw [integral_const_mul,integral_sub ((hY k).integrable one_le_two)
        ((hX s hs k).integrable one_le_two),hY0,B.coord_mean hs,sub_zero,mul_zero]
    · intro i j
      have he (x) : rest B s x i * rest B s x j = ((M.amp s i)⁻¹ * (M.amp s j)⁻¹) *
          ((B.Y x i * B.Y x j - B.coord s x j * B.Y x i) -
            (B.coord s x i * B.Y x j - B.coord s x i * B.coord s x j)) := by unfold rest; ring
      have i₁ : Integrable (fun x => B.Y x i * B.Y x j) μ := (hY i).integrable_mul (hY j)
      have i₂ : Integrable (fun x => B.coord s x j * B.Y x i) μ := (hX s hs j).integrable_mul (hY i)
      have i₃ : Integrable (fun x => B.coord s x i * B.Y x j) μ := (hX s hs i).integrable_mul (hY j)
      have i₄ : Integrable (fun x => B.coord s x i * B.coord s x j) μ :=
        (hX s hs i).integrable_mul (hX s hs j)
      have h₃ := integral_sub (i₁.sub i₂) (i₃.sub i₄)
      simp only [Pi.sub_apply] at h₃
      simp_rw [he]
      rw [integral_const_mul,h₃,integral_sub i₁ i₂,integral_sub i₃ i₄,B.yy,hXY s hs,hXY s hs,
        B.second hs le_rfl]
      by_cases hij : j = i
      · subst j
        have hq := Real.mul_self_sqrt (M.r_pos hs i).le
        have hp := (amp_pos M hs i).ne'
        simp only [e,Pi.single_eq_same,mul_one]
        rw [← mul_inv,show M.amp s i * M.amp s i = M.r s i from hq]
        have := (M.r_pos hs i).ne'
        field_simp
        ring
      · simp [e,hij,Ne.symm hij]
  · apply IndepFun.symm
    refine IndepFun.indepFun_process (Y := fun (u : Icc (0:ℝ) s) x => B.coord u x) (rest_meas B s)
      (fun _ => B.coord_meas _) (fun S => ?_)
    let time : Option ↥S → ℝ := fun a => a.elim s (fun j => j.val)
    have hp (j) : 0 ≤ time j := by
      rcases j with _|i
      · exact hs
      · exact i.val.2.1
    let Q : ((I → ℝ) × (Option ↥S → I → ℝ)) →L[ℝ] ((↥S × I → ℝ) × (I → ℝ)) :=
      (ContinuousLinearMap.pi fun q : ↥S × I => (L q.2).comp ((M.obsMap q.1.val).comp
        ((ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Option ↥S => I → ℝ) (some q.1)).comp (ContinuousLinearMap.snd ℝ _ _))))).prod
      (ContinuousLinearMap.pi fun k => (M.amp s k)⁻¹ • ((L k).comp (ContinuousLinearMap.fst ℝ _ _) -
        (L k).comp ((M.obsMap s).comp ((ContinuousLinearMap.fst ℝ _ _).prod
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ↥S => I → ℝ) none).comp
            (ContinuousLinearMap.snd ℝ _ _))))))
    have hi : IndepFun (fun x (q : ↥S × I) => B.coord q.1.val x q.2)
        (fun x k => rest B s x k) μ := by
      refine HasGaussianLaw.indepFun_of_covariance_eval
        (X := fun (q : ↥S × I) x => B.coord q.1.val x q.2) (Y := fun k x => rest B s x k)
        ((B.normal (Option ↥S) time hp).map_fun Q) (fun q k => ?_)
      have hu := q.1.val.2
      have hr : MemLp (fun x => rest B s x k) 2 μ := (hjoint.map_fun (L k)).memLp_two
      rw [covariance_eq_sub (hX _ hu.1 _) hr,B.coord_mean hu.1,zero_mul,sub_zero]
      have he (x) : ((fun x => B.coord q.1.val x q.2) * fun x => rest B s x k) x =
          (M.amp s k)⁻¹ * (B.coord q.1.val x q.2 * B.Y x k -
            B.coord q.1.val x q.2 * B.coord s x k) := by
        simp only [Pi.mul_apply,rest]; ring
      have i₁ : Integrable (fun x => B.coord q.1.val x q.2 * B.Y x k) μ :=
        (hX _ hu.1 _).integrable_mul (hY k)
      have i₂ : Integrable (fun x => B.coord q.1.val x q.2 * B.coord s x k) μ :=
        (hX _ hu.1 _).integrable_mul (hX s hs k)
      simp_rw [he]
      rw [integral_const_mul,integral_sub i₁ i₂,hXY _ hu.1,B.second hu.1 hu.2,sub_self,mul_zero]
    let f := fun (z : ↥S × I → ℝ) j i => z (j,i)
    have hf : Measurable f := Measurable.of_eval fun j =>
      Measurable.of_eval fun i => measurable_pi_apply (j,i)
    exact (hi.comp hf measurable_id).symm

/-- The present position and the remainder on a past event, for the free law. -/
lemma pair_free {s : ℝ} (hs : 0 ≤ s) {A : Set Ω} (hA : MeasurableSet[past B s] A) :
    (μ.restrict A).map (fun x => (B.coord s x,rest B s x)) =
      ((μ.restrict A).map (B.coord s)).prod (white I) := by
  obtain ⟨S,hS,rfl⟩ := hA
  obtain ⟨hl,hi⟩ := rest_free B hs
  have hj := rest_meas B s
  have hy := B.coord_meas s
  let R := fun z : Icc (0:ℝ) s → I → ℝ => z ⟨s,hs,le_rfl⟩
  have hR : Measurable R := measurable_pi_apply _
  symm
  refine Measure.prod_eq fun U W hU hW => ?_
  rw [Measure.map_apply (hy.prodMk hj) (hU.prod hW),Measure.map_apply hy hU,
    Measure.restrict_apply ((hy.prodMk hj) (hU.prod hW)),Measure.restrict_apply (hy hU),
    ← hl,Measure.map_apply hj hW]
  have h := hi.measure_inter_preimage_eq_mul (S ∩ R ⁻¹' U) W (hS.inter (hR hU)) hW
  have e₁ : (fun x => (B.coord s x,rest B s x)) ⁻¹' (U ×ˢ W) ∩
      (fun x (u : Icc (0:ℝ) s) => B.coord u x) ⁻¹' S =
      (fun x (u : Icc (0:ℝ) s) => B.coord u x) ⁻¹' (S ∩ R ⁻¹' U) ∩ rest B s ⁻¹' W := by
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_prod]
    change ((B.coord s x ∈ U ∧ _) ∧ _) ↔ (_ ∧ B.coord s x ∈ U) ∧ _
    tauto
  have e₂ : B.coord s ⁻¹' U ∩ (fun x (u : Icc (0:ℝ) s) => B.coord u x) ⁻¹' S =
      (fun x (u : Icc (0:ℝ) s) => B.coord u x) ⁻¹' (S ∩ R ⁻¹' U) := by
    ext x
    simp only [mem_inter_iff,mem_preimage]
    change (B.coord s x ∈ U ∧ _) ↔ (_ ∧ B.coord s x ∈ U)
    tauto
  rw [e₁,e₂]
  exact h

variable {B} (hV : Well V) {u : (I → ℝ) → ℝ}
include hV

lemma terminal_int (hu : Test u) : Integrable (fun x => u (B.Y x)) (law B V) := by
  have h := (B.joint (le_refl (0:ℝ))).fst
  have := h.isGaussian_map
  exact int_of_free hV ((integrable_map_measure (hu.integrable (μ.map B.Y)).aestronglyMeasurable
    h.aemeasurable).mp (hu.integrable _))

/-- The explicit quotient is the conditional expectation, on every past event. -/
theorem mean_event (hu : Test u) {s : ℝ} (hs : 0 ≤ s) {A : Set Ω}
    (hA : MeasurableSet[past B s] A) :
    IntegrableOn (fun x => meanV V u (B.coord s x,M.amp s)) A (law B V) ∧
    (∫ x in A, meanV V u (B.coord s x,M.amp s) ∂law B V) = ∫ x in A, u (B.Y x) ∂law B V := by
  have hA' := past_le B s A hA
  let ν := (μ.restrict A).map (B.coord s)
  have hm : Measurable (fun x => (B.coord s x,rest B s x)) := (B.coord_meas s).prodMk (rest_meas B s)
  let N := norm B V
  have hN : 0 < N := norm_pos hV
  let F := fun z : Pt I => u (ScaleEvolution.shift e (z.1,M.amp s) z.2) * Real.exp (-V (ScaleEvolution.shift e (z.1,M.amp s) z.2))
  let G := fun z : Pt I => meanV V u (z.1,M.amp s) * Real.exp (-V (ScaleEvolution.shift e (z.1,M.amp s) z.2))
  have hsh : Continuous (fun z : Pt I => ScaleEvolution.shift e (z.1,M.amp s) z.2) :=
    continuous_pi fun k => by simp_rw [shift_apply]; fun_prop
  have hexp := (hV.test.smooth.continuous.comp hsh).neg.rexp
  have hFc : Continuous F := (hu.smooth.continuous.comp hsh).mul hexp
  have hpt : Continuous (fun z : Pt I => ((z.1,M.amp s) : Pt I)) := by fun_prop
  have hGc : Continuous G := ((mean_continuous hV hu).comp hpt).mul hexp
  have back {H : Pt I → ℝ} (hH : Continuous H) (h : Integrable H (ν.prod (white I))) :
      IntegrableOn (fun x => H (B.coord s x,rest B s x)) A μ ∧
        (∫ x in A, H (B.coord s x,rest B s x) ∂μ) = ∫ z, H z ∂ν.prod (white I) := by
    unfold ν at *
    rw [← pair_free B hs hA] at h ⊢
    exact ⟨(integrable_map_measure hH.aestronglyMeasurable hm.aemeasurable).mp h,
      (integral_map hm.aemeasurable hH.aestronglyMeasurable).symm⟩
  have h₁ := (law_int hV).mp (terminal_int (B := B) hV hu)
  have hF₀ : IntegrableOn (fun x => F (B.coord s x,rest B s x)) A μ := by
    refine ((h₁.const_mul N).integrableOn).congr (ae_of_all _ fun x => ?_)
    simp only [F,← terminal_eq B hs x,ratio]
    change N * (_ / N * _) = _
    field_simp
  have hF : Integrable F (ν.prod (white I)) := by
    unfold ν
    rw [← pair_free B hs hA]
    exact (integrable_map_measure hFc.aestronglyMeasurable hm.aemeasurable).mpr hF₀
  have hin (x : I → ℝ) : Integrable (fun y => Real.exp (-V (ScaleEvolution.shift e (x,M.amp s) y))) (white I) := by
    simpa only [one_mul] using (avg_basic hV (Test.const 1)).1 (x,M.amp s)
  have hav (x : I → ℝ) : (∫ y, Real.exp (-V (ScaleEvolution.shift e (x,M.amp s) y)) ∂white I) =
      avgV V (fun _ => 1) (x,M.amp s) := by unfold avgV; simp only [one_mul]
  have hG : Integrable G (ν.prod (white I)) := by
    refine (integrable_prod_iff hGc.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (hin x).const_mul (meanV V u (x,M.amp s)),?_⟩
    refine hF.integral_prod_left.norm.congr (ae_of_all _ fun x => ?_)
    simp only [G,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [integral_const_mul,hav,← Real.norm_of_nonneg (avg_pos hV (x,M.amp s)).le,← norm_mul]
    unfold meanV
    rw [div_mul_cancel₀ _ (avg_pos hV (x,M.amp s)).ne']
    rfl
  have heq : (∫ z, G z ∂ν.prod (white I)) = ∫ z, F z ∂ν.prod (white I) := by
    rw [integral_prod _ hG,integral_prod _ hF]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [G]
    rw [integral_const_mul,hav]
    unfold meanV
    rw [div_mul_cancel₀ _ (avg_pos hV (x,M.amp s)).ne']
    rfl
  obtain ⟨g₁,g₂⟩ := back hGc hG
  obtain ⟨_,f₂⟩ := back hFc hF
  have hr := (ratio_meas (B := B) hV).comp B.my
  have tilt (H : Ω → ℝ) : (IntegrableOn H A (law B V) ↔
      IntegrableOn (fun x => ratio B V (B.Y x) * H x) A μ) ∧
      (∫ x in A, H x ∂law B V) = ∫ x in A, ratio B V (B.Y x) * H x ∂μ := by
    constructor
    · rw [← integrable_indicator_iff hA',← integrable_indicator_iff hA',law_int hV]
      refine integrable_congr (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ A <;> simp [hx]
    · rw [← integral_indicator hA',← integral_indicator hA',law_eq hV]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ A <;> simp [hx]
  have hGe (x : Ω) : ratio B V (B.Y x) * meanV V u (B.coord s x,M.amp s) =
      N⁻¹ * G (B.coord s x,rest B s x) := by
    simp only [G,← terminal_eq B hs x,ratio]
    change _ / N * _ = _
    ring
  have hFe (x : Ω) : ratio B V (B.Y x) * u (B.Y x) = N⁻¹ * F (B.coord s x,rest B s x) := by
    simp only [F,← terminal_eq B hs x,ratio]
    change _ / N * _ = _
    ring
  rw [(tilt _).1,(tilt _).2,(tilt (fun x => u (B.Y x))).2]
  simp_rw [hGe,hFe]
  refine ⟨g₁.const_mul _,?_⟩
  rw [integral_const_mul,integral_const_mul,g₂,f₂,heq]

omit [IsProbabilityMeasure μ] in
lemma mean_adapted (hu : Test u) {s : ℝ} (hs : 0 ≤ s) :
    StronglyMeasurable[past B s] (fun x => meanV V u (B.coord s x,M.amp s)) := by
  have h : Measurable[past B s] (B.coord s) := coord_past B hs le_rfl
  have hc : Continuous (fun x : I → ℝ => meanV V u (x,M.amp s)) :=
    (mean_continuous hV hu).comp (by fun_prop)
  exact (hc.measurable.comp h).stronglyMeasurable

theorem conditional (hu : Test u) {s : ℝ} (hs : 0 ≤ s) :
    (fun x => meanV V u (B.coord s x,M.amp s)) =ᵐ[law B V] (law B V)[fun x => u (B.Y x)|past B s] := by
  have := probability (B := B) hV
  exact ae_eq_condExp_of_forall_setIntegral_eq (past_le B s) (terminal_int hV hu)
    (fun A hA _ => (mean_event hV hu hs hA).1) (fun A hA _ => (mean_event hV hu hs hA).2)
    (mean_adapted hV hu hs).aestronglyMeasurable

lemma mean_int (hu : Test u) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x => meanV V u (B.coord s x,M.amp s)) (law B V) := by
  simpa using (mean_event (B := B) hV hu hs (A := univ) MeasurableSet.univ).1

/-- Uniform moments of the conditional means. -/
theorem mean_moments (hu : Test u) (q : ℕ) : ∃ m, ∀ s ≥ 0,
    Integrable (fun x => |meanV V u (B.coord s x,M.amp s)|^q) (law B V) ∧
      (∫ x, |meanV V u (B.coord s x,M.amp s)|^q ∂law B V) ≤ m := by
  have hp := probability (B := B) hV
  let N := 2^(q+1)
  refine ⟨1 + ∫ x, u (B.Y x)^N ∂law B V,fun s hs => ?_⟩
  have hi := mean_int (B := B) hV (hu.pow N) hs
  have hbound (x : Ω) : |meanV V u (B.coord s x,M.amp s)|^q ≤
      1 + meanV V (fun y => u y^N) (B.coord s x,M.amp s) := by
    let z := meanV V u (B.coord s x,M.amp s)
    have h := mean_pow hV hu (B.coord s x,M.amp s) q
    have hN : Even N := ⟨2^q,by unfold N; rw [pow_succ]; ring⟩
    have hq : q ≤ N := (Nat.lt_two_pow_self (n := q)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ q))
    have : |z|^q ≤ 1 + z^N := by
      rw [← hN.pow_abs]
      rcases le_total |z| 1 with hz | hz
      · exact (pow_le_one₀ (abs_nonneg _) hz).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ hz hq).trans (le_add_of_nonneg_left zero_le_one)
    exact this.trans (by linarith)
  have hj : Integrable (fun x => 1 + meanV V (fun y => u y^N) (B.coord s x,M.amp s)) (law B V) :=
    (integrable_const _).add hi
  have hk : Integrable (fun x => |meanV V u (B.coord s x,M.amp s)|^q) (law B V) := by
    refine hj.mono' (((mean_adapted (B := B) hV hu hs).mono (past_le B s)).aestronglyMeasurable.norm.pow q)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hbound x
  refine ⟨hk,(integral_mono hk hj hbound).trans (le_of_eq ?_)⟩
  rw [integral_add (integrable_const _) hi]
  have h := (mean_event (B := B) hV (hu.pow N) hs (A := univ) MeasurableSet.univ).2
  simp only [Measure.restrict_univ] at h
  rw [h]
  simp

end Conditional

end Ordered.Profile.Built.FlowPath
end
