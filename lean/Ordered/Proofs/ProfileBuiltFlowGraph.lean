-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowSite

/-! The interacting path, its Gaussian companion and the gradient on the sites
of the graph. Time t of the graph is 1+s in the modes. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Profile.Built.FlowSite
open ScaleEvolution Thermal FlowPath Collars

variable {k : ℕ} {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}
  (F : FlowModes.Frame G.w L T) (κ β : Fin k → ℝ)
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (B : Input F.M μ)

abbrev inter : Measure Ω := law B (well G κ β F.M)
def pathX (t : ℝ) (x : Ω) : Fin k → ℝ := F.M.synth (B.coord (max 0 (t-1)) x)
def pathY (t : ℝ) (x : Ω) : Fin k → ℝ := F.M.synth (inn B (well G κ β F.M) (t-1) x)
def pathg (t : ℝ) (x : Ω) (i : Fin k) : ℝ :=
  meanV (well G κ β F.M) (fun y => force G κ β (F.M.synth y) i) (place B (t-1) x)

variable {F B} (hκ : ∀ i, 0 < κ i)

omit [IsProbabilityMeasure μ] in
lemma X_cont (x : Ω) : Continuous (fun t => pathX F B t x) :=
  F.M.synth.continuous.comp ((continuous_fst.comp (place_cont B x)).comp
    (continuous_id.sub continuous_const))

omit [IsProbabilityMeasure μ] in
lemma X_meas (t : ℝ) : Measurable (pathX F B t) :=
  F.M.synth.continuous.measurable.comp (B.coord_meas _)

include hκ

omit [IsProbabilityMeasure μ] in
lemma Y_cont (x : Ω) : Continuous (fun t => pathY F κ β B t x) :=
  F.M.synth.continuous.comp ((continuous_pi fun i => inn_cont (well_valid G κ β hκ F.M) x i).comp
    (continuous_id.sub continuous_const))

omit [IsProbabilityMeasure μ] in
lemma Y_meas (t : ℝ) : Measurable (pathY F κ β B t) := by
  refine F.M.synth.continuous.measurable.comp ?_
  rcases le_total 0 (t-1) with ht | ht
  · exact inn_measurable (well_valid G κ β hκ F.M) ht
  · have : inn B (well G κ β F.M) (t-1) = inn B (well G κ β F.M) 0 := by
      funext x i
      simp [inn,max_eq_left ht,Ioc_eq_empty_of_le ht]
    rw [this]
    exact inn_measurable (well_valid G κ β hκ F.M) le_rfl

omit [IsProbabilityMeasure μ] in
lemma g_cont (x : Ω) (i : Fin k) : Continuous (fun t => pathg F κ β B t x i) :=
  ((mean_continuous (well_valid G κ β hκ F.M) (force_test G κ β F.M i)).comp (place_cont B x)).comp
    (continuous_id.sub continuous_const)

omit [IsProbabilityMeasure μ] in
lemma g_meas (t : ℝ) (i : Fin k) : Measurable (fun x => pathg F κ β B t x i) := by
  refine (mean_continuous (well_valid G κ β hκ F.M) (force_test G κ β F.M i)).measurable.comp ?_
  exact (B.coord_meas _).prodMk measurable_const

omit [IsProbabilityMeasure μ] in
theorem joint_paths : Measurable (fun z : ℝ × Ω => pathX F B z.1 z.2) ∧
    Measurable (fun z : ℝ × Ω => pathY F κ β B z.1 z.2) ∧
    Measurable (fun z : ℝ × Ω => pathg F κ β B z.1 z.2) :=
  ⟨measurable_uncurry_of_continuous_of_measurable (u := pathX F B) X_cont X_meas,
    measurable_uncurry_of_continuous_of_measurable (u := pathY F κ β B) (Y_cont κ β hκ) (Y_meas κ β hκ),
    measurable_uncurry_of_continuous_of_measurable (u := pathg F κ β B)
      (fun x => continuous_pi fun i => g_cont κ β hκ x i)
      (fun t => Measurable.of_eval fun i => g_meas κ β hκ t i)⟩

omit [IsProbabilityMeasure μ] in
theorem adapted_paths {t : ℝ} (ht : 1 ≤ t) (i : Fin k) :
    StronglyMeasurable[past B (t-1)] (fun x => pathX F B t x i) ∧
      StronglyMeasurable[past B (t-1)] (fun x => pathY F κ β B t x i) := by
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  constructor
  · have h : Measurable[past B (t-1)] (B.coord (t-1)) := coord_past B hs le_rfl
    have he : (fun x => pathX F B t x i) = (fun y => F.M.synth y i) ∘ B.coord (t-1) := by
      funext x; simp only [pathX,max_eq_right hs,Function.comp_apply]
    rw [he]
    exact ((site_test F.M i).smooth.continuous.measurable.comp h).stronglyMeasurable
  · have he : (fun x => pathY F κ β B t x i) = fun x => ∑ l, inn B (well G κ β F.M) (t-1) x l * F.M.b l i := by
      funext x; exact synth_apply _ _ _
    rw [he]
    exact Finset.stronglyMeasurable_fun_sum _ fun l _ =>
      (inn_past (well_valid G κ β hκ F.M) hs l).mul_const _

omit [IsProbabilityMeasure μ] hκ in
theorem path_begins (h0 : ∀ x, B.W 0 x = 0) (x : Ω) : pathX F B 1 x = 0 ∧ pathY F κ β B 1 x = 0 := by
  have h₁ : B.coord 0 x = 0 := by funext i; simp [Input.coord,Modes.observe,h0]
  have h₂ : inn B (well G κ β F.M) 0 x = 0 := funext fun i => inn_zero h0 x i
  constructor
  · simp [pathX,h₁]
  · simp [pathY,h₂]

/-- The velocity of the modes is C²g on the sites. -/
theorem velocity {t : ℝ} (ht : 1 ≤ t) (x : Ω) (i : Fin k) :
    (∑ j, G.w j * square G T t i j * pathg F κ β B t x j) =
      F.M.synth (fun l => vel B (well G κ β F.M) l (t-1) x) i := by
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  have hW := well_valid G κ β hκ F.M
  have hsq (i j) : square G T t i j = ∑ l, F.M.r (t-1) l ^ 2 * F.M.b l i * F.M.b l j := by
    have h := F.square hs i j
    rw [add_sub_cancel] at h
    exact h
  have hsum (S : Finset (Fin k)) (a : Fin k → ℝ) (p : Pt (Fin k)) :
      meanV (well G κ β F.M) (fun y => ∑ j ∈ S, a j * force G κ β (F.M.synth y) j) p =
        ∑ j ∈ S, a j * meanV (well G κ β F.M) (fun y => force G κ β (F.M.synth y) j) p := by
    induction S using Finset.induction_on with
    | empty => simp [mean_const hW]
    | insert j S hj ih =>
      simp_rw [Finset.sum_insert hj]
      have h₂ : Test (fun y => ∑ j ∈ S, a j * force G κ β (F.M.synth y) j) := by
        have : (fun y => ∑ j ∈ S, a j * force G κ β (F.M.synth y) j) =
            fun y => ∑ j, (if j ∈ S then a j else 0) * force G κ β (F.M.synth y) j := by
          funext y
          simp [Finset.sum_ite_mem,ite_mul]
        rw [this]
        exact Test.sum fun j => (Test.const _).mul (force_test G κ β F.M j)
      rw [mean_add hW ((Test.const _).mul (force_test G κ β F.M j)) h₂,mean_scale,ih]
  have hslope (l) : slope B (well G κ β F.M) l (t-1) x = ∑ j, G.w j * F.M.b l j * pathg F κ β B t x j := by
    unfold FlowPath.slope pathg
    rw [show D (e l) (well G κ β F.M) = fun y => ∑ j, G.w j * F.M.b l j * force G κ β (F.M.synth y) j from
      funext fun y => well_deriv G κ β F.M l y]
    exact hsum _ _ _
  rw [synth_apply]
  unfold vel
  simp_rw [hslope,hsq,max_eq_right hs,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem path_drift {t : ℝ} (ht : 1 ≤ t) (x : Ω) (i : Fin k) :
    pathX F B t x i - pathY F κ β B t x i =
      -∫ s in Ioc 1 t, ∑ j, G.w j * square G T s i j * pathg F κ β B s x j := by
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  have hW := well_valid G κ β hκ F.M
  have h₁ : (∫ s in Ioc 1 t, ∑ j, G.w j * square G T s i j * pathg F κ β B s x j) =
      ∫ s in Ioc 1 t, ∑ l, vel B (well G κ β F.M) l (s-1) x * F.M.b l i := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [velocity κ β hκ hs.1.le,synth_apply]
  have hi (l : Fin k) (_ : l ∈ Finset.univ) : Integrable
      (fun s => vel B (well G κ β F.M) l s x * F.M.b l i) (volume.restrict (Ioc 0 (t-1))) :=
    ((vel_cont hW l x).mul continuous_const).integrableOn_Ioc
  rw [h₁,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_right (fun s => ∑ l, vel B (well G κ β F.M) l s x * F.M.b l i),
    sub_self,intervalIntegral.integral_of_le hs,integral_finsetSum _ hi]
  unfold pathX pathY
  rw [synth_apply,synth_apply,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const]
  unfold inn
  ring

theorem path_gradient {t : ℝ} (ht : 1 ≤ t) (i : Fin k) :
    (fun x => pathg F κ β B t x i) =ᵐ[inter F κ β B]
      (inter F κ β B)[fun x => Polynomial.p (final G κ β) (B.Φ x) i +
        Polynomial.r (final G κ β) (B.Φ x) i | past B (t-1)] := by
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  have h := conditional (B := B) (well_valid G κ β hκ F.M) (force_test G κ β F.M i) hs
  unfold pathg place
  rw [max_eq_right hs]
  exact h

theorem path_field {t : ℝ} (ht : 1 ≤ t) (i : Fin k) :
    (fun x => ∑ j, G.w j * square G T t i j * pathg F κ β B t x j) =ᵐ[inter F κ β B]
      fun x => ∑ j, G.w j * freeResolvent T t i j *
        (pathX F B t x j - ((inter F κ β B)[fun x => B.Φ x j | past B (t-1)]) x) := by
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  have hW := well_valid G κ β hκ F.M
  have hc (l : Fin k) := conditional (B := B) hW (coord_white l) hs
  have hΦ (j : Fin k) := conditional (B := B) hW (site_test F.M j) hs
  filter_upwards [ae_all_iff.mpr hΦ] with x hx
  have hker (j) : freeResolvent T t i j = ∑ l, F.M.r (t-1) l * F.M.b l i * F.M.b l j := by
    have h := F.kernel (t-1) hs i j
    rw [add_sub_cancel] at h
    exact h.symm
  let p : Pt (Fin k) := (B.coord (t-1) x,F.M.amp (t-1))
  have hmean (j) : meanV (well G κ β F.M) (fun y => F.M.synth y j) p =
      ∑ l, meanV (well G κ β F.M) (fun y : Fin k → ℝ => y l) p * F.M.b l j := by
    have key (S : Finset (Fin k)) : Test (fun y : Fin k → ℝ => ∑ l ∈ S, F.M.b l j * y l) ∧
        meanV (well G κ β F.M) (fun y : Fin k → ℝ => ∑ l ∈ S, F.M.b l j * y l) p =
          ∑ l ∈ S, F.M.b l j * meanV (well G κ β F.M) (fun y : Fin k → ℝ => y l) p := by
      induction S using Finset.induction_on with
      | empty => simpa [mean_const hW] using (Test.const (E := Fin k → ℝ) 0)
      | insert l S hl ih =>
        simp_rw [Finset.sum_insert hl]
        have h₁ := (Test.const (F.M.b l j)).mul (coord_white l)
        exact ⟨h₁.add ih.1,by rw [mean_add hW h₁ ih.1,mean_scale,ih.2]⟩
    have h := (key Finset.univ).2
    have e₁ : (fun y => F.M.synth y j) = fun y => ∑ l, F.M.b l j * y l := by
      funext y; rw [synth_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e₁,h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hdiff (j) : pathX F B t x j - ((inter F κ β B)[fun x => B.Φ x j | past B (t-1)]) x =
      F.M.synth (fun l => F.M.r (t-1) l * slope B (well G κ β F.M) l (t-1) x) j := by
    have hx' := hx j
    change meanV (well G κ β F.M) (fun y => F.M.synth y j) p = _ at hx'
    have e₁ : (inter F κ β B)[fun x => B.Φ x j | past B (t-1)] x =
      ((law B (well G κ β F.M))[fun x => F.M.synth (B.Y x) j | past B (t-1)]) x := rfl
    rw [e₁,← hx',hmean]
    unfold pathX
    rw [max_eq_right hs,synth_apply,synth_apply,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hg := mean_gradient hW p l
    have ha : F.M.amp (t-1) l ^ 2 = F.M.r (t-1) l := Real.sq_sqrt (F.M.r_pos hs l).le
    change B.coord (t-1) x l - _ = F.M.amp (t-1) l ^ 2 * _ at hg
    rw [ha] at hg
    rw [← sub_mul,hg]
    unfold FlowPath.slope place
    rw [max_eq_right hs]
  rw [velocity κ β hκ ht]
  simp_rw [hdiff,hker]
  have hp (l) : (∑ j, G.w j * F.M.b l j * F.M.synth (fun l => F.M.r (t-1) l *
      slope B (well G κ β F.M) l (t-1) x) j) = F.M.r (t-1) l * slope B (well G κ β F.M) l (t-1) x :=
    F.M.project F.ortho _ l
  rw [synth_apply]
  have e₂ : (∑ j, G.w j * (∑ l, F.M.r (t-1) l * F.M.b l i * F.M.b l j) *
      F.M.synth (fun l => F.M.r (t-1) l * slope B (well G κ β F.M) l (t-1) x) j) =
      ∑ l, F.M.r (t-1) l * F.M.b l i * ∑ j, G.w j * F.M.b l j * F.M.synth (fun l => F.M.r (t-1) l *
        slope B (well G κ β F.M) l (t-1) x) j := by
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e₂]
  simp_rw [hp]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold vel
  rw [max_eq_right hs]
  ring

omit [IsProbabilityMeasure μ] in
/-- The law of the terminal field. -/
theorem path_gibbs [IsProbabilityMeasure μ] (hΦ : μ.map B.Φ = G.μ) (f : (Fin k → ℝ) → ℝ) (hf : Measurable f) :
    (∫ x, f (B.Φ x) ∂inter F κ β B) = (∫ y, G.weightFn κ β y * f y ∂G.μ) / G.Z κ β := by
  have hW := well_valid G κ β hκ F.M
  have hm : Measurable B.Φ := F.M.synth.continuous.measurable.comp B.my
  have hwm : Measurable (G.weightFn κ β) := by
    unfold Collars.Grid.weightFn Collars.Grid.action Scale.single Scale.wick
    simp only [ite_true,Bool.false_eq_true,ite_false]
    fun_prop
  have hZ : G.Z κ β = norm B (well G κ β F.M) := by
    unfold Collars.Grid.Z
    rw [← hΦ,integral_map hm.aemeasurable hwm.aestronglyMeasurable]
    rfl
  unfold inter
  have hI := integral_map (μ := μ) (f := fun y => G.weightFn κ β y * f y) hm.aemeasurable
    (hwm.mul hf).aestronglyMeasurable
  rw [law_eq hW,hZ,← hΦ,hI,← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change Real.exp _ / _ * _ = Real.exp _ * _ / _
  rw [div_mul_eq_mul_div]
  rfl

end Ordered.Profile.Built.FlowSite
end
