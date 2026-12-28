-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import QuarticField.Coordinates
public import Std.Tactic.BVDecide.Normalize.Prop
public import Ordered.Model
public import QuarticField.Convexity

/-!
# The two-endpoint convex hull argument of Section 3

Record the values on countably many tests dense on each support ball in the jet norm.
Laws of these records live in a metrizable space, so the subsequences from
`GibbsCompact` suffice for compactness. Bounded continuous expectations on the
records then give a faithful affine representation to which Krein–Milman applies.
-/

@[expose] public section
noncomputable section

open MeasureTheory QuarticField Filter Set
open scoped Topology BoundedContinuousFunction

namespace Ordered.Average

open QuarticField.Coordinates (Code)

private theorem jet_smul (c : ℝ) (f : Test) : jet (c • f) = c • jet f := by
  funext j
  simp only [jet, Pi.smul_apply, ← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  exact ae_of_all _ fun x =>
    iteratedFDeriv_const_smul_apply (a := c) (f := (f : Space → ℝ))
      ((f.contDiff.of_le (by simp)).contDiffAt (x := x))

/-- Local convergence controls every individual smear after scaling to the unit ball. -/
theorem tendsto_eval {X : ℕ → Field} {Y : Field}
    (hX : ∀ n, LocallyHMinus3 (X n)) (hY : LocallyHMinus3 Y)
    (h : LocalConvergence X Y) (f : Test) :
    Tendsto (fun n => X n f) atTop (𝓝 (Y f)) := by
  let c := ‖jet f‖ + 1
  have hc : 0 < c := by unfold c; positivity
  let g := c⁻¹ • f
  have hg : sobolev3 g ≤ 1 := by
    rw [sobolev3, show g = c⁻¹ • f from rfl, jet_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc, mul_one]
    exact le_add_of_nonneg_right zero_le_one
  have hg' : Tendsto (fun n => X n g) atTop (𝓝 (Y g)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h (tsupport g) g.hasCompactSupport ε hε] with n hn
    rw [Real.dist_eq]
    exact hn g Subset.rfl hg
  have eq (Z : Field) (hZ : LocallyHMinus3 Z) : c * Z g = Z f := by
    rw [← hZ.2.1, show g = c⁻¹ • f from rfl, smul_inv_smul₀ hc.ne']
  simpa only [eq Y hY, eq _ (hX _)] using hg'.const_mul c

/-- The values of a field on a double sequence of tests. In `exists_tests` the first
index selects a support ball and the second runs over a dense family there. -/
def record (a : ℕ → ℕ → Test) (X : Field) : Code := fun n k => X (a n k)

theorem measurable_record (a : ℕ → ℕ → Test) : Measurable (record a) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

/-- Keep the evaluation form of the encoder in the construction of
`Coordinates.recover`, so that convergence of the records follows coordinatewise. -/
theorem exists_tests :
    ∃ (a : ℕ → ℕ → Test) (d : Code → Field), Measurable d ∧
      ∀ X : SobolevField, d (record a X.val) = X.val := by
  choose a ha hd using Coordinates.family (id : Test → Test) ⟨0, rfl⟩
  choose N hN using Coordinates.eventually_supported (id : Test → Test)
  choose b hb using fun f => hd (N f) f (hN f)
  refine ⟨a, fun y f => limsup (fun k => y (N f) (b f k)) atTop, ?_, ?_⟩
  · exact Measurable.of_eval fun f =>
      Measurable.limsup fun k => (measurable_pi_apply (b f k)).comp (measurable_pi_apply (N f))
  intro X
  funext f
  apply Tendsto.limsup_eq
  rw [tendsto_iff_dist_tendsto_zero]
  obtain ⟨C, _, hC⟩ := X.property.2.2 _ (isCompact_closedBall (0 : Space) (N f : ℝ))
  have h := (tendsto_iff_dist_tendsto_zero.mp (hb f)).const_mul C
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => dist_nonneg) fun k => ?_
  rw [Real.dist_eq]
  exact hC _ (ha _ _) _ (hN f)

variable {a : ℕ → ℕ → Test} {d : Code → Field} {P Q R : State}
  {p : Parameters} {K : Specification}

/-- A bounded continuous function of a record is a test allowed by `LocalWeak`. -/
theorem observable_record (a : ℕ → ℕ → Test) (f : Code →ᵇ ℝ) :
    ContinuousObservable (f ∘ record a) := by
  refine ⟨f.continuous.measurable.comp (measurable_record a), ⟨‖f‖, fun X => ?_⟩, ?_⟩
  · rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm _
  intro X Y hX hY h
  have ht : Tendsto (fun n => record a (X n)) atTop (𝓝 (record a Y)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_eval hX hY h (a i j)
  exact (f.continuous.tendsto _).comp ht

/-- The double sequence of smears, in distribution. -/
def recordLaw (a : ℕ → ℕ → Test) (P : State) : ProbabilityMeasure Code := P.map (record a)

theorem decode_recordLaw (hd : Measurable d) (h : ∀ X : SobolevField, d (record a X.val) = X.val)
    (hP : FieldLaw P) : (recordLaw a P).map d = P := by
  obtain ⟨ν, rfl⟩ := hP
  apply ProbabilityMeasure.toMeasure_injective
  have he : d ∘ record a ∘ (Subtype.val : SobolevField → Field) = Subtype.val := funext h
  simp only [recordLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_record a) measurable_subtypeVal,
    Measure.map_map hd ((measurable_record a).comp measurable_subtypeVal), he]

/-- All bounded continuous expectations, with the product vector space topology. -/
abbrev Moments := (Code →ᵇ ℝ) → ℝ

def moments (μ : ProbabilityMeasure Code) : Moments := fun f => ∫ x, f x ∂μ.toMeasure

theorem continuous_moments : Continuous moments :=
  continuous_pi fun f => ProbabilityMeasure.continuous_integral f

/-- The coordinates used for convex geometry are expectations on the recorded field. -/
def profile (a : ℕ → ℕ → Test) (P : State) : Moments := moments (recordLaw a P)

theorem profile_apply (a : ℕ → ℕ → Test) (P : State) (f : Code →ᵇ ℝ) :
    profile a P f = mean P (f ∘ record a) :=
  integral_map (measurable_record a).aemeasurable f.continuous.measurable.aestronglyMeasurable

/-- Equality of profiles on a recovering family determines the actual field law. -/
theorem eq_of_profile_eq (hd : Measurable d) (h : ∀ X : SobolevField, d (record a X.val) = X.val)
    (hP : FieldLaw P) (hQ : FieldLaw Q) (he : profile a P = profile a Q) : P = Q := by
  have hμ : recordLaw a P = recordLaw a Q := by
    apply ProbabilityMeasure.toMeasure_injective
    exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => congrFun he f
  rw [← decode_recordLaw hd h hP, ← decode_recordLaw hd h hQ, hμ]

theorem tendsto_recordLaw (a : ℕ → ℕ → Test) {S : ℕ → State} (h : LocalWeak S P) :
    Tendsto (recordLaw a ∘ S) atTop (𝓝 (recordLaw a P)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto (fun n => profile a (S n) f) atTop (𝓝 (profile a P f))
  simp only [profile_apply]
  exact h.2.2 _ (observable_record a f)

/-- First use sequential compactness in the metrizable space of probability laws
on the records. The subsequent continuous image may have uncountably many coordinates. -/
theorem compact_profiles (a : ℕ → ℕ → Test) (hc : GibbsCompact p K) :
    IsCompact (profile a '' {P | DLR p K P}) := by
  have hs : IsSeqCompact (recordLaw a '' {P | DLR p K P}) := by
    intro u hu
    choose S hS hEq using hu
    obtain ⟨P, hP, σ, hσ, hw⟩ := hc S hS
    refine ⟨recordLaw a P, ⟨P, hP, rfl⟩, σ, hσ, ?_⟩
    exact (tendsto_recordLaw a hw).congr fun n => hEq (σ n)
  rw [show profile a = moments ∘ recordLaw a from rfl, image_comp]
  exact hs.isCompact.image continuous_moments

/-- Affinity includes the boundary weights zero and one. -/
theorem profile_mix (a : ℕ → ℕ → Test) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hm : Mix P Q R t) :
    profile a R = t • profile a P + (1 - t) • profile a Q := by
  funext f
  have hi (S : State) : Integrable (f ∘ record a) S.toMeasure :=
    Integrable.of_bound (observable_record a f).1.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, profile_apply, mean,
    Measure.restrict_univ, ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
    using hm.integral (hi P) (hi Q) univ

theorem convex_profiles (a : ℕ → ℕ → Test) (hc : GibbsConvex p K) :
    Convex ℝ (profile a '' {P | DLR p K P}) := by
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ t s ht hs hts
  have hs' : s = 1 - t := by linarith
  subst s
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht, sub_nonneg.mp hs⟩
  obtain ⟨R, hR, hm⟩ := hc P Q hP hQ t ht'
  exact ⟨R, hR, profile_mix a ht' hm⟩

/-- Extremality in the image implies extremality among all DLR laws. -/
theorem extreme_of_profile (hd : Measurable d) (h : ∀ X : SobolevField, d (record a X.val) = X.val)
    (hP : DLR p K P) (he : profile a P ∈ (profile a '' {Q | DLR p K Q}).extremePoints ℝ) :
    Extreme p K P := by
  refine ⟨hP, ?_⟩
  intro Q R hQ hR t ht hm
  have hs : profile a P ∈ openSegment ℝ (profile a Q) (profile a R) :=
    ⟨t, 1 - t, ht.1, sub_pos.mpr ht.2, add_sub_cancel _ _,
      (profile_mix a ⟨ht.1.le, ht.2.le⟩ hm).symm⟩
  obtain ⟨hq, hr⟩ := (mem_extremePoints.mp he).2 _ ⟨Q, hQ, rfl⟩ _ ⟨R, hR, rfl⟩ hs
  exact ⟨eq_of_profile_eq hd h hQ.1.1 hP.1.1 hq, eq_of_profile_eq hd h hR.1.1 hP.1.1 hr⟩

private theorem subset_segment {S : Set Moments} {x y : Moments}
    (hc : IsCompact S) (hv : Convex ℝ S) (he : S.extremePoints ℝ ⊆ {x, y}) :
    S ⊆ segment ℝ x y := by
  have hclosed : IsClosed (segment ℝ x y) := by
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  have hh : convexHull ℝ (S.extremePoints ℝ) ⊆ segment ℝ x y := by
    rw [← convexHull_pair]
    exact convexHull_mono he
  calc
    S = closure (convexHull ℝ (S.extremePoints ℝ)) := (closure_convexHull_extremePoints hc hv).symm
    _ ⊆ segment ℝ x y := closure_minimal hh hclosed

variable {lo hi : State}

/-- Section 3 on the full set of DLR laws. The coefficient multiplies the greatest
state. The conclusion also applies when the endpoints coincide. -/
theorem exists_mix_of_extreme (hv : GibbsConvex p K) (hc : GibbsCompact p K)
    (hend : Endpoints p K lo hi) (he : ∀ Q, Extreme p K Q → Q = lo ∨ Q = hi)
    (hP : DLR p K P) : ∃ t ∈ Icc (0 : ℝ) 1, Mix hi lo P t := by
  obtain ⟨a, d, hd, h⟩ := exists_tests
  have he' : (profile a '' {Q | DLR p K Q}).extremePoints ℝ ⊆ {profile a lo, profile a hi} := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := (mem_extremePoints.mp hx).1
    rcases he Q (extreme_of_profile hd h hQ hx) with rfl | rfl <;> simp
  have hs := subset_segment (compact_profiles a hc) (convex_profiles a hv) he'
  have hp : profile a P ∈ segment ℝ (profile a lo) (profile a hi) := hs ⟨P, hP, rfl⟩
  rw [segment_eq_image] at hp
  obtain ⟨t, ht, htP⟩ := hp
  obtain ⟨R, hR, hm⟩ := hv hi lo hend.2.1 hend.1 t ht
  have hRP : profile a R = profile a P := by
    rw [profile_mix a ht hm, add_comm]
    exact htP
  exact ⟨t, ht, eq_of_profile_eq hd h hR.1.1 hP.1.1 hRP ▸ hm⟩

end Ordered.Average
end
