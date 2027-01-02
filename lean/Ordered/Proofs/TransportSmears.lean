-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TransportTrace

/-! Change of surface tests and of one-sided bulk approximations. The
Hausdorff measure is Euclidean, whereas the growth balls in Approximates
use the lattice sup norm. We enlarge those balls by an operator bound. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Topology

namespace Ordered.Transport

variable (g : O) (h : E)

theorem move_surface (S : Set Space) :
    MeasurePreserving (move g h) (surfaceMeasure (move g h ⁻¹' S)) (surfaceMeasure S) := by
  let e := g.toIsometryEquiv.trans (IsometryEquiv.addRight h)
  let μ := (Measure.hausdorffMeasure 2 : Measure E).map coord
  have hm : Measurable (move g h) := (move g h).continuous.measurable
  have he : (move g h) ∘ coord = coord ∘ e := by
    funext x
    simp [move_apply, e]
  have hμ : μ.map (move g h) = μ := by
    unfold μ
    rw [Measure.map_map hm coord.continuous.measurable, he,
      ← Measure.map_map coord.continuous.measurable e.continuous.measurable,
      e.map_hausdorffMeasure]
  have hz : MeasurePreserving (move g h)
      (ENNReal.ofReal (Real.pi / 4) • μ) (ENNReal.ofReal (Real.pi / 4) • μ) :=
    ⟨hm, by rw [Measure.map_smul _ hm.aemeasurable, hμ]⟩
  exact hz.restrict_preimage_emb (move g h).measurableEmbedding S

theorem integral_pull (μ ν : Measure Space) (hm : MeasurePreserving (move g h) μ ν)
    (ψ : Space → ℝ) (f : Test) :
    (∫ x, ψ x * pull g h f x ∂μ) = ∫ y, ψ ((move g h).symm y) * f y ∂ν := by
  rw [← hm.integral_comp (move g h).measurableEmbedding
    (fun y => ψ ((move g h).symm y) * f y)]
  simp only [Homeomorph.symm_apply_apply]
  rfl

private theorem growth_pull (a : ℕ → Test) (C : ℝ)
    (hb : ∀ n x (r : ℝ), 0 < r → (∫ y in Metric.ball x r, |a n y|) ≤ C * r ^ 2) :
    ∃ C' : ℝ, ∀ n x (r : ℝ), 0 < r →
      (∫ y in Metric.ball x r, |pull g h (a n) y|) ≤ C' * r ^ 2 := by
  let L := ‖(linear g).toContinuousLinearMap‖ + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨C * L ^ 2, fun n x r hr => ?_⟩
  have hsub : move g h '' Metric.ball x r ⊆ Metric.ball (move g h x) (L * r) := by
    rintro _ ⟨y,hy,rfl⟩
    rw [Metric.mem_ball, move_affine, move_affine, dist_add_right]
    exact ((linear g).toContinuousLinearMap.dist_le_opNorm y x).trans_lt
      (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (le_add_of_nonneg_right zero_le_one)
        (Metric.mem_ball.mp hy) dist_nonneg hL)
  have hi : Integrable (fun y => |a n y|) (volume : Measure Space) :=
    ((a n).contDiff.continuous.integrable_of_hasCompactSupport (a n).hasCompactSupport).abs
  calc
    _ = ∫ y in move g h '' Metric.ball x r, |a n y| :=
      ((move_volume g h).setIntegral_image_emb (move g h).measurableEmbedding
        (fun y => |a n y|) (Metric.ball x r)).symm
    _ ≤ ∫ y in Metric.ball (move g h x) (L * r), |a n y| :=
      setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall hsub)
    _ ≤ C * (L * r) ^ 2 := hb n _ _ (mul_pos hL hr)
    _ = _ := by rw [mul_pow, mul_assoc]

/-- Every admissible bulk approximation pulls back to an admissible one
on the corresponding side of the preimage surface. -/
theorem approximates_pull {U S : Set Space} {f : Test} {a : ℕ → Test}
    (ha : Approximates U S f a) :
    Approximates (move g h ⁻¹' U) (move g h ⁻¹' S) (pull g h f) (pull g h ∘ a) := by
  obtain ⟨hu, hw, ⟨K,hk,hs⟩, ⟨C,hb⟩, ht⟩ := ha
  refine ⟨fun n => pull_mem g h (hu n), ?_,
    ⟨_,compact_preimage g h hk, fun n => pull_mem g h (hs n)⟩,
    growth_pull g h a C hb, ?_⟩
  · intro W ho hW
    rw [tsupport_pull, ← preimage_inter] at hW
    have inc : tsupport f ∩ S ⊆ (move g h).symm ⁻¹' W := by
      intro x hx
      apply hW
      rwa [mem_preimage, Homeomorph.apply_symm_apply]
    filter_upwards [hw _ (ho.preimage (move g h).symm.continuous) inc] with n hn
    rw [Function.comp_apply, tsupport_pull]
    intro x hx
    simpa using (show (move g h).symm (move g h x) ∈ W from hn hx)
  · intro ψ hψ
    simp only [Function.comp_apply, integral_pull g h _ _ (move_volume g h),
      integral_pull g h _ _ (move_surface g h S)]
    exact ht (ψ ∘ (move g h).symm) (hψ.comp (move g h).symm.continuous)

theorem denseOnSurface_pull {S : Set Space} {f : ℕ → Test} (hf : DenseOnSurface S f) :
    DenseOnSurface (move g h ⁻¹' S) (pull g h ∘ f) := by
  intro u
  let v := pull g.symm (-(g.symm h)) u
  have hu : pull g h v = u := by
    apply TestFunction.ext
    intro x
    change u (move g.symm (-(g.symm h)) (move g h x)) = u x
    rw [← move_symm, Homeomorph.symm_apply_apply]
  obtain ⟨K,hk,hv,ht⟩ := hf v
  refine ⟨_,compact_preimage g h hk, hu ▸ pull_mem g h (f := v) hv, ?_⟩
  intro ε hε
  obtain ⟨n,hn,happrox⟩ := ht ε hε
  refine ⟨n,pull_mem g h (f := f n) hn, fun x hx => ?_⟩
  rw [← hu]
  exact happrox (move g h x) hx

theorem approximates_unpull {U S : Set Space} {f : Test} {a : ℕ → Test}
    (ha : Approximates (move g h ⁻¹' U) (move g h ⁻¹' S) (pull g h f) a) :
    Approximates U S f (pull g.symm (-(g.symm h)) ∘ a) := by
  have h' := approximates_pull g.symm (-(g.symm h)) ha
  have hinv (W : Set Space) : move g.symm (-(g.symm h)) ⁻¹' (move g h ⁻¹' W) = W := by
    ext x
    simp only [mem_preimage, ← move_symm, Homeomorph.apply_symm_apply]
  have hu : pull g.symm (-(g.symm h)) (pull g h f) = f := by
    apply TestFunction.ext
    intro x
    change f (move g h (move g.symm (-(g.symm h)) x)) = f x
    rw [← move_symm, Homeomorph.apply_symm_apply]
  rwa [hinv, hinv, hu] at h'

/-- Convergence in measure transfers locally. Only a tail of the smears
has to be supported in the window. Use the subsequence characterization
so that absolute continuity is applied just to a measurable null event. -/
theorem smear_limit_of_chart {P S : State} {W : Set Space} {a : ℕ → Test}
    {u : Field → ℝ} (ha : ∀ᶠ n in atTop, a n ∈ regionTests W)
    (hu : Measurable[regionSigma W] u) (hac : marginal P W ≪ marginal S W)
    (hl : TendstoInMeasure S.toMeasure (fun n X => X (a n)) atTop u) :
    TendstoInMeasure P.toMeasure (fun n X => X (a n)) atTop u := by
  classical
  let b (n : ℕ) (X : Field) := if a n ∈ regionTests W then X (a n) else (0 : ℝ)
  have mb (n : ℕ) : Measurable[regionSigma W] (b n) := by
    by_cases hn : a n ∈ regionTests W
    · simp only [b, ite_eq_left hn]
      exact (measurable_pi_apply (⟨a n,hn⟩ : ↥(regionTests W))).comp
        (show Measurable[regionSigma W] (observe W) from Measurable.of_comap_le le_rfl)
    · simp only [b, ite_eq_right hn]
      exact measurable_const
  have eq (Q : State) : ∀ᶠ n in atTop, (fun X => X (a n)) =ᵐ[Q.toMeasure] b n := by
    filter_upwards [ha] with n hn
    simp [b, hn]
  have hl' := hl.congr' (eq S) EventuallyEq.rfl
  refine TendstoInMeasure.congr' ((eq P).mono (fun _ he => he.symm)) EventuallyEq.rfl ?_
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => ((mb n).mono (regionSigma_le _) le_rfl).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨ms,hms,hh⟩ := (hl'.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  have hm : MeasurableSet[regionSigma W]
      {X | Tendsto (fun i => b (ns (ms i)) X) atTop (𝓝 (u X))} := by
    let : MeasurableSpace Field := regionSigma W
    exact measurableSet_tendsto_fun (fun i => mb (ns (ms i))) hu
  obtain ⟨A,hA,hpre⟩ := hm.compl
  change ∀ᵐ X ∂S.toMeasure, Tendsto (fun i => b (ns (ms i)) X) atTop (𝓝 (u X)) at hh
  rw [ae_iff] at hh ⊢
  have hpre' : observe W ⁻¹' A = {X | ¬ Tendsto (fun i => b (ns (ms i)) X) atTop
      (𝓝 (u X))} := hpre
  rw [← hpre', ← Measure.map_apply (measurable_observe W) hA] at hh ⊢
  exact hac hh

variable {g h} {p : Parameters} {K : Specification} {D : Domain}
  {T S : State} {s t : ℕ} {τ : Trace → Trace}

/-- At the source reference, pulled smears converge to the code specified by
the trace action. A single window works for both directions of approach. -/
theorem TraceAction.smear_limit (hτ : TraceAction K g h D T S τ)
    (hr : ReferenceEquivalence p)
    (he : Encloses (source g h D).val s) (ht : Reference p s T)
    (he' : Encloses D.val t) (hs : Reference p t S)
    {U : Set Space} {f : Test} {a : ℕ → Test} {i : ℕ}
    (ha : Approximates U (frontier D.val) f a)
    (hl : TendstoInMeasure S.toMeasure (fun n X => X (a n)) atTop (fun X => K.trace D X i)) :
    TendstoInMeasure T.toMeasure (fun n X => X (pull g h (a n))) atTop
      (fun X => τ (K.trace (source g h D) X) i) := by
  obtain ⟨_,F,hf,hF,hτ⟩ := hτ
  obtain ⟨W,ho,hb,hD,hW,hW',_⟩ := common_window g h D he he'
  have hfw : Measurable[regionSigma W] (F ∘ observe D.val) :=
    hf.comp (Measurable.of_comap_le (regionSigma_mono (subset_closure.trans hD)))
  let u : Field → ℝ := fun X => F (observe D.val X) i
  have hm : Measurable[regionSigma W] u := (measurable_pi_apply i).comp hfw
  have hi : (fun X => K.trace D X i) =ᵐ[S.toMeasure] u :=
    hF.symm.fun_comp (fun z => z i)
  have hv := smear_limit_of_chart
    (ha.2.1 W ho (inter_subset_right.trans (frontier_subset_closure.trans hD))) hm
    (hr g h W ho hb s t T S hW ht hW' hs).1 (hl.congr_right hi)
  refine TendstoInMeasure.congr_right (g := u ∘ act g h)
    (hτ.fun_comp (fun z => z i)) ?_
  intro ε hε
  have hh := hv ε hε
  rw [ProbabilityMeasure.toMeasure_map] at hh
  have hmu := hm.mono (regionSigma_le W) le_rfl
  have hmset (n : ℕ) : MeasurableSet {X : Field | ε ≤ edist (X (a n)) (u X)} :=
    measurableSet_le measurable_const ((measurable_pi_apply _).edist hmu)
  simp_rw [Measure.map_apply (measurable_act g h) (hmset _)] at hh
  exact hh

private theorem local_domination {D : Domain} {P : State}
    (hr : ReferenceEquivalence p) (he : Encloses D.val s) (ht : Reference p s T)
    (hp : LocallyNormal p P ∨ ∃ n, Encloses D.val n ∧ Reference p n P) :
    ∃ W : Set Space, IsOpen W ∧ closure D.val ⊆ W ∧ marginal P W ≪ marginal T W := by
  obtain ⟨z,hz⟩ := he
  rcases hp with hp | ⟨n,⟨w,hw⟩,hp⟩
  · obtain ⟨W,ho,hs,hc,hk⟩ := exists_open_between_and_isCompact_closure
      D.property.2.isCompact_closure Metric.isOpen_ball hz
    exact ⟨W,ho,hs,hr.normal_ac hp ho (hk.isBounded.subset subset_closure) ⟨z,hc⟩ ht⟩
  · obtain ⟨W,ho,hs,hc,hk⟩ := exists_open_between_and_isCompact_closure
      D.property.2.isCompact_closure (Metric.isOpen_ball.inter Metric.isOpen_ball)
      (subset_inter hz hw)
    exact ⟨W,ho,hs,hr.compare ho (hk.isBounded.subset subset_closure)
      ⟨w,hc.trans inter_subset_right⟩ hp ⟨z,hc.trans inter_subset_left⟩ ht⟩

private theorem transfer_coordinate {P : State} {family : Set State} {γ : TraceMap}
    {U : Set Space} {f : Test} {a : ℕ → Test} {u : Trace → ℝ}
    (hr : ReferenceEquivalence p) (he : Encloses D.val s) (ht : Reference p s T)
    (hp : LocallyNormal p P ∨ ∃ n, Encloses D.val n ∧ Reference p n P)
    (hγ : SharpTrace D.val family γ) (hT : T ∈ family) (hP : P ∈ family)
    (hu : Measurable u) (ha : Approximates U (frontier D.val) f a)
    (hl : TendstoInMeasure T.toMeasure (fun n X => X (a n)) atTop (u ∘ γ)) :
    TendstoInMeasure P.toMeasure (fun n X => X (a n)) atTop (u ∘ γ) := by
  obtain ⟨W,ho,hs,hac⟩ := local_domination (D := D) hr he ht hp
  obtain ⟨F,hf,hFT,hFP⟩ := hγ.read_pair hT hP ho (frontier_subset_closure.trans hs)
  have hm : Measurable[regionSigma W] (u ∘ (F ∘ observe W)) :=
    hu.comp (hf.comp (Measurable.of_comap_le le_rfl))
  exact (smear_limit_of_chart
    (ha.2.1 W ho (inter_subset_right.trans (frontier_subset_closure.trans hs)))
    hm hac (hl.congr_right (hFT.symm.fun_comp u))).congr_right (hFP.fun_comp u)

/-- The transported code is itself a sharp trace, using the pullbacks of
the target dense family. This proves recovery from the chosen smoothings
on either side for each law in the indicated family. The conull sets can depend on that law. -/
theorem TraceAction.sharp {family family' : Set State}
    (hτ : TraceAction K g h D T S τ) (hr : ReferenceEquivalence p)
    (he : Encloses (source g h D).val s) (ht : Reference p s T)
    (he' : Encloses D.val t) (hs : Reference p t S)
    (hγ : SharpTrace (source g h D).val family (K.trace (source g h D))) (hT : T ∈ family)
    (hγ' : SharpTrace D.val family' (K.trace D)) (hS : S ∈ family')
    (hdom : ∀ P ∈ family, LocallyNormal p P ∨
      ∃ n, Encloses (source g h D).val n ∧ Reference p n P) :
    SharpTrace (source g h D).val family (τ ∘ K.trace (source g h D)) := by
  refine ⟨hτ.1.comp hγ.1, ?_, ?_⟩
  · intro P hP
    have step (U : Set Space) (hh : ReadFrom P U (K.trace (source g h D))) :
        ReadFrom P U (τ ∘ K.trace (source g h D)) := by
      obtain ⟨v,mv,hv⟩ := hh
      exact ⟨τ ∘ v,hτ.1.comp mv,hv.fun_comp τ⟩
    exact ⟨step _ (hγ.2.1 P hP).1,step _ (hγ.2.1 P hP).2⟩
  obtain ⟨f,hd,hf⟩ := hγ'.2.2
  have hfront : frontier (source g h D).val = move g h ⁻¹' frontier D.val :=
    ((move g h).preimage_frontier _).symm
  refine ⟨pull g h ∘ f, hfront.symm ▸ denseOnSurface_pull g h hd, ?_⟩
  intro i U hU
  obtain ⟨V,hV,rfl⟩ : ∃ V : Set Space, (V = D.val ∨ V = exterior D.val) ∧
      U = move g h ⁻¹' V := by
    rcases hU with rfl | rfl
    · exact ⟨D.val, Or.inl rfl, rfl⟩
    · exact ⟨exterior D.val, Or.inr rfl, exterior_preimage g h _⟩
  obtain ⟨a,ha,hlim⟩ := hf i V hV
  have hb : Approximates (move g h ⁻¹' V) (frontier (source g h D).val)
      ((pull g h ∘ f) i) (pull g h ∘ a) := by
    rw [hfront]
    exact approximates_pull g h ha
  refine ⟨_,hb,?_⟩
  intro P hP
  exact transfer_coordinate (D := source g h D) (u := fun z => τ z i)
    hr he ht (hdom P hP) hγ hT hP ((measurable_pi_apply i).comp hτ.1) hb
    (hτ.smear_limit hr he ht he' hs ha (hlim S hS))

end Ordered.Transport
end
