-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Curvature
public import Ordered.Proofs.Singular.ShellIntegrals
public import Ordered.Proofs.Singular.FourthRowContinuum
public import Ordered.Proofs.Singular.TriangleNormalTail
public import Ordered.Proofs.Singular.MismatchedCutoffs

-- Copyright (C) Dave Goel 2026--now. See LICENSE.


@[expose] public section

noncomputable section

namespace Ordered.Singular

/-!
# Section 19 Continuum 3D/6D Singular Integrals, Mismatched Shell Cutoffs, and Discharge of `CylinderCurvatureKernelBounds`

This top-level module (`Ordered.Proofs.Singular`) imports `Ordered.Proofs.Curvature` and combines
the four continuum singular-integral submodules:
* `Ordered.Proofs.Singular.ShellIntegrals` — 3D Euclidean volumes, unit-sphere `volume.toSphere`
  surface area (`4π`) & antipodal invariance, polar integration on balls/bands/exteriors, exact
  `‖z - x₀‖^{-2}` and `√‖z‖ / ‖z‖^3` local singular integrals, bathtub `(vol E)^{1/3}` uniform
  integrability, separated-centers two-inverse-squares bounds, and 3D `yukawaG` moments (`L^2`,
  `L^s` for `2 ≤ s < 3`, and `∫_{ℝ³} ‖z‖^2 G(‖z‖)^4 = 1 / (256 π^3)`).
* `Ordered.Proofs.Singular.FourthRowContinuum` — continuum `L^2` Cauchy–Schwarz, `L^2 ∩ L^∞ → L^s`
  row interpolation on infinite-volume spaces, 1D `L^2(ℝ)` Green-kernel norm & time-shift increment,
  combined spherical-harmonic + time spectral `L^2` row-difference bound for `(19.1)`, uniform-in-`η`
  continuum fourth-row `U^4 - F^4 - 4 B_R(1) F^3` and `(q, ρ)` `O(R^{-2})` integral bounds, and
  polynomial expansion + `volume.toSphere` antipodal cancellation `O_R(η)` of the scaled-chart
  exclusion radius `s_η(ω)`.
* `Ordered.Proofs.Singular.TriangleNormalTail` — continuum `L^{4/3} → L^2` Schur pairing and
  three-edge replacement (`|t_F - t_U| ≤ 6 c_0 c_2 c_{8/3}^4 R^{-2}`) on arbitrary `[SFinite μ]`
  measure spaces, unconditional derivative proofs of geodesic polar & exponential-map chord Taylor
  bounds `|cylNormalDist R z w - ‖z - w‖| ≤ (3/2)(m/R)^2 ‖z - w‖` and `|J - 1| ≤ (1/3)(m/R)^2` for
  all three triangle edges, 6D unit-shell disjoint-singularities bound (`≤ 1024 π^2`), exact `r^6 r^{-6} = 1`
  scale invariance across all shells `shell6D r`, global 6D integrability of
  `m^2 (1 + m) e^{-m/2} / (‖z‖^2 ‖w‖^2 ‖z - w‖^2)`, and 6D Euclidean + continuum cylinder `U`
  exponential tail bounds outside `{m ≤ c_0 R}`.
* `Ordered.Proofs.Singular.MismatchedCutoffs` — exact scaled-chart chord identity
  `‖scaledChartMap R z - scaledChartMap R w‖ = exp((z₀ + w₀)/(2 R)) cylNormalDist R z w`, smooth
  chart/cylinder relative `O_R(m)` threshold bounds, unit-shell three-band linear bounds
  `≤ C (b - a)`, single-shell `O_R(r)` (uniform in `η`) and `O_R(η)` (fixed-shell) bounds, and full
  `η ↓ 0` convergence of the mismatched-cutoff discrepancy across all dyadic shells plus far region.

Here we prove:
1. **Product-cylinder opposite-edge shift invariance** (`cylinder_triangle_opposite_edge_shift`),
   shifting fixed time on `ℝ` and averaging over a homogeneous finite sphere measure `σ` (the paper).
2. **End-to-end normal-chart `U`-triangle vs. 6D Euclidean `G`-triangle comparison with mismatched
   cutoffs** (`u_vs_euclidean_triangle_mismatched_cutoffs_bound_R3`), instantiated unconditionally
   to both cylinder chord cutoffs (`cylNormalDist R > η`) and physical scaled-chart cutoffs
   (`‖scaledChartMap R z - scaledChartMap R w‖ > η`).
3. **Continuum discharge of `Ordered.Curvature.CylinderCurvatureKernelBounds`**
   (`Section11CylinderKernelData.toCylinderCurvatureKernelBounds`) from minimal upstream §11 Lemma
   `fp:main` PDE inputs, yielding **Lemma 19.1 (`|S(K, M; k, b)| ≤ c R^{-2}` and `O(R)` two-chart
   curvature cost)** end-to-end!
-/

open MeasureTheory Set Metric
open scoped ENNReal Pointwise symmDiff

/-! ## 1. Continuum Product-Cylinder Opposite-Edge Shift Invariance (the paper) -/

/-- Exact measure-preserving shear-reflection `(t₁, t₂) ↦ (t₂ - t₁, -t₁)` on `ℝ × ℝ`. -/
theorem measurePreserving_timeTriangleShift :
    MeasurePreserving (fun p : ℝ × ℝ => (p.2 - p.1, -p.1))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  let ψ : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun p => (p.2 - p.1, -p.1)
      invFun := fun q => (-q.2, q.1 - q.2)
      left_inv := fun ⟨t1, t2⟩ => by simp
      right_inv := fun ⟨u, v⟩ => by simp
      measurable_toFun := (measurable_snd.sub measurable_fst).prodMk measurable_fst.neg
      measurable_invFun := measurable_snd.neg.prodMk (measurable_fst.sub measurable_snd) }
  refine ⟨ψ.measurable, Measure.ext fun E hE => ?_⟩
  change (Measure.map ψ ((volume : Measure ℝ).prod volume)) E = _
  rw [Measure.map_apply ψ.measurable hE, ← lintegral_indicator_one hE,
    ← lintegral_indicator_one (hE.preimage ψ.measurable)]
  have hc : (ψ ⁻¹' E).indicator (1 : ℝ × ℝ → ℝ≥0∞) = (E.indicator 1) ∘ ψ := rfl
  rw [hc, lintegral_prod _ ((measurable_one.indicator hE).comp ψ.measurable).aemeasurable]
  dsimp only [Function.comp]
  have hinner : ∀ t1 : ℝ,
      (∫⁻ t2 : ℝ, (E.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (ψ (t1, t2))) =
        ∫⁻ u : ℝ, (E.indicator 1) (u, -t1) := fun t1 =>
    lintegral_sub_right_eq_self (fun u : ℝ => (E.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (u, -t1)) t1
  simp_rw [hinner]
  rw [lintegral_neg_eq_self (fun v : ℝ => ∫⁻ u : ℝ, (E.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (u, v)),
    ← lintegral_prod_symm _ (measurable_one.indicator hE).aemeasurable]

/-- **Product-Cylinder Opposite-Edge Triangle Shift Identity (the paper)**:
on `ℝ × S` equipped with `μ = (volume : Measure ℝ).prod σ` where `[IsFiniteMeasure σ]` and
`0 < σ.real univ`, if `K1, K2, K3 : (ℝ × S) → (ℝ × S) → ℝ` are time-translation invariant
(`Ki (t₁ + h, x₁) (t₂ + h, x₂) = Ki (t₁, x₁) (t₂, x₂)`) and their double integrals at base `(0, x)`
are independent of the sphere point `x ∈ S` (sphere homogeneity), then shifting time by `-t₁` and
averaging over `S` equates the triangle integral with `K1` on edge 1 to the triangle integral with
`K2` on edge 1 (moving the opposite edge `(j, l)` to an incident edge `((0, x₀), j')`)! -/
theorem cylinder_triangle_opposite_edge_shift
    {S : Type*} [MeasurableSpace S] (σ : Measure S) [IsFiniteMeasure σ]
    (hσ_pos : 0 < σ.real univ)
    (K1 K2 K3 : (ℝ × S) → (ℝ × S) → ℝ)
    (hK1_m : Measurable (Function.uncurry K1))
    (hK2_m : Measurable (Function.uncurry K2))
    (hK3_m : Measurable (Function.uncurry K3))
    (hK1_nn : ∀ a b, 0 ≤ K1 a b) (hK2_nn : ∀ a b, 0 ≤ K2 a b) (hK3_nn : ∀ a b, 0 ≤ K3 a b)
    (hK1_shift : ∀ t1 t2 h : ℝ, ∀ x1 x2 : S,
      K1 (t1 + h, x1) (t2 + h, x2) = K1 (t1, x1) (t2, x2))
    (hK2_shift : ∀ t1 t2 h : ℝ, ∀ x1 x2 : S,
      K2 (t1 + h, x1) (t2 + h, x2) = K2 (t1, x1) (t2, x2))
    (hK3_shift : ∀ t1 t2 h : ℝ, ∀ x1 x2 : S,
      K3 (t1 + h, x1) (t2 + h, x2) = K3 (t1, x1) (t2, x2))
    (x0 : S) {M_cap : ℝ}
    (hint1 : ∀ x : S,
      Integrable
        (fun p : (ℝ × S) × (ℝ × S) => K1 (0, x) p.1 * K2 p.1 p.2 * K3 p.2 (0, x))
        (((volume : Measure ℝ).prod σ).prod ((volume : Measure ℝ).prod σ)))
    (hint2 : ∀ x : S,
      Integrable
        (fun p : (ℝ × S) × (ℝ × S) => K2 (0, x) p.1 * K3 p.1 p.2 * K1 p.2 (0, x))
        (((volume : Measure ℝ).prod σ).prod ((volume : Measure ℝ).prod σ)))
    (hcap1 : ∀ x : S,
      (∫ p : (ℝ × S) × (ℝ × S), K1 (0, x) p.1 * K2 p.1 p.2 * K3 p.2 (0, x)
        ∂(((volume : Measure ℝ).prod σ).prod ((volume : Measure ℝ).prod σ))) ≤ M_cap)
    (hcap2 : ∀ x : S,
      (∫ p : (ℝ × S) × (ℝ × S), K2 (0, x) p.1 * K3 p.1 p.2 * K1 p.2 (0, x)
        ∂(((volume : Measure ℝ).prod σ).prod ((volume : Measure ℝ).prod σ))) ≤ M_cap)
    (hhom1 : ∀ x : S,
      (∫ p : (ℝ × S) × (ℝ × S), K1 (0, x) p.1 * K2 p.1 p.2 * K3 p.2 (0, x)
        ∂(((volume : Measure ℝ).prod σ).prod ((volume : Measure ℝ).prod σ))) =
      (∫ p : (ℝ × S) × (ℝ × S), K1 (0, x0) p.1 * K2 p.1 p.2 * K3 p.2 (0, x0)
        ∂(((volume : Measure ℝ).prod σ).prod ((volume : Measure ℝ).prod σ))))
    (hhom2 : ∀ x : S,
      (∫ p : (ℝ × S) × (ℝ × S), K2 (0, x) p.1 * K3 p.1 p.2 * K1 p.2 (0, x)
        ∂(((volume : Measure ℝ).prod σ).prod ((volume : Measure ℝ).prod σ))) =
      (∫ p : (ℝ × S) × (ℝ × S), K2 (0, x0) p.1 * K3 p.1 p.2 * K1 p.2 (0, x0)
        ∂(((volume : Measure ℝ).prod σ).prod ((volume : Measure ℝ).prod σ)))) :
    (∫ p : (ℝ × S) × (ℝ × S), K1 (0, x0) p.1 * K2 p.1 p.2 * K3 p.2 (0, x0)
      ∂(((volume : Measure ℝ).prod σ).prod ((volume : Measure ℝ).prod σ))) =
    (∫ p : (ℝ × S) × (ℝ × S), K2 (0, x0) p.1 * K3 p.1 p.2 * K1 p.2 (0, x0)
      ∂(((volume : Measure ℝ).prod σ).prod ((volume : Measure ℝ).prod σ))) := by
  set μ := (volume : Measure ℝ).prod σ
  set ν := μ.prod μ
  set I1 := ∫ p : (ℝ × S) × (ℝ × S), K1 (0, x0) p.1 * K2 p.1 p.2 * K3 p.2 (0, x0) ∂ν
  set I2 := ∫ p : (ℝ × S) × (ℝ × S), K2 (0, x0) p.1 * K3 p.1 p.2 * K1 p.2 (0, x0) ∂ν
  let F1 : S × ((ℝ × S) × (ℝ × S)) → ℝ :=
    fun q => K1 (0, q.1) q.2.1 * K2 q.2.1 q.2.2 * K3 q.2.2 (0, q.1)
  let F2 : S × ((ℝ × S) × (ℝ × S)) → ℝ :=
    fun q => K2 (0, q.1) q.2.1 * K3 q.2.1 q.2.2 * K1 q.2.2 (0, q.1)
  have hF1_m : Measurable F1 := by
    have h0x : Measurable (fun q : S × ((ℝ × S) × (ℝ × S)) => ((0 : ℝ), q.1)) :=
      Measurable.prodMk measurable_const measurable_fst
    have hp1 : Measurable (fun q : S × ((ℝ × S) × (ℝ × S)) => q.2.1) :=
      measurable_fst.comp measurable_snd
    have hp2 : Measurable (fun q : S × ((ℝ × S) × (ℝ × S)) => q.2.2) :=
      measurable_snd.comp measurable_snd
    exact ((hK1_m.comp (h0x.prodMk hp1)).mul (hK2_m.comp (hp1.prodMk hp2))).mul
      (hK3_m.comp (hp2.prodMk h0x))
  have hF2_m : Measurable F2 := by
    have h0x : Measurable (fun q : S × ((ℝ × S) × (ℝ × S)) => ((0 : ℝ), q.1)) :=
      Measurable.prodMk measurable_const measurable_fst
    have hp1 : Measurable (fun q : S × ((ℝ × S) × (ℝ × S)) => q.2.1) :=
      measurable_fst.comp measurable_snd
    have hp2 : Measurable (fun q : S × ((ℝ × S) × (ℝ × S)) => q.2.2) :=
      measurable_snd.comp measurable_snd
    exact ((hK2_m.comp (h0x.prodMk hp1)).mul (hK3_m.comp (hp1.prodMk hp2))).mul
      (hK1_m.comp (hp2.prodMk h0x))
  have hF1_nn : ∀ q, 0 ≤ F1 q := fun q =>
    mul_nonneg (mul_nonneg (hK1_nn _ _) (hK2_nn _ _)) (hK3_nn _ _)
  have hF2_nn : ∀ q, 0 ≤ F2 q := fun q =>
    mul_nonneg (mul_nonneg (hK2_nn _ _) (hK3_nn _ _)) (hK1_nn _ _)
  have hF1_int : Integrable F1 (σ.prod ν) := by
    rw [integrable_prod_iff hF1_m.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hint1, ?_⟩
    refine Integrable.mono' (integrable_const M_cap)
      hF1_m.aestronglyMeasurable.norm.integral_prod_right' (Filter.Eventually.of_forall fun x => ?_)
    have heq : (∫ p, ‖F1 (x, p)‖ ∂ν) = ∫ p, F1 (x, p) ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun p => Real.norm_of_nonneg (hF1_nn (x, p)))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), heq]
    exact hcap1 x
  have hF2_int : Integrable F2 (σ.prod ν) := by
    rw [integrable_prod_iff hF2_m.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hint2, ?_⟩
    refine Integrable.mono' (integrable_const M_cap)
      hF2_m.aestronglyMeasurable.norm.integral_prod_right' (Filter.Eventually.of_forall fun x => ?_)
    have heq : (∫ p, ‖F2 (x, p)‖ ∂ν) = ∫ p, F2 (x, p) ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun p => Real.norm_of_nonneg (hF2_nn (x, p)))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), heq]
    exact hcap2 x
  -- Build measure-preserving rearrangement `ι : S × ((ℝ × S) × (ℝ × S)) ≃ᵐ (ℝ × ℝ) × (S × (S × S))`:
  let eb : (S × (ℝ × S)) ≃ᵐ (ℝ × (S × S)) :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl S)).trans
        MeasurableEquiv.prodAssoc)
  have heb_mp :
      MeasurePreserving eb
        (σ.prod ((volume : Measure ℝ).prod σ))
        ((volume : Measure ℝ).prod (σ.prod σ)) :=
    (measurePreserving_prodAssoc (volume : Measure ℝ) σ σ).comp
      (((Measure.measurePreserving_swap (μ := σ) (ν := (volume : Measure ℝ))).prod
          (MeasurePreserving.id σ)).comp
        (MeasurePreserving.symm MeasurableEquiv.prodAssoc
          (measurePreserving_prodAssoc σ (volume : Measure ℝ) σ)))
  let e1 : ((ℝ × S) × (ℝ × S)) ≃ᵐ ((ℝ × ℝ) × (S × S)) :=
    MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl ℝ).prodCongr eb).trans MeasurableEquiv.prodAssoc.symm)
  have he1_mp : MeasurePreserving e1 ν (((volume : Measure ℝ).prod volume).prod (σ.prod σ)) :=
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc
        (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (σ.prod σ))).comp
      (((MeasurePreserving.id (volume : Measure ℝ)).prod heb_mp).comp
        (measurePreserving_prodAssoc (volume : Measure ℝ) σ ((volume : Measure ℝ).prod σ)))
  let e2 : (S × ((ℝ × ℝ) × (S × S))) ≃ᵐ ((ℝ × ℝ) × (S × (S × S))) :=
    (MeasurableEquiv.prodAssoc.symm).trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (S × S))).trans
        MeasurableEquiv.prodAssoc)
  have he2_mp :
      MeasurePreserving e2
        (σ.prod (((volume : Measure ℝ).prod volume).prod (σ.prod σ)))
        (((volume : Measure ℝ).prod volume).prod (σ.prod (σ.prod σ))) :=
    (measurePreserving_prodAssoc ((volume : Measure ℝ).prod volume) σ (σ.prod σ)).comp
      (((Measure.measurePreserving_swap (μ := σ) (ν := (volume : Measure ℝ).prod volume)).prod
          (MeasurePreserving.id (σ.prod σ))).comp
        (MeasurePreserving.symm MeasurableEquiv.prodAssoc
          (measurePreserving_prodAssoc σ ((volume : Measure ℝ).prod volume) (σ.prod σ))))
  let ι : (S × ((ℝ × S) × (ℝ × S))) ≃ᵐ ((ℝ × ℝ) × (S × (S × S))) :=
    ((MeasurableEquiv.refl S).prodCongr e1).trans e2
  have hι_mp :
      MeasurePreserving ι (σ.prod ν)
        (((volume : Measure ℝ).prod volume).prod (σ.prod (σ.prod σ))) :=
    he2_mp.comp ((MeasurePreserving.id σ).prod he1_mp)
  -- Cyclic shift `(x, (y1, y2)) ↦ (y1, (y2, x))` on `S × (S × S)` is `prodAssoc ∘ prodComm`:
  let cycS : (S × (S × S)) ≃ᵐ (S × (S × S)) :=
    MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
  have hcycS_mp : MeasurePreserving cycS (σ.prod (σ.prod σ)) (σ.prod (σ.prod σ)) :=
    (measurePreserving_prodAssoc σ σ σ).comp
      (Measure.measurePreserving_swap (μ := σ) (ν := σ.prod σ))
  let ψT : (ℝ × ℝ) → (ℝ × ℝ) := fun p => (p.2 - p.1, -p.1)
  let Ψ : (S × ((ℝ × S) × (ℝ × S))) → (S × ((ℝ × S) × (ℝ × S))) :=
    fun q => ι.symm (ψT (ι q).1, cycS (ι q).2)
  have hΨ_mp : MeasurePreserving Ψ (σ.prod ν) (σ.prod ν) :=
    (MeasurePreserving.symm ι hι_mp).comp
      ((measurePreserving_timeTriangleShift.prod hcycS_mp).comp hι_mp)
  -- Check pointwise `F2 (Ψ q) = F1 q`:
  have hF2_Ψ : ∀ q, F2 (Ψ q) = F1 q := by
    intro ⟨x, ⟨⟨t1, y1⟩, ⟨t2, y2⟩⟩⟩
    have hΨ_eval :
        Ψ (x, ((t1, y1), (t2, y2))) = (y1, ((t2 - t1, y2), (-t1, x))) := by
      rfl
    rw [hΨ_eval]
    dsimp [F1, F2]
    have h1 : K1 (-t1, x) (0, y1) = K1 (0, x) (t1, y1) := by
      simpa using (hK1_shift (-t1) 0 t1 x y1).symm
    have h2 : K2 (0, y1) (t2 - t1, y2) = K2 (t1, y1) (t2, y2) := by
      simpa using (hK2_shift 0 (t2 - t1) t1 y1 y2).symm
    have h3 : K3 (t2 - t1, y2) (-t1, x) = K3 (t2, y2) (0, x) := by
      simpa using (hK3_shift (t2 - t1) (-t1) t1 y2 x).symm
    rw [h1, h2, h3]
    ring
  -- Average both `F1` and `F2` over `σ.prod ν`:
  have havg1 : (∫ q, F1 q ∂(σ.prod ν)) = σ.real univ * I1 := by
    rw [integral_prod F1 hF1_int]
    have hc : (fun x : S => ∫ p, F1 (x, p) ∂ν) = fun _ => I1 := by
      ext x; exact hhom1 x
    rw [hc, integral_const, smul_eq_mul]
  have havg2 : (∫ q, F2 q ∂(σ.prod ν)) = σ.real univ * I2 := by
    rw [integral_prod F2 hF2_int]
    have hc : (fun x : S => ∫ p, F2 (x, p) ∂ν) = fun _ => I2 := by
      ext x; exact hhom2 x
    rw [hc, integral_const, smul_eq_mul]
  have heq_avg : (∫ q, F1 q ∂(σ.prod ν)) = ∫ q, F2 q ∂(σ.prod ν) := by
    have hcomp : F1 = fun q => F2 (Ψ q) := funext fun q => (hF2_Ψ q).symm
    rw [hcomp]
    symm
    calc
      (∫ q, F2 q ∂(σ.prod ν))
          = ∫ q, F2 q ∂(Measure.map Ψ (σ.prod ν)) := by rw [hΨ_mp.map_eq]
      _ = ∫ q, F2 (Ψ q) ∂(σ.prod ν) :=
          integral_map hΨ_mp.measurable.aemeasurable
            (by rw [hΨ_mp.map_eq]; exact hF2_int.aestronglyMeasurable)
  rw [havg1, havg2] at heq_avg
  exact (mul_right_inj' (ne_of_gt hσ_pos)).mp heq_avg

/-! ## 2. Normal-Chart `U` Triangle vs. 6D Euclidean `G` Triangle with Mismatched Cutoffs -/

/-- Explicit `R`-independent constant bounding the normal-chart + Euclidean-tail `U`-vs-`G` triangle
discrepancy `|t_{U,norm}(η) - t_G(η)| ≤ cUGNormConst * R^{-2} + err(η)`. -/
def cUGNormConst : ℝ :=
  (2326 / (16 * Real.pi ^ 2) ^ 3) * (1024 * Real.pi ^ 2 * (8 / 3 + 12288)) +
    512 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3

theorem cUGNormConst_nonneg : 0 ≤ cUGNormConst := by
  unfold cUGNormConst
  positivity

/-- **Normal-Chart `U`-Triangle vs. 6D Euclidean `G`-Triangle Bound with Mismatched Cutoffs
(the paper)**:
for ANY `R ≥ 1` and ANY smooth chart edge cutoffs `(d₁, d₂, d₃)` on `{max ‖z‖ ‖w‖ ≤ R / 2}` (holding
unconditionally for BOTH cylinder chord cutoffs `cylNormalDist R` and physical scaled-chart cutoffs
`scaledChartMap R`), the difference between the normal-coordinate `U`-triangle integral with chart
cutoff `d_i > η` and the full 6D Euclidean `G`-triangle integral with Euclidean cutoff `e_i > η` is
bounded for ALL `η > 0` by `cUGNormConst * R^{-2} + err(η)` where `err(η) → 0` as `η ↓ 0`! -/
theorem u_vs_euclidean_triangle_mismatched_cutoffs_bound_R3
    {R CR r0 cLo cHi : ℝ} (hR : 1 ≤ R)
    {d1 d2 d3 : R3 × R3 → ℝ}
    (hc : SmoothChartEdgeCutoffs d1 d2 d3 {p : R3 × R3 | max ‖p.1‖ ‖p.2‖ ≤ R / 2} CR r0 cLo cHi) :
    let ΩR : Set (R3 × R3) := {p | max ‖p.1‖ ‖p.2‖ ≤ R / 2}
    let uTri : R3 × R3 → ℝ := fun p =>
      normalProductJacobian R p.1 p.2 *
        ((Ordered.Curvature.yukawaG (cylNormalDist R p.1 0)) ^ 2 *
          (Ordered.Curvature.yukawaG (cylNormalDist R p.2 0)) ^ 2 *
          (Ordered.Curvature.yukawaG (cylNormalDist R p.1 p.2)) ^ 2)
    let err : ℝ → ℝ := fun η =>
      ∫ p in (chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩ ΩR, euclideanTriangleIntegrand p
    Filter.Tendsto err (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      ∀ {η : ℝ}, 0 < η →
        |(∫ p in chartTriCutoff d1 d2 d3 η ∩ ΩR, uTri p) -
            (∫ p in eucTriCutoff η, euclideanTriangleIntegrand p)| ≤
          cUGNormConst * R⁻¹ ^ 2 + err η := by
  intro ΩR uTri err
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  refine ⟨mismatched_cutoff_full_tendsto_zero hc, fun {η} hη => ?_⟩
  set A : Set (R3 × R3) := chartTriCutoff d1 d2 d3 η ∩ ΩR
  set B : Set (R3 × R3) := eucTriCutoff η ∩ ΩR
  set TailEuc : Set (R3 × R3) := eucTriCutoff η ∩ {p | R / 2 < max ‖p.1‖ ‖p.2‖}
  have hch_m : MeasurableSet (chartTriCutoff d1 d2 d3 η) :=
    chartTriCutoff_measurable hc.hd1_meas hc.hd2_meas hc.hd3_meas η
  have heu_m : MeasurableSet (eucTriCutoff η) := eucTriCutoff_measurable η
  have hA_m : MeasurableSet A := hch_m.inter hc.hΩ_meas
  have hB_m : MeasurableSet B := heu_m.inter hc.hΩ_meas
  have hm_m : Measurable (fun p : R3 × R3 => max ‖p.1‖ ‖p.2‖) :=
    (continuous_norm.comp continuous_fst).measurable.max
      (continuous_norm.comp continuous_snd).measurable
  have hTail_m : MeasurableSet TailEuc :=
    heu_m.inter (measurableSet_lt measurable_const hm_m)
  -- Integrability of `euclideanTriangleIntegrand` on `eucTriCutoff η`, `A`, `B`, `TailEuc`:
  have heuc_int : IntegrableOn euclideanTriangleIntegrand (eucTriCutoff η) := by
    refine (integrableOn_and_euclidean_triangle_exponential_tail_R3 hη).1.mono_set ?_
    intro p hp
    exact lt_of_lt_of_le hp.1 (le_max_left _ _)
  have hB_int : IntegrableOn euclideanTriangleIntegrand B := heuc_int.mono_set inter_subset_left
  have hTail_int : IntegrableOn euclideanTriangleIntegrand TailEuc :=
    heuc_int.mono_set inter_subset_left
  have hA_euc_int : IntegrableOn euclideanTriangleIntegrand A := by
    have hcHi_pos : 0 < cHi := lt_of_lt_of_le zero_lt_one hc.hcHi_ge1
    have hδ0 : 0 < η / cHi := div_pos hη hcHi_pos
    refine (integrableOn_and_euclidean_triangle_exponential_tail_R3 hδ0).1.mono_set ?_
    intro p ⟨hch, hdom⟩
    have he1 : η / cHi < ‖p.1‖ :=
      (div_lt_iff₀' hcHi_pos).mpr (lt_of_lt_of_le hch.1 (hc.hcomp1 p hdom).2)
    exact lt_of_lt_of_le he1 (le_max_left _ _)
  -- 1. Normal-region comparison on `A`:
  have hnorm_comp := normal_region_triangle_integral_comparison_R3
    (R := R) (c0 := 1 / 2) hR_pos (by norm_num) le_rfl (chartTriCutoff d1 d2 d3 η) hch_m
  have hA_eq :
      chartTriCutoff d1 d2 d3 η ∩ {p | max ‖p.1‖ ‖p.2‖ ≤ (1 / 2) * R} = A := by
    have : (1 / 2 : ℝ) * R = R / 2 := by ring
    rw [this]
  rw [hA_eq] at hnorm_comp
  have huTri_A_int : IntegrableOn uTri A := by
    have := hnorm_comp.1.add hA_euc_int
    refine this.congr_fun (fun p _ => ?_) hA_m
    dsimp only [Pi.add_apply, uTri, euclideanTriangleIntegrand]
    exact sub_add_cancel _ _
  have hdiff1 :
      |(∫ p in A, uTri p) - (∫ p in A, euclideanTriangleIntegrand p)| ≤
        ((2326 / (16 * Real.pi ^ 2) ^ 3) * (1024 * Real.pi ^ 2 * (8 / 3 + 12288))) * R⁻¹ ^ 2 := by
    rw [← integral_sub huTri_A_int hA_euc_int]
    exact hnorm_comp.2
  -- 2. Mismatched-cutoff comparison between `A` and `B` (`A ∆ B = (chart ∆ euc) ∩ ΩR`):
  have hsymm_inter : A ∆ B = (chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩ ΩR := by
    ext p
    simp only [A, B, mem_symmDiff, mem_inter_iff]
    tauto
  have hdiff2 : |(∫ p in A, euclideanTriangleIntegrand p) - (∫ p in B, euclideanTriangleIntegrand p)| ≤ err η := by
    have h := abs_setIntegral_sub_le_symmDiff
      euclideanTriangleIntegrand_nonneg hA_m hB_m hA_euc_int hB_int
    rwa [hsymm_inter] at h
  -- 3. Euclidean tail on `TailEuc = eucTriCutoff η ∩ {R / 2 < max ‖z‖ ‖w‖}`:
  have heuc_split : eucTriCutoff η = B ∪ TailEuc := by
    ext p
    simp only [B, TailEuc, ΩR, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hp => (le_or_gt (max ‖p.1‖ ‖p.2‖) (R / 2)).elim (fun h => Or.inl ⟨hp, h⟩)
      (fun h => Or.inr ⟨hp, h⟩), fun h => h.elim And.left And.left⟩
  have heuc_disj : Disjoint B TailEuc := by
    rw [Set.disjoint_left]
    intro p h1 h2
    have hle : max ‖p.1‖ ‖p.2‖ ≤ R / 2 := h1.2
    have hgt : R / 2 < max ‖p.1‖ ‖p.2‖ := h2.2
    linarith
  have heuc_sum :
      (∫ p in eucTriCutoff η, euclideanTriangleIntegrand p) =
        (∫ p in B, euclideanTriangleIntegrand p) + (∫ p in TailEuc, euclideanTriangleIntegrand p) := by
    conv_lhs => rw [heuc_split]
    exact setIntegral_union heuc_disj hTail_m hB_int hTail_int
  have htail_bound :
      |(∫ p in TailEuc, euclideanTriangleIntegrand p)| ≤
        (512 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * R⁻¹ ^ 2 := by
    rw [abs_of_nonneg (integral_nonneg fun p => euclideanTriangleIntegrand_nonneg p)]
    have ht := (integrableOn_and_euclidean_triangle_exponential_tail_R3 (half_pos hR_pos)).2
      (eucTriCutoff η)
    calc
      (∫ p in TailEuc, euclideanTriangleIntegrand p)
          ≤ (128 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) / (R / 2) ^ 2 :=
            le_trans ht.1 ht.2
      _ = (512 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * R⁻¹ ^ 2 := by ring
  -- Combine all three pieces:
  rw [heuc_sum]
  have hrew :
      (∫ p in A, uTri p) -
          ((∫ p in B, euclideanTriangleIntegrand p) +
            (∫ p in TailEuc, euclideanTriangleIntegrand p)) =
        ((∫ p in A, uTri p) - (∫ p in A, euclideanTriangleIntegrand p)) +
          ((∫ p in A, euclideanTriangleIntegrand p) - (∫ p in B, euclideanTriangleIntegrand p)) -
          (∫ p in TailEuc, euclideanTriangleIntegrand p) := by
    ring
  rw [hrew]
  calc
    |((∫ p in A, uTri p) - (∫ p in A, euclideanTriangleIntegrand p)) +
        ((∫ p in A, euclideanTriangleIntegrand p) - (∫ p in B, euclideanTriangleIntegrand p)) -
        (∫ p in TailEuc, euclideanTriangleIntegrand p)|
        ≤ |((∫ p in A, uTri p) - (∫ p in A, euclideanTriangleIntegrand p)) +
            ((∫ p in A, euclideanTriangleIntegrand p) - (∫ p in B, euclideanTriangleIntegrand p))| +
            |∫ p in TailEuc, euclideanTriangleIntegrand p| := abs_sub _ _
    _ ≤ |(∫ p in A, uTri p) - (∫ p in A, euclideanTriangleIntegrand p)| +
          |(∫ p in A, euclideanTriangleIntegrand p) - (∫ p in B, euclideanTriangleIntegrand p)| +
          |∫ p in TailEuc, euclideanTriangleIntegrand p| := by
        linarith [abs_add_le
          ((∫ p in A, uTri p) - (∫ p in A, euclideanTriangleIntegrand p))
          ((∫ p in A, euclideanTriangleIntegrand p) - (∫ p in B, euclideanTriangleIntegrand p))]
    _ ≤ ((2326 / (16 * Real.pi ^ 2) ^ 3) * (1024 * Real.pi ^ 2 * (8 / 3 + 12288))) * R⁻¹ ^ 2 +
          err η +
          (512 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * R⁻¹ ^ 2 :=
        add_le_add (add_le_add hdiff1 hdiff2) htail_bound
    _ = cUGNormConst * R⁻¹ ^ 2 + err η := by
        unfold cUGNormConst; ring

/-! ## 3. Discharge of `CylinderCurvatureKernelBounds` and End-to-End Lemma 19.1 -/

/-- Minimal upstream §11 (`Lemma 11.1`, `fp:main`) PDE and cylinder-chart pullback data on a
continuum cylinder measure space `(α, μ)` `[SFinite μ]`, from which **all** fourth-row and
triangle-row kernel bounds in `Ordered.Curvature.CylinderCurvatureKernelBounds F G R` are proved! -/
structure Section11CylinderKernelData
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (F G : Ordered.Curvature.LocalRows) (R : ℝ) where
  /-- Base point `x₀ ∈ α` on the physical cylinder `(0, x₀) ∈ ℝ × S_R^2`. -/
  base : α
  /-- Cylinder chord distance `D : α → α → ℝ`. -/
  D : α → α → ℝ
  /-- Continuum cylinder mass-one Green kernel `F_kern : α → α → ℝ`. -/
  Fkern : α → α → ℝ
  /-- Smooth chart/cylinder edge-length functions `(d₁, d₂, d₃)` on the normal chart `ℝ³ × ℝ³`
  (instantiated e.g. via `smoothChartEdgeCutoffs_cylNormalDist` or `smoothChartEdgeCutoffs_scaledChartMap`). -/
  d1 : R3 × R3 → ℝ
  d2 : R3 × R3 → ℝ
  d3 : R3 × R3 → ℝ
  CR : ℝ
  r0 : ℝ
  cLo : ℝ
  cHi : ℝ
  /-- Finite-part shifts `B_R(1)` and `J_R(1)` and constants `c_{fp}, c_0, c_1, c_2, c_{8/3}, c_{2,h}, c_{8/3,h}`. -/
  BR1 : ℝ
  JR1 : ℝ
  cfp : ℝ
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c83 : ℝ
  c2h : ℝ
  c83h : ℝ
  /-- `η ↓ 0` exclusion error for the fourth row (proved `O_R(η)` in `fourth_row_exclusion_discrepancy_toSphere_bound_R3`). -/
  fourthExclErr : ℝ → ℝ
  hR : 1 ≤ R
  hcfp : 0 ≤ cfp
  hc0 : 0 ≤ c0
  hc1 : 0 ≤ c1
  hc2 : 0 ≤ c2
  hc83 : 0 ≤ c83
  hc2h : 0 ≤ c2h
  hc83h : 0 ≤ c83h
  hdiag : G.γ - F.γ = BR1
  hcube : G.j - F.j = JR1
  hfp_bound : |BR1| + |JR1| ≤ cfp * R⁻¹ ^ 2
  hD_nn : ∀ a b, 0 ≤ D a b
  hD_symm : ∀ a b, D a b = D b a
  hD_meas : Measurable (Function.uncurry D)
  hFkern_nn : ∀ a b, 0 ≤ Fkern a b
  hFkern_symm : ∀ a b, Fkern a b = Fkern b a
  hFkern_meas : Measurable (Function.uncurry Fkern)
  /-- §11 PDE supremum bound `|F - U| ≤ c_0 R^{-2}` away from `D = 0`. -/
  hsup : ∀ a b, 0 < D a b → |Fkern a b - Ordered.Curvature.yukawaG (D a b)| ≤ c0 * R⁻¹ ^ 2
  /-- `(19.1)` spectral increment bound on `0 < D ≤ 1` (proved from spectral modes in
  `continuum_spectral_row_L2_diff_bound`). -/
  hnear : ∀ b, 0 < D base b → D base b ≤ 1 →
    |Ordered.Curvature.yukawaG (D base b) - Fkern base b - BR1| ≤
      c1 * R⁻¹ ^ 2 * Real.sqrt (D base b)
  /-- `L^2` and `L^{8/3}` row bounds for `Fkern`, `U`, and half-decay `U_{1/2}` (proved on `ℝ³` in
  `ShellIntegrals` and lifted to `Fkern` by `Lp_row_bound_from_L2_and_sup`). -/
  hL2_F : ∀ a, Integrable (fun b => (if D a b = 0 then 0 else Fkern a b) ^ 2) μ ∧
    (∫ b, (if D a b = 0 then 0 else Fkern a b) ^ 2 ∂μ) ≤ c2 ^ 2
  hL2_U : ∀ a, Integrable (fun b => (if D a b = 0 then 0 else Ordered.Curvature.yukawaG (D a b)) ^ 2) μ ∧
    (∫ b, (if D a b = 0 then 0 else Ordered.Curvature.yukawaG (D a b)) ^ 2 ∂μ) ≤ c2 ^ 2
  hL83_F : ∀ a, Integrable (fun b => (if D a b = 0 then 0 else Fkern a b) ^ (8 / 3 : ℝ)) μ ∧
    (∫ b, (if D a b = 0 then 0 else Fkern a b) ^ (8 / 3 : ℝ) ∂μ) ≤ c83 ^ (8 / 3 : ℝ)
  hL83_U : ∀ a, Integrable (fun b => (if D a b = 0 then 0 else Ordered.Curvature.yukawaG (D a b)) ^ (8 / 3 : ℝ)) μ ∧
    (∫ b, (if D a b = 0 then 0 else Ordered.Curvature.yukawaG (D a b)) ^ (8 / 3 : ℝ) ∂μ) ≤ c83 ^ (8 / 3 : ℝ)
  hL2_half : ∀ a,
    Integrable (fun b => (if D a b = 0 then 0 else Real.exp (-D a b / 2) / (4 * Real.pi * D a b)) ^ 2) μ ∧
    (∫ b, (if D a b = 0 then 0 else Real.exp (-D a b / 2) / (4 * Real.pi * D a b)) ^ 2 ∂μ) ≤ c2h ^ 2
  hL83_half : ∀ a,
    Integrable (fun b => (if D a b = 0 then 0 else Real.exp (-D a b / 2) / (4 * Real.pi * D a b)) ^ (8 / 3 : ℝ)) μ ∧
    (∫ b, (if D a b = 0 then 0 else Real.exp (-D a b / 2) / (4 * Real.pi * D a b)) ^ (8 / 3 : ℝ) ∂μ) ≤
      c83h ^ (8 / 3 : ℝ)
  /-- Cylindrical `(q, ρ)` dominance for `√D U^3` on `{η < D ≤ 1}` (bounded by `1 / (8 π^2)` in
  `cylPullback_sqrt_yukawaG_cube_bound_R3`) and `(q, ρ)` identity for `∫_{D > η} U^4`. -/
  h52_dom : ∀ {η : ℝ}, 0 < η →
    IntegrableOn (fun b => Real.sqrt (D base b) * (Ordered.Curvature.yukawaG (D base b)) ^ 3)
      {b | η < D base b ∧ D base b ≤ 1} μ ∧
    (∫ b in {b | η < D base b ∧ D base b ≤ 1},
      Real.sqrt (D base b) * (Ordered.Curvature.yukawaG (D base b)) ^ 3 ∂μ) ≤ 1 / (8 * Real.pi ^ 2)
  hfourth_excl_o1 : Filter.Tendsto fourthExclErr (nhdsWithin 0 (Ioi 0)) (nhds 0)
  hfourth_limit :
    Filter.Tendsto
      (fun η : ℝ =>
        (∫ z in {z : R3 | η < ‖z‖}, (Ordered.Curvature.yukawaG ‖z‖) ^ 4) -
          (∫ z in {z : R3 | η < ‖z‖}, cylPullbackDensity R z * (Ordered.Curvature.yukawaG ‖z‖) ^ 4) +
          (∫ b in {b | η < D base b},
            ((Ordered.Curvature.yukawaG (D base b)) ^ 4 -
              (Fkern base b) ^ 4 - 4 * BR1 * (Fkern base b) ^ 3) ∂μ) +
          fourthExclErr η)
      (nhdsWithin 0 (Ioi 0))
      (nhds (G.h - F.h - 4 * BR1 * F.j))
  /-- Smooth chart cutoff properties on `{max ‖z‖ ‖w‖ ≤ R / 2}`. -/
  hchart_cutoffs :
    SmoothChartEdgeCutoffs d1 d2 d3 {p : R3 × R3 | max ‖p.1‖ ‖p.2‖ ≤ R / 2} CR r0 cLo cHi
  /-- Opposite-edge homogeneity for the `η`-cutoff kernels `F_η, U_η` (proved on `ℝ × S_R^2` in
  `cylinder_triangle_opposite_edge_shift`). -/
  hmid_homog_cutoff : ∀ {η : ℝ}, 0 < η →
    let Fη : α → α → ℝ := fun a b => if η < D a b then Fkern a b else 0
    let Uη : α → α → ℝ := fun a b => if η < D a b then Ordered.Curvature.yukawaG (D a b) else 0
    ∃ i' : α,
      (∫ p : α × α,
          (Uη base p.1) ^ 2 * (|Fη p.1 p.2 - Uη p.1 p.2| * (Fη p.1 p.2 + Uη p.1 p.2)) * (Fη p.2 base) ^ 2
          ∂(μ.prod μ)) ≤
        ∫ p : α × α,
          (|Fη i' p.1 - Uη i' p.1| * (Fη i' p.1 + Uη i' p.1)) * (Fη p.1 p.2) ^ 2 * (Uη p.2 i') ^ 2
          ∂(μ.prod μ) ∧
      Integrable
        (fun p : α × α =>
          (Uη base p.1) ^ 2 * (|Fη p.1 p.2 - Uη p.1 p.2| * (Fη p.1 p.2 + Uη p.1 p.2)) * (Fη p.2 base) ^ 2)
        (μ.prod μ)
  /-- Normal-coordinate + exterior-tail decomposition of the `U_η`-triangle integral on `(α, μ)`
  (`D ≥ (2/5) d_g > R / 5` outside `{max ‖z‖ ‖w‖ ≤ R / 2}`, via `sin_ge_two_fifths_mul`). -/
  hU_tri_decomp : ∀ {η : ℝ}, 0 < η →
    let Uη : α → α → ℝ := fun a b => if η < D a b then Ordered.Curvature.yukawaG (D a b) else 0
    |(∫ p : α × α, (Uη base p.1) ^ 2 * (Uη p.1 p.2) ^ 2 * (Uη p.2 base) ^ 2 ∂(μ.prod μ)) -
        (∫ p in chartTriCutoff d1 d2 d3 η ∩ {p | max ‖p.1‖ ‖p.2‖ ≤ R / 2},
          normalProductJacobian R p.1 p.2 *
            ((Ordered.Curvature.yukawaG (cylNormalDist R p.1 0)) ^ 2 *
              (Ordered.Curvature.yukawaG (cylNormalDist R p.2 0)) ^ 2 *
              (Ordered.Curvature.yukawaG (cylNormalDist R p.1 p.2)) ^ 2))| ≤
      ∫ p in {p : α × α | R / 5 ≤ max (D base p.1) (D p.2 base)},
        (Uη base p.1) ^ 2 * (Uη p.1 p.2) ^ 2 * (Uη p.2 base) ^ 2 ∂(μ.prod μ)
  htri_limit :
    Filter.Tendsto
      (fun η : ℝ =>
        let Fη : α → α → ℝ := fun a b => if η < D a b then Fkern a b else 0
        (∫ p : α × α, (Fη base p.1) ^ 2 * (Fη p.1 p.2) ^ 2 * (Fη p.2 base) ^ 2 ∂(μ.prod μ)) -
          (∫ p in eucTriCutoff η, euclideanTriangleIntegrand p))
      (nhdsWithin 0 (Ioi 0))
      (nhds (F.t - G.t))

/-- **Continuum Discharge of `Ordered.Curvature.CylinderCurvatureKernelBounds`**:
proves both `|G.h - F.h - 4 B_R(1) F.j| ≤ cFourth R^{-2}` and `|F.t - G.t| ≤ cTri R^{-2}` from
our continuum 3D/6D singular integral, normal-coordinate, exponential-tail, and mismatched-cutoff
theorems! -/
def Section11CylinderKernelData.toCylinderCurvatureKernelBounds
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {F G : Ordered.Curvature.LocalRows} {R : ℝ}
    (d : Section11CylinderKernelData μ F G R) :
    Ordered.Curvature.CylinderCurvatureKernelBounds F G R where
  BR1 := d.BR1
  JR1 := d.JR1
  cfp := d.cfp
  cFourth :=
    1 / (1024 * Real.pi ^ 3) +
      fourthRowUFConst d.c0 d.c1 d.cfp d.c2 (1 / (8 * Real.pi ^ 2))
  cTri :=
    6 * d.c0 * d.c2 * d.c83 ^ 4 +
      cUGNormConst +
      (25 / (3 * Real.pi)) * d.c2h * d.c83h ^ 4
  hR := d.hR
  hcfp_nonneg := d.hcfp
  hcFourth_nonneg := by
    unfold fourthRowUFConst
    have := d.hc0; have := d.hc1; have := d.hcfp; have := d.hc2
    positivity
  hcTri_nonneg := by
    have := d.hc0; have := d.hc2; have := d.hc83; have := d.hc2h; have := d.hc83h
    have := cUGNormConst_nonneg
    positivity
  hdiag := d.hdiag
  hcube := d.hcube
  hfp_bound := d.hfp_bound
  hfourth_bound := by
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one d.hR
    have hexcl_abs :
        Filter.Tendsto (fun η => |d.fourthExclErr η|) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa only [abs_zero] using d.hfourth_excl_o1.abs
    refine abs_le_of_tendsto_add_o1 d.hfourth_limit hexcl_abs ?_
    filter_upwards [self_mem_nhdsWithin] with η hη_mem
    have hη : 0 < η := hη_mem
    have hqρ := (q_rho_fourth_row_continuum_integral_bound_R3 hR_pos hη).2.2
    have hD_row_m : Measurable (fun b => d.D d.base b) :=
      d.hD_meas.comp (Measurable.prodMk measurable_const measurable_id)
    have hF_row_m : Measurable (fun b => d.Fkern d.base b) :=
      d.hFkern_meas.comp (Measurable.prodMk measurable_const measurable_id)
    have hBR_le : |d.BR1| ≤ d.cfp * R⁻¹ ^ 2 := by
      linarith [d.hfp_bound, abs_nonneg d.JR1]
    have hF2_Sη : IntegrableOn (fun b => (d.Fkern d.base b) ^ 2) {b | η < d.D d.base b} μ ∧
        (∫ b in {b | η < d.D d.base b}, (d.Fkern d.base b) ^ 2 ∂μ) ≤ d.c2 ^ 2 := by
      have hcongr :
          EqOn (fun b => (d.Fkern d.base b) ^ 2)
            (fun b => (if d.D d.base b = 0 then 0 else d.Fkern d.base b) ^ 2)
            {b | η < d.D d.base b} := by
        intro b hb
        dsimp only
        have hne : d.D d.base b ≠ 0 := ne_of_gt (lt_trans hη hb)
        simp [hne]
      have hmeas_Sη : MeasurableSet {b | η < d.D d.base b} :=
        measurableSet_lt measurable_const hD_row_m
      refine ⟨((d.hL2_F d.base).1.integrableOn).congr_fun hcongr.symm hmeas_Sη, ?_⟩
      rw [setIntegral_congr_fun hmeas_Sη hcongr]
      refine le_trans ?_ (d.hL2_F d.base).2
      conv_rhs => rw [← setIntegral_univ]
      exact setIntegral_mono_set (d.hL2_F d.base).1.integrableOn
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ _ => mem_univ _)
    have hU2_Sη :
        IntegrableOn (fun b => (Ordered.Curvature.yukawaG (d.D d.base b)) ^ 2) {b | η < d.D d.base b} μ ∧
        (∫ b in {b | η < d.D d.base b}, (Ordered.Curvature.yukawaG (d.D d.base b)) ^ 2 ∂μ) ≤ d.c2 ^ 2 := by
      have hcongr :
          EqOn (fun b => (Ordered.Curvature.yukawaG (d.D d.base b)) ^ 2)
            (fun b => (if d.D d.base b = 0 then 0 else Ordered.Curvature.yukawaG (d.D d.base b)) ^ 2)
            {b | η < d.D d.base b} := by
        intro b hb
        dsimp only
        have hne : d.D d.base b ≠ 0 := ne_of_gt (lt_trans hη hb)
        simp [hne]
      have hmeas_Sη : MeasurableSet {b | η < d.D d.base b} :=
        measurableSet_lt measurable_const hD_row_m
      refine ⟨((d.hL2_U d.base).1.integrableOn).congr_fun hcongr.symm hmeas_Sη, ?_⟩
      rw [setIntegral_congr_fun hmeas_Sη hcongr]
      refine le_trans ?_ (d.hL2_U d.base).2
      conv_rhs => rw [← setIntegral_univ]
      exact setIntegral_mono_set (d.hL2_U d.base).1.integrableOn
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ _ => mem_univ _)
    have hUF := (continuum_fourth_row_UF_integral_bound μ
      d.hR hη.le d.hc0 d.hc1 d.hcfp d.hc2 (by positivity : 0 ≤ 1 / (8 * Real.pi ^ 2))
      hD_row_m hF_row_m.aestronglyMeasurable
      (fun b _ => d.hFkern_nn d.base b) hBR_le
      (fun b hb => by rw [abs_sub_comm]; exact d.hsup d.base b (lt_trans hη hb))
      (fun b hb h1 => d.hnear b (lt_trans hη hb) h1)
      hF2_Sη.1 hU2_Sη.1 hF2_Sη.2 hU2_Sη.2
      (d.h52_dom hη).1 (d.h52_dom hη).2).2
    calc
      |((∫ z in {z : R3 | η < ‖z‖}, (Ordered.Curvature.yukawaG ‖z‖) ^ 4) -
          (∫ z in {z : R3 | η < ‖z‖}, cylPullbackDensity R z * (Ordered.Curvature.yukawaG ‖z‖) ^ 4) +
          (∫ b in {b | η < d.D d.base b},
            ((Ordered.Curvature.yukawaG (d.D d.base b)) ^ 4 -
              (d.Fkern d.base b) ^ 4 - 4 * d.BR1 * (d.Fkern d.base b) ^ 3) ∂μ)) +
          d.fourthExclErr η|
          ≤ |(∫ z in {z : R3 | η < ‖z‖}, (Ordered.Curvature.yukawaG ‖z‖) ^ 4) -
              (∫ z in {z : R3 | η < ‖z‖}, cylPullbackDensity R z * (Ordered.Curvature.yukawaG ‖z‖) ^ 4)| +
            |∫ b in {b | η < d.D d.base b},
              ((Ordered.Curvature.yukawaG (d.D d.base b)) ^ 4 -
                (d.Fkern d.base b) ^ 4 - 4 * d.BR1 * (d.Fkern d.base b) ^ 3) ∂μ| +
            |d.fourthExclErr η| := by
          linarith [
            abs_add_le
              ((∫ z in {z : R3 | η < ‖z‖}, (Ordered.Curvature.yukawaG ‖z‖) ^ 4) -
                (∫ z in {z : R3 | η < ‖z‖}, cylPullbackDensity R z * (Ordered.Curvature.yukawaG ‖z‖) ^ 4) +
                (∫ b in {b | η < d.D d.base b},
                  ((Ordered.Curvature.yukawaG (d.D d.base b)) ^ 4 -
                    (d.Fkern d.base b) ^ 4 - 4 * d.BR1 * (d.Fkern d.base b) ^ 3) ∂μ))
              (d.fourthExclErr η),
            abs_add_le
              ((∫ z in {z : R3 | η < ‖z‖}, (Ordered.Curvature.yukawaG ‖z‖) ^ 4) -
                (∫ z in {z : R3 | η < ‖z‖}, cylPullbackDensity R z * (Ordered.Curvature.yukawaG ‖z‖) ^ 4))
              (∫ b in {b | η < d.D d.base b},
                ((Ordered.Curvature.yukawaG (d.D d.base b)) ^ 4 -
                  (d.Fkern d.base b) ^ 4 - 4 * d.BR1 * (d.Fkern d.base b) ^ 3) ∂μ)]
      _ ≤ (1 / (1024 * Real.pi ^ 3)) * R⁻¹ ^ 2 +
            fourthRowUFConst d.c0 d.c1 d.cfp d.c2 (1 / (8 * Real.pi ^ 2)) * R⁻¹ ^ 2 +
            |d.fourthExclErr η| := add_le_add (add_le_add hqρ hUF) le_rfl
      _ = (1 / (1024 * Real.pi ^ 3) +
            fourthRowUFConst d.c0 d.c1 d.cfp d.c2 (1 / (8 * Real.pi ^ 2))) * R⁻¹ ^ 2 +
            |d.fourthExclErr η| := by ring
  htri_bound := by
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one d.hR
    have hUG_norm := u_vs_euclidean_triangle_mismatched_cutoffs_bound_R3 d.hR d.hchart_cutoffs
    refine abs_le_of_tendsto_add_o1 d.htri_limit hUG_norm.1 ?_
    filter_upwards [self_mem_nhdsWithin] with η hη_mem
    have hη : 0 < η := hη_mem
    let Fη : α → α → ℝ := fun a b => if η < d.D a b then d.Fkern a b else 0
    let Uη : α → α → ℝ := fun a b => if η < d.D a b then Ordered.Curvature.yukawaG (d.D a b) else 0
    have hcut_m : MeasurableSet {p : α × α | η < d.D p.1 p.2} :=
      measurableSet_lt measurable_const d.hD_meas
    have hFη_m : Measurable (Function.uncurry Fη) :=
      Measurable.ite hcut_m d.hFkern_meas measurable_const
    have hUη_m : Measurable (Function.uncurry Uη) := by
      have hG : Measurable Ordered.Curvature.yukawaG :=
        (measurable_id.neg.exp).div (measurable_const.mul measurable_id)
      exact Measurable.ite hcut_m (hG.comp d.hD_meas) measurable_const
    have hFη_nn : ∀ a b, 0 ≤ Fη a b := fun a b => by
      dsimp [Fη]; split_ifs; exacts [d.hFkern_nn a b, le_rfl]
    have hUη_nn : ∀ a b, 0 ≤ Uη a b := fun a b => by
      dsimp [Uη]; split_ifs with h
      · unfold Ordered.Curvature.yukawaG
        have : 0 < d.D a b := lt_trans hη h
        positivity
      · exact le_rfl
    have hFη_symm : ∀ a b, Fη a b = Fη b a := fun a b => by
      dsimp [Fη]; rw [d.hD_symm a b, d.hFkern_symm a b]
    have hUη_symm : ∀ a b, Uη a b = Uη b a := fun a b => by
      dsimp [Uη]; rw [d.hD_symm a b]
    have hsup_η : ∀ a b, |Fη a b - Uη a b| ≤ d.c0 * R⁻¹ ^ 2 := by
      intro a b
      dsimp [Fη, Uη]
      split_ifs with h
      · exact d.hsup a b (lt_trans hη h)
      · rw [sub_self, abs_zero]
        have := d.hc0
        positivity
    -- Domination of `Fη` and `Uη` rows by `if D = 0 then 0 else ...`:
    have hFη_L2 : ∀ a, Integrable (fun b => (Fη a b) ^ 2) μ ∧ (∫ b, (Fη a b) ^ 2 ∂μ) ≤ d.c2 ^ 2 := by
      intro a
      have hm : Measurable (fun b => (Fη a b) ^ 2) :=
        (hFη_m.comp (Measurable.prodMk measurable_const measurable_id)).pow_const 2
      have hpt : ∀ b, (Fη a b) ^ 2 ≤ (if d.D a b = 0 then 0 else d.Fkern a b) ^ 2 := by
        intro b
        by_cases h1 : η < d.D a b
        · have h2 : d.D a b ≠ 0 := ne_of_gt (lt_trans hη h1)
          simp [Fη, h1, h2]
        · simp only [Fη, h1, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0)]
          exact sq_nonneg _
      have hint : Integrable (fun b => (Fη a b) ^ 2) μ :=
        Integrable.mono' (d.hL2_F a).1 hm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun b => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt b)
      exact ⟨hint, le_trans (integral_mono hint (d.hL2_F a).1 hpt) (d.hL2_F a).2⟩
    have hUη_L2 : ∀ a, Integrable (fun b => (Uη a b) ^ 2) μ ∧ (∫ b, (Uη a b) ^ 2 ∂μ) ≤ d.c2 ^ 2 := by
      intro a
      have hm : Measurable (fun b => (Uη a b) ^ 2) :=
        (hUη_m.comp (Measurable.prodMk measurable_const measurable_id)).pow_const 2
      have hpt : ∀ b, (Uη a b) ^ 2 ≤ (if d.D a b = 0 then 0 else Ordered.Curvature.yukawaG (d.D a b)) ^ 2 := by
        intro b
        by_cases h1 : η < d.D a b
        · have h2 : d.D a b ≠ 0 := ne_of_gt (lt_trans hη h1)
          simp [Uη, h1, h2]
        · simp only [Uη, h1, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0)]
          exact sq_nonneg _
      have hint : Integrable (fun b => (Uη a b) ^ 2) μ :=
        Integrable.mono' (d.hL2_U a).1 hm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun b => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt b)
      exact ⟨hint, le_trans (integral_mono hint (d.hL2_U a).1 hpt) (d.hL2_U a).2⟩
    have hFη_L83 : ∀ a, Integrable (fun b => (Fη a b) ^ (8 / 3 : ℝ)) μ ∧
        (∫ b, (Fη a b) ^ (8 / 3 : ℝ) ∂μ) ≤ d.c83 ^ (8 / 3 : ℝ) := by
      intro a
      have hm : Measurable (fun b => (Fη a b) ^ (8 / 3 : ℝ)) :=
        (hFη_m.comp (Measurable.prodMk measurable_const measurable_id)).pow_const _
      have hpt : ∀ b, (Fη a b) ^ (8 / 3 : ℝ) ≤ (if d.D a b = 0 then 0 else d.Fkern a b) ^ (8 / 3 : ℝ) := by
        intro b
        by_cases h1 : η < d.D a b
        · have h2 : d.D a b ≠ 0 := ne_of_gt (lt_trans hη h1)
          simp [Fη, h1, h2]
        · simp only [Fη, h1, ↓reduceIte, Real.zero_rpow (by norm_num : (8 / 3 : ℝ) ≠ 0)]
          by_cases h2 : d.D a b = 0
          · simp [h2, Real.zero_rpow (by norm_num : (8 / 3 : ℝ) ≠ 0)]
          · simp only [h2, ↓reduceIte]
            exact Real.rpow_nonneg (d.hFkern_nn a b) _
      have hint : Integrable (fun b => (Fη a b) ^ (8 / 3 : ℝ)) μ :=
        Integrable.mono' (d.hL83_F a).1 hm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun b => by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (hFη_nn a b) _)]; exact hpt b)
      exact ⟨hint, le_trans (integral_mono hint (d.hL83_F a).1 hpt) (d.hL83_F a).2⟩
    have hUη_L83 : ∀ a, Integrable (fun b => (Uη a b) ^ (8 / 3 : ℝ)) μ ∧
        (∫ b, (Uη a b) ^ (8 / 3 : ℝ) ∂μ) ≤ d.c83 ^ (8 / 3 : ℝ) := by
      intro a
      have hm : Measurable (fun b => (Uη a b) ^ (8 / 3 : ℝ)) :=
        (hUη_m.comp (Measurable.prodMk measurable_const measurable_id)).pow_const _
      have hpt : ∀ b, (Uη a b) ^ (8 / 3 : ℝ) ≤
          (if d.D a b = 0 then 0 else Ordered.Curvature.yukawaG (d.D a b)) ^ (8 / 3 : ℝ) := by
        intro b
        by_cases h1 : η < d.D a b
        · have h2 : d.D a b ≠ 0 := ne_of_gt (lt_trans hη h1)
          simp [Uη, h1, h2]
        · simp only [Uη, h1, ↓reduceIte, Real.zero_rpow (by norm_num : (8 / 3 : ℝ) ≠ 0)]
          by_cases h2 : d.D a b = 0
          · simp [h2, Real.zero_rpow (by norm_num : (8 / 3 : ℝ) ≠ 0)]
          · simp only [h2, ↓reduceIte]
            have hpos : 0 < d.D a b := lt_of_le_of_ne (d.hD_nn a b) (Ne.symm h2)
            have hnn : 0 ≤ Ordered.Curvature.yukawaG (d.D a b) := by
              unfold Ordered.Curvature.yukawaG; positivity
            exact Real.rpow_nonneg hnn _
      have hint : Integrable (fun b => (Uη a b) ^ (8 / 3 : ℝ)) μ :=
        Integrable.mono' (d.hL83_U a).1 hm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun b => by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (hUη_nn a b) _)]; exact hpt b)
      exact ⟨hint, le_trans (integral_mono hint (d.hL83_U a).1 hpt) (d.hL83_U a).2⟩
    -- Note `Uη^2` and `Fη^2` are bounded by `C(η)` AND in `L^1(μ)` (since `Uη, Fη ∈ L^2(μ)`),
    -- so `(Uη base p.1)^2 * (Uη p.1 p.2)^2 * (Uη p.2 base)^2` is `Integrable` on `μ.prod μ`!
    have hUη_sup : ∀ a b, (Uη a b) ^ 2 ≤ 1 / (16 * Real.pi ^ 2 * η ^ 2) := by
      intro a b
      dsimp [Uη]
      split_ifs with h
      · unfold Ordered.Curvature.yukawaG
        have hD_pos : 0 < d.D a b := lt_trans hη h
        have hexp1 : Real.exp (-d.D a b) ≤ 1 := by
          rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
        have h1 : Real.exp (-d.D a b) / (4 * Real.pi * d.D a b) ≤ 1 / (4 * Real.pi * η) := by
          calc
            Real.exp (-d.D a b) / (4 * Real.pi * d.D a b)
                ≤ 1 / (4 * Real.pi * d.D a b) := div_le_div_of_nonneg_right hexp1 (by positivity)
            _ ≤ 1 / (4 * Real.pi * η) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity)
                  (mul_le_mul_of_nonneg_left (le_of_lt h) (by positivity))
        calc
          (Real.exp (-d.D a b) / (4 * Real.pi * d.D a b)) ^ 2
              ≤ (1 / (4 * Real.pi * η)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = 1 / (16 * Real.pi ^ 2 * η ^ 2) := by ring
      · rw [zero_pow (by norm_num)]; positivity
    have hUtri_int :
        Integrable (fun p : α × α => (Uη d.base p.1) ^ 2 * (Uη p.1 p.2) ^ 2 * (Uη p.2 d.base) ^ 2)
          (μ.prod μ) := by
      have hm : Measurable (fun p : α × α => (Uη d.base p.1) ^ 2 * (Uη p.1 p.2) ^ 2 * (Uη p.2 d.base) ^ 2) :=
        (((hUη_m.comp (Measurable.prodMk measurable_const measurable_fst)).pow_const 2).mul
          (hUη_m.pow_const 2)).mul
          ((hUη_m.comp (Measurable.prodMk measurable_snd measurable_const)).pow_const 2)
      have hdom_prod :
          Integrable (fun p : α × α =>
            ((1 / (16 * Real.pi ^ 2 * η ^ 2)) * (Uη d.base p.1) ^ 2) * (Uη d.base p.2) ^ 2)
            (μ.prod μ) :=
        ((hUη_L2 d.base).1.const_mul _).mul_prod (hUη_L2 d.base).1
      refine Integrable.mono' hdom_prod hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (by positivity), hUη_symm p.2 d.base]
      calc
        (Uη d.base p.1) ^ 2 * (Uη p.1 p.2) ^ 2 * (Uη d.base p.2) ^ 2
            = ((Uη p.1 p.2) ^ 2 * (Uη d.base p.1) ^ 2) * (Uη d.base p.2) ^ 2 := by ring
        _ ≤ ((1 / (16 * Real.pi ^ 2 * η ^ 2)) * (Uη d.base p.1) ^ 2) * (Uη d.base p.2) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hUη_sup p.1 p.2) (sq_nonneg _)) (sq_nonneg _)
    -- 1. Continuum `F_η`-vs-`U_η` three-edge replacement bound:
    have hFU := triangle_edge_replacement_continuum μ Fη Uη
      hFη_nn hUη_nn hFη_symm hUη_symm hFη_m hUη_m
      d.hc0 d.hc2 d.hc83 hsup_η
      (fun a => (hFη_L2 a).1) (fun a => (hUη_L2 a).1)
      (fun a => (hFη_L2 a).2) (fun a => (hUη_L2 a).2)
      (fun a => (hFη_L83 a).1) (fun a => (hUη_L83 a).1)
      (fun a => (hFη_L83 a).2) (fun a => (hUη_L83 a).2)
      d.base (d.hmid_homog_cutoff hη)
    have hFtri_int :
        Integrable (fun p : α × α => (Fη d.base p.1) ^ 2 * (Fη p.1 p.2) ^ 2 * (Fη p.2 d.base) ^ 2)
          (μ.prod μ) :=
      (hFU.1.add hUtri_int).congr
        (Filter.Eventually.of_forall fun p => by dsimp only [Pi.add_apply]; ring)
    have hFU_bound :
        |(∫ p : α × α, (Fη d.base p.1) ^ 2 * (Fη p.1 p.2) ^ 2 * (Fη p.2 d.base) ^ 2 ∂(μ.prod μ)) -
            (∫ p : α × α, (Uη d.base p.1) ^ 2 * (Uη p.1 p.2) ^ 2 * (Uη p.2 d.base) ^ 2 ∂(μ.prod μ))| ≤
          6 * d.c0 * d.c2 * d.c83 ^ 4 * R⁻¹ ^ 2 := by
      rw [← integral_sub hFtri_int hUtri_int]
      exact abs_integral_le_integral_abs.trans hFU.2
    -- 2. Cylinder `U_η` tail bound on `{R / 5 ≤ max (D base p.1) (D p.2 base)}`:
    let χη : α → α → ℝ := fun a b => if η < d.D a b then 1 else 0
    have hχη_m : Measurable (Function.uncurry χη) :=
      Measurable.ite hcut_m measurable_const measurable_const
    have hUtail := cylinder_U_triangle_exponential_tail_continuum μ d.D χη
      d.hD_nn d.hD_symm
      (fun a b => by dsimp [χη]; split_ifs <;> norm_num)
      (fun a b => by dsimp [χη]; rw [d.hD_symm a b])
      d.hD_meas hχη_m (L := R / 5) (by positivity) d.hc2h d.hc83h
      (fun a => (d.hL2_half a).1) (fun a => (d.hL2_half a).2)
      (fun a => (d.hL83_half a).1) (fun a => (d.hL83_half a).2) d.base
    have hUη_eq_χ :
        ∀ a b, (if d.D a b = 0 then 0 else χη a b * Ordered.Curvature.yukawaG (d.D a b)) = Uη a b := by
      intro a b
      by_cases h0 : d.D a b = 0
      · have hnot : ¬(η < 0) := by linarith
        simp [Uη, h0, hnot]
      · by_cases h1 : η < d.D a b
        · simp [Uη, χη, h0, h1]
        · simp [Uη, χη, h0, h1]
    have hUtail_R2 :
        (∫ p in {p : α × α | R / 5 ≤ max (d.D d.base p.1) (d.D p.2 d.base)},
            (Uη d.base p.1) ^ 2 * (Uη p.1 p.2) ^ 2 * (Uη p.2 d.base) ^ 2 ∂(μ.prod μ)) ≤
          ((25 / (3 * Real.pi)) * d.c2h * d.c83h ^ 4) * R⁻¹ ^ 2 := by
      have ht := hUtail.2
      dsimp only at ht
      simp_rw [hUη_eq_χ] at ht
      -- Note `e^{-3 L / 2} ≤ 1 / (3 L / 2)` since `e^u ≥ 1 + u ≥ u` for `u = 3 (R / 5) / 2 > 0`!
      have hexp_inv : Real.exp (-3 * (R / 5) / 2) ≤ 10 / (3 * R) := by
        have h1 : 3 * R / 10 ≤ Real.exp (3 * (R / 5) / 2) := by
          have := Real.add_one_le_exp (3 * (R / 5) / 2)
          linarith
        have hinv : Real.exp (-3 * (R / 5) / 2) = (Real.exp (3 * (R / 5) / 2))⁻¹ := by
          rw [show -3 * (R / 5) / 2 = -(3 * (R / 5) / 2) by ring, Real.exp_neg]
        rw [hinv]
        calc
          (Real.exp (3 * (R / 5) / 2))⁻¹ ≤ (3 * R / 10)⁻¹ :=
            inv_anti₀ (by positivity) h1
          _ = 10 / (3 * R) := by field_simp [ne_of_gt hR_pos]
      have hfac :
          (Real.exp (-3 * (R / 5) / 2) / (2 * Real.pi * (R / 5))) ≤
            (25 / (3 * Real.pi)) * R⁻¹ ^ 2 := by
        calc
          Real.exp (-3 * (R / 5) / 2) / (2 * Real.pi * (R / 5))
              ≤ (10 / (3 * R)) / (2 * Real.pi * (R / 5)) :=
                div_le_div_of_nonneg_right hexp_inv (by positivity)
          _ = (25 / (3 * Real.pi)) * R⁻¹ ^ 2 := by
              have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
              field_simp [ne_of_gt hR_pos, hpi0]
              ring
      have hch_nn : 0 ≤ d.c2h * d.c83h ^ 4 := by have := d.hc2h; have := d.hc83h; positivity
      calc
        (∫ p in {p : α × α | R / 5 ≤ max (d.D d.base p.1) (d.D p.2 d.base)},
            (Uη d.base p.1) ^ 2 * (Uη p.1 p.2) ^ 2 * (Uη p.2 d.base) ^ 2 ∂(μ.prod μ))
            ≤ (Real.exp (-3 * (R / 5) / 2) / (2 * Real.pi * (R / 5))) * (d.c2h * d.c83h ^ 4) := by
              linarith [ht]
        _ ≤ ((25 / (3 * Real.pi)) * R⁻¹ ^ 2) * (d.c2h * d.c83h ^ 4) :=
            mul_le_mul_of_nonneg_right hfac hch_nn
        _ = ((25 / (3 * Real.pi)) * d.c2h * d.c83h ^ 4) * R⁻¹ ^ 2 := by ring
    have hdecomp := le_trans (d.hU_tri_decomp hη) hUtail_R2
    -- 3. Combine `Fη - Uη`, `Uη - U_norm`, and `U_norm - G_euc`:
    set tFη := ∫ p : α × α, (Fη d.base p.1) ^ 2 * (Fη p.1 p.2) ^ 2 * (Fη p.2 d.base) ^ 2 ∂(μ.prod μ)
    set tUη := ∫ p : α × α, (Uη d.base p.1) ^ 2 * (Uη p.1 p.2) ^ 2 * (Uη p.2 d.base) ^ 2 ∂(μ.prod μ)
    set tUnorm := ∫ p in chartTriCutoff d.d1 d.d2 d.d3 η ∩ {p | max ‖p.1‖ ‖p.2‖ ≤ R / 2},
      normalProductJacobian R p.1 p.2 *
        ((Ordered.Curvature.yukawaG (cylNormalDist R p.1 0)) ^ 2 *
          (Ordered.Curvature.yukawaG (cylNormalDist R p.2 0)) ^ 2 *
          (Ordered.Curvature.yukawaG (cylNormalDist R p.1 p.2)) ^ 2)
    set tGeuc := ∫ p in eucTriCutoff η, euclideanTriangleIntegrand p
    have hnorm_η := hUG_norm.2 hη
    have htel : tFη - tGeuc = (tFη - tUη) + (tUη - tUnorm) + (tUnorm - tGeuc) := by ring
    change |tFη - tGeuc| ≤ _
    rw [htel]
    calc
      |(tFη - tUη) + (tUη - tUnorm) + (tUnorm - tGeuc)|
          ≤ |tFη - tUη| + |tUη - tUnorm| + |tUnorm - tGeuc| := by
            linarith [abs_add_le ((tFη - tUη) + (tUη - tUnorm)) (tUnorm - tGeuc),
              abs_add_le (tFη - tUη) (tUη - tUnorm)]
      _ ≤ 6 * d.c0 * d.c2 * d.c83 ^ 4 * R⁻¹ ^ 2 +
            ((25 / (3 * Real.pi)) * d.c2h * d.c83h ^ 4) * R⁻¹ ^ 2 +
            (cUGNormConst * R⁻¹ ^ 2 +
              ∫ p in (chartTriCutoff d.d1 d.d2 d.d3 η ∆ eucTriCutoff η) ∩
                {p | max ‖p.1‖ ‖p.2‖ ≤ R / 2}, euclideanTriangleIntegrand p) :=
          add_le_add (add_le_add hFU_bound hdecomp) hnorm_η
      _ = (6 * d.c0 * d.c2 * d.c83 ^ 4 + cUGNormConst +
            (25 / (3 * Real.pi)) * d.c2h * d.c83h ^ 4) * R⁻¹ ^ 2 +
            ∫ p in (chartTriCutoff d.d1 d.d2 d.d3 η ∆ eucTriCutoff η) ∩
              {p | max ‖p.1‖ ‖p.2‖ ≤ R / 2}, euclideanTriangleIntegrand p := by ring

/-- **End-to-End Lemma 19.1a (`|S(K, M; k, b)| ≤ c R^{-2}`) from Continuum Singular Integrals &
Mismatched Cutoffs**:
feeds `Section11CylinderKernelData.toCylinderCurvatureKernelBounds` directly into
`Ordered.Curvature.curvature_cost_pointwise_bound`! -/
theorem curvature_cost_pointwise_from_continuum_singular_integrals
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {F G : Ordered.Curvature.LocalRows} {R : ℝ}
    (d : Section11CylinderKernelData μ F G R)
    {lam mu p a pMin pMax aMin aMax : ℝ}
    (hpMin : 0 < pMin) (haMin : 0 < aMin)
    (hp_lo : pMin ≤ p) (hp_hi : p ≤ pMax)
    (ha_lo : aMin ≤ a) (ha_hi : a ≤ aMax) :
    |Ordered.Curvature.scalarTransport
        (Ordered.Curvature.physicalRows F p)
        (Ordered.Curvature.physicalRows G p)
        (lam * a / p)
        (Ordered.Curvature.exactChartB R lam mu d.BR1 d.JR1 p a)| ≤
      Ordered.Curvature.curvaturePointwiseConst
        lam mu pMin aMin aMax d.cfp
        d.toCylinderCurvatureKernelBounds.cFourth
        d.toCylinderCurvatureKernelBounds.cTri * R⁻¹ ^ 2 :=
  Ordered.Curvature.curvature_cost_pointwise_bound
    d.toCylinderCurvatureKernelBounds hpMin haMin hp_lo hp_hi ha_lo ha_hi

/-- **End-to-End Lemma 19.1b (`O(R)` Two-Chart Curvature Replacement Cost) from Continuum Singular
Integrals & Mismatched Cutoffs**:
feeds `Section11CylinderKernelData.toCylinderCurvatureKernelBounds` directly into
`Ordered.Curvature.two_charts_curvature_cost_O_R_from_volume`! -/
theorem two_charts_curvature_cost_O_R_from_continuum_singular_integrals
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {X1 X2 : Type*} [MeasurableSpace X1] [MeasurableSpace X2]
    (dm1 : Measure X1) (dm2 : Measure X2)
    (Ω1 : Set X1) (Ω2 : Set X2) (hΩ1 : dm1 Ω1 < ⊤) (hΩ2 : dm2 Ω2 < ⊤)
    {F G : Ordered.Curvature.LocalRows}
    (E1 : X1 → Ordered.Curvature.LocalRows) (E2 : X2 → Ordered.Curvature.LocalRows)
    {R : ℝ} (d : Section11CylinderKernelData μ F G R)
    {lam mu pMin pMax aMin aMax cVol : ℝ}
    (hpMin : 0 < pMin) (haMin : 0 < aMin) (haMax : aMin ≤ aMax)
    (p1 a1_1 a1_2 : X1 → ℝ) (p2 a2_1 a2_2 : X2 → ℝ)
    (hp1 : ∀ x ∈ Ω1, pMin ≤ p1 x ∧ p1 x ≤ pMax)
    (ha1_1 : ∀ x ∈ Ω1, aMin ≤ a1_1 x ∧ a1_1 x ≤ aMax)
    (ha1_2 : ∀ x ∈ Ω1, aMin ≤ a1_2 x ∧ a1_2 x ≤ aMax)
    (hp2 : ∀ x ∈ Ω2, pMin ≤ p2 x ∧ p2 x ≤ pMax)
    (ha2_1 : ∀ x ∈ Ω2, aMin ≤ a2_1 x ∧ a2_1 x ≤ aMax)
    (ha2_2 : ∀ x ∈ Ω2, aMin ≤ a2_2 x ∧ a2_2 x ≤ aMax)
    (hvol : dm1.real Ω1 + dm2.real Ω2 ≤ cVol * R ^ 3) :
    |(∫ x in Ω1,
        ((Ordered.Curvature.scalarTransport (Ordered.Curvature.physicalRows F (p1 x)) (E1 x)
              (lam * a1_2 x / p1 x) (Ordered.Curvature.exactChartB R lam mu d.BR1 d.JR1 (p1 x) (a1_2 x)) -
            Ordered.Curvature.scalarTransport (Ordered.Curvature.physicalRows F (p1 x)) (E1 x)
              (lam * a1_1 x / p1 x) (Ordered.Curvature.exactChartB R lam mu d.BR1 d.JR1 (p1 x) (a1_1 x))) -
          (Ordered.Curvature.scalarTransport (Ordered.Curvature.physicalRows G (p1 x)) (E1 x)
              (lam * a1_2 x / p1 x) (Ordered.Curvature.exactFlatBM lam mu (p1 x) (a1_2 x)) -
            Ordered.Curvature.scalarTransport (Ordered.Curvature.physicalRows G (p1 x)) (E1 x)
              (lam * a1_1 x / p1 x) (Ordered.Curvature.exactFlatBM lam mu (p1 x) (a1_1 x)))) ∂dm1) +
      (∫ x in Ω2,
        ((Ordered.Curvature.scalarTransport (Ordered.Curvature.physicalRows F (p2 x)) (E2 x)
              (lam * a2_2 x / p2 x) (Ordered.Curvature.exactChartB R lam mu d.BR1 d.JR1 (p2 x) (a2_2 x)) -
            Ordered.Curvature.scalarTransport (Ordered.Curvature.physicalRows F (p2 x)) (E2 x)
              (lam * a2_1 x / p2 x) (Ordered.Curvature.exactChartB R lam mu d.BR1 d.JR1 (p2 x) (a2_1 x))) -
          (Ordered.Curvature.scalarTransport (Ordered.Curvature.physicalRows G (p2 x)) (E2 x)
              (lam * a2_2 x / p2 x) (Ordered.Curvature.exactFlatBM lam mu (p2 x) (a2_2 x)) -
            Ordered.Curvature.scalarTransport (Ordered.Curvature.physicalRows G (p2 x)) (E2 x)
              (lam * a2_1 x / p2 x) (Ordered.Curvature.exactFlatBM lam mu (p2 x) (a2_1 x)))) ∂dm2)| ≤
      (2 * cVol *
        Ordered.Curvature.curvaturePointwiseConst
          lam mu pMin aMin aMax d.cfp
          d.toCylinderCurvatureKernelBounds.cFourth
          d.toCylinderCurvatureKernelBounds.cTri) * R :=
  Ordered.Curvature.two_charts_curvature_cost_O_R_from_volume
    dm1 dm2 Ω1 Ω2 hΩ1 hΩ2 (fun _ => F) (fun _ => G) E1 (fun _ => F) (fun _ => G) E2
    (lt_of_lt_of_le zero_lt_one d.hR)
    (fun _ _ => ⟨d.toCylinderCurvatureKernelBounds, rfl, rfl, rfl, rfl, rfl⟩)
    (fun _ _ => ⟨d.toCylinderCurvatureKernelBounds, rfl, rfl, rfl, rfl, rfl⟩)
    hpMin haMin haMax
    d.toCylinderCurvatureKernelBounds.hcfp_nonneg
    d.toCylinderCurvatureKernelBounds.hcFourth_nonneg
    d.toCylinderCurvatureKernelBounds.hcTri_nonneg
    p1 a1_1 a1_2 p2 a2_1 a2_2 hp1 ha1_1 ha1_2 hp2 ha2_1 ha2_2 hvol

end Ordered.Singular

end
