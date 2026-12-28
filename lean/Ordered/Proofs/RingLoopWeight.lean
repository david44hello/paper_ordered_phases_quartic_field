-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopGlue
public import Ordered.Proofs.RingLoopWeightLoop

/-! Sections 22–23. The interacting loop on its two halves. The interaction
of the rising profile and of each constant profile is the sum of the line
interactions on the outward and on the reversed return half. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate Real
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude Pressure

variable {n : ℕ} {R b : ℝ} {P : Model n R b} {T : Transform P} {C : Couplings R}
  (Y : letI := rank_ne P.rings; C.Data T.S)

/-- The interacting loop in terms of the explicit weight of a half. -/
theorem loop_formula (hY : Sharp P Y) (Z : Oscillators P (1*b))
    {B : Coefficients (Labels n b)} {l A : ℝ} (hl : 0 < l) (hB : B.Bounded l A)
    {a : ℝ → ℝ} (ha : Follows P C a B) (h : 0 < b/2)
    {s : ℝ → ℝ} (hs : Continuous s) (hv : ∀ t ∈ Icc 0 (b/2), a t = Couplings.dilation R (s t) ∧ a (b-t) = a t)
    (hm : ∀ m, Measurable (fun x : Labels n b => P.M.contVariance m (P.data.x x.1)))
    {f g : Skeleton → ℝ≥0∞} {k q : OU.State × OU.State → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hf1 : ∀ y, f y ≤ 1) (hg1 : ∀ y, g y ≤ 1)
    (hk : Ends P (fun y => halfWeight Y s y * f y) k)
    (hq : Ends P (fun y => halfWeight Y s y * g y) q) :
    ENNReal.ofReal (freeProduct P.M.band b) *
      ∫⁻ z, ENNReal.ofReal (Real.exp (-(B.law P.labels (Z.sites one_pos) hm).V z)) *
        (f (outward Z z) * g (inward Z z)) ∂Z.μ =
      ∫⁻ p, k p * q p ∂OU.μ.prod OU.μ := by
  have hw := halfWeight_measurable Y hs h.le
  have finite {u : Skeleton → ℝ≥0∞} (hu : ∀ y, u y ≤ 1) :
      ∫⁻ ω, halfWeight Y s (lineRead P 0 (b/2) ω) * u (lineRead P 0 (b/2) ω)
        ∂Ordered.RingModes.Noise.law ≠ ∞ :=
    ne_top_of_le_ne_top (halfWeight_finite Y hs h)
      (lintegral_mono fun ω => mul_le_of_le_one_right' (hu _))
  rw [← glue Z (hw.mul hf) (hw.mul hg) (finite hf1) (finite hg1) hk hq]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [loop_value Z Y hY hl hB ha h hs hv hm] with z hz
  rw [hz,neg_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_mul_mul_comm _ _ _ _

/-- One measurable weight of a half serves for every pair of tests. On the
line it is the weight of the interacting line, and the interacting loop is
the product of the two weighted densities of the end slices. -/
theorem weighted (hY : Sharp P Y) (Z : Oscillators P (1*b))
    {B : Coefficients (Labels n b)} {l A : ℝ} (hl : 0 < l) (hB : B.Bounded l A)
    {a : ℝ → ℝ} (ha : Follows P C a B) (h : 0 < b/2)
    {s : ℝ → ℝ} (hs : Continuous s) (hv : ∀ t ∈ Icc 0 (b/2), a t = Couplings.dilation R (s t) ∧ a (b-t) = a t)
    (hm : ∀ m, Measurable (fun x : Labels n b => P.M.contVariance m (P.data.x x.1))) :
    letI := rank_ne P.rings
    ∃ w : Skeleton → ℝ≥0∞, Measurable w ∧
      (∀ D : FreeIntervals.Profile Ordered.RingModes.Noise.law
          (T.F.density (fun t => Y.V (s t))),
        (w ∘ lineRead P 0 (b/2)) =ᵐ[Ordered.RingModes.Noise.law]
          fun ω => ENNReal.ofReal (D.weight 0 (b/2) ω)) ∧
      ∀ (f g : Skeleton → ℝ≥0∞) (k q : OU.State × OU.State → ℝ≥0∞),
        Measurable f → Measurable g → (∀ y, f y ≤ 1) → (∀ y, g y ≤ 1) →
        Ends P (fun y => w y * f y) k → Ends P (fun y => w y * g y) q →
        ENNReal.ofReal (freeProduct P.M.band b) *
          ∫⁻ z, ENNReal.ofReal (Real.exp (-(B.law P.labels (Z.sites one_pos) hm).V z)) *
            (f (outward Z z) * g (inward Z z)) ∂Z.μ =
          ∫⁻ p, k p * q p ∂OU.μ.prod OU.μ :=
  ⟨halfWeight Y s,halfWeight_measurable Y hs h.le,halfWeight_line Y hs h,
    fun _ _ _ _ hf hg hf1 hg1 hk hq =>
      loop_formula Y hY Z hl hB ha h hs hv hm hf hg hf1 hg1 hk hq⟩

/-- The ends of the weighted line have the kernel of the transfer as density. -/
theorem ends_kernel (h : 0 < b/2) {s : ℝ → ℝ} (hs : Continuous s) (D : letI := rank_ne P.rings
      FreeIntervals.Profile Ordered.RingModes.Noise.law (T.F.density (fun t => Y.V (s t)))) :
    letI := rank_ne P.rings
    Ends P (fun y => halfWeight Y s y * 1) (fun p => ENNReal.ofReal (T.F.kernel D h p)) := by
  let := rank_ne P.rings
  refine ⟨((T.F.law h).kernel_meas (D.exactWeight h)).ennreal_ofReal,?_⟩
  have he := (T.F.law h).law (D.exactWeight h)
  have hw : Ordered.RingModes.Noise.law.withDensity
      ((fun y => halfWeight Y s y * 1) ∘ lineRead P 0 (b/2)) = (D.exactWeight h).weighted := by
    refine withDensity_congr_ae ?_
    filter_upwards [halfWeight_line Y hs h D] with ω hω
    exact (mul_one _).trans hω
  rw [hw]
  exact he

/-- The reflected partition of a half is the normalized interacting loop. -/
theorem partition_loop (hY : Sharp P Y) (Z : Oscillators P (1*b))
    {B : Coefficients (Labels n b)} {l A : ℝ} (hl : 0 < l) (hB : B.Bounded l A)
    {a : ℝ → ℝ} (ha : Follows P C a B) (h : 0 < b/2)
    {s : ℝ → ℝ} (hs : Continuous s) (hv : ∀ t ∈ Icc 0 (b/2), a t = Couplings.dilation R (s t) ∧ a (b-t) = a t)
    (hm : ∀ m, Measurable (fun x : Labels n b => P.M.contVariance m (P.data.x x.1)))
    (D : letI := rank_ne P.rings
      FreeIntervals.Profile Ordered.RingModes.Noise.law (T.F.density (fun t => Y.V (s t)))) :
    letI := rank_ne P.rings
    T.F.reflectedPartition D h =
      circleZ P.M.band b (B.law P.labels (Z.sites one_pos) hm) := by
  let := rank_ne P.rings
  let X := B.law P.labels (Z.sites one_pos) hm
  have hk := ends_kernel Y h hs D
  have he := loop_formula Y hY Z hl hB ha h hs hv hm measurable_const measurable_const
    (fun _ => le_rfl) (fun _ => le_rfl) hk hk
  have h₂ := T.F.kernel_mem D h
  have hr : ∫⁻ p, ENNReal.ofReal (T.F.kernel D h p) * ENNReal.ofReal (T.F.kernel D h p)
      ∂OU.μ.prod OU.μ = ENNReal.ofReal (∫ p, T.F.kernel D h p ^ 2 ∂OU.μ.prod OU.μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal h₂.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr fun p => ?_
    rw [pow_two]
    exact (ENNReal.ofReal_mul ((T.F.law h).kernel_nn (D.exactWeight h) p)).symm
  have hx : X.weight = (∫⁻ z, ENNReal.ofReal (Real.exp (-X.V z)) ∂X.μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      X.measurable.neg.exp.aestronglyMeasurable
  have hp := (freeProduct_pos P.M.band P.period).le
  rw [T.F.reflected_eq D h,circleZ,hx,
    ← ENNReal.toReal_ofReal (integral_nonneg fun p => sq_nonneg (T.F.kernel D h p)),← hr,← he,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hp]
  congr 3
  funext z
  exact (congrArg _ (mul_one _)).trans (mul_one _)

end Ordered.RingLoop
end
