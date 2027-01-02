-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoLimitWeak

/-! Operator convergence of the folded cubic graphs. Fixed blocks give compactness, and the edges across the two spheres control the jump there. The weak equation then identifies the limit resolvent, and the ring graphs transfer this to the heat. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff RealInnerProductSpace
namespace Ordered.Charts.Physical
open RingHeat

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

/-- The resolvents of the folded graphs converge in norm to the operator with the limit kernel. -/
theorem folded_resolvent (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hS : P.Generates a S)
    {C : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (Y : ∀ i, P.Folded a (P.smoothFactor ℓ hℓ hT) (n i) C) :
    ∃ L : RingHeat.Space (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) →L[ℝ]
        RingHeat.Space (P.coordMeasure (P.smoothFactor ℓ hℓ hT)),
      (∀ g, ⇑(L g) =ᵐ[P.coordMeasure (P.smoothFactor ℓ hℓ hT)] fun x =>
        ∫ y, P.resolvent S (x,y) * g y ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) ∧
      Tendsto (fun i => solveOp (Y i).cells (Y i).valid) atTop (𝓝 L) := by
  let μ := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
  let A (i : ℕ) := solveOp (Y i).cells (Y i).valid
  -- every subsequence has a weak limit with the kernel of the resolvent
  have hsub (g : RingHeat.Space μ) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) :
      ∃ t : ℕ → ℕ, ∃ w : RingHeat.Space μ, StrictMono t ∧
        (∀ z, Tendsto (fun k => ⟪A (s (t k)) g, z⟫) atTop (𝓝 ⟪w,z⟫)) ∧
        ⇑w =ᵐ[μ] fun x => ∫ y, P.resolvent S (x,y) * g y ∂μ := by
    have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
    have : IsFiniteMeasure μ := P.coord_finite _
    have : MeasurableSpace.CountablyGenerated Coordinates :=
      inferInstanceAs (MeasurableSpace.CountablyGenerated (ℝ × ℝ × ℝ))
    have : MeasureTheory.IsSeparable μ := inferInstance
    have : SecondCountableTopology (RingHeat.Space μ) := Lp.SecondCountableTopology
    let c := ‖g‖+1
    have hc : 0 < c := by positivity
    obtain ⟨y,t,ht,hy⟩ := Heat.weak_subseq (fun k => c⁻¹ • A (s k) g) fun k => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc, mul_one]
      have := ((A (s k)).le_opNorm g).trans
        (mul_le_of_le_one_left (norm_nonneg _) (solveOp_norm _ (Y (s k)).valid))
      linarith
    have hz (z : RingHeat.Space μ) : Tendsto (fun k => ⟪A (s (t k)) g, z⟫) atTop
        (𝓝 ⟪c • y,z⟫) := by
      have h1 : Tendsto (fun k => (Heat.weak (c⁻¹ • A (s (t k)) g)) z) atTop
          (𝓝 ((Heat.weak y) z)) := ((WeakDual.continuous_eval continuous_id z).tendsto _).comp hy
      have h2 := h1.const_mul c
      rw [real_inner_smul_left]
      refine h2.congr fun k => ?_
      change c * ⟪c⁻¹ • A (s (t k)) g, z⟫ = _
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    refine ⟨t, c • y, ht, hz, ?_⟩
    apply hS _ _ (Lp.memLp _) (Lp.memLp _)
    intro χ hχ hp Y'
    exact weak_equation (hn.comp (hs.comp ht.tendsto_atTop)) (fun k => Y (s (t k))) g (c • y) hz
      hχ hp Y'
  have hlim (g : RingHeat.Space μ) : ∃ w : RingHeat.Space μ,
      (∀ z, Tendsto (fun k => ⟪A k g, z⟫) atTop (𝓝 ⟪w,z⟫)) ∧
        ⇑w =ᵐ[μ] fun x => ∫ y, P.resolvent S (x,y) * g y ∂μ := by
    obtain ⟨-,w,-,-,hw⟩ := hsub g id tendsto_id
    refine ⟨w, fun z => tendsto_of_subseq_tendsto fun s hs => ?_, hw⟩
    obtain ⟨t,w',-,h1,h2⟩ := hsub g s hs
    have he : w' = w := Lp.ext (h2.trans hw.symm)
    exact ⟨t, he ▸ h1 z⟩
  choose w hw hker using hlim
  obtain ⟨L,hL⟩ := norm_cauchy (l := atTop) (A := A)
    (fun i x y => conj_symm (Y i).cells (Y i).valid _ (solve_symm (Y i).valid) x y)
    (fun x y => (hw x y).cauchy_map) (P.folded_tight a hℓ hT hn Y)
  refine ⟨L, fun g => ?_, hL⟩
  have he : L g = w g := by
    apply ext_inner_right ℝ
    intro z
    have h1 : Tendsto (fun i => A i g) atTop (𝓝 (L g)) :=
      ((ContinuousLinearMap.apply ℝ (RingHeat.Space μ) g).continuous.tendsto L).comp hL
    exact tendsto_nhds_unique (h1.inner tendsto_const_nhds) (hw g z)
  rw [he]
  exact hker g

/-- The heat family is only assumed to satisfy the doubling law, so the ring limit is needed
to identify it at each positive time. -/
theorem folded_limit (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hR : P.RingLimit hℓ hT S)
    (hS : P.Generates a S) {C A₀ : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (Y : ∀ i, P.Folded a (P.smoothFactor ℓ hℓ hT) (n i) C)
    (_hY : ∀ i, Thermal.MarkovHeatSemigroup (Y i).G.w (Y i).G.matrix (Y i).G.kernel A₀) :
    ∀ t > 0, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ i,
      (((Y i).cells.embedded t).diff (S.kernel t)).Small
        (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) (δ i) := by
  obtain ⟨L,hL,hlim⟩ := P.folded_resolvent a hℓ hT S hS hn Y
  exact P.heat_limit hℓ hT S hR (fun i => (Y i).cells) (fun i => (Y i).valid) hL hlim

end Ordered.Charts.Physical
end
