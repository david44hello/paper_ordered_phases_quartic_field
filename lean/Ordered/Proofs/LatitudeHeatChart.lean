-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatCubes

/-!
# Consequences for the physical ring chart
All finite constants
are uniform. The continuum input is operator convergence at positive
time, along with the ordinary hypotheses on the cell embeddings.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory Ordered.Thermal

namespace Ordered.Charts

namespace Physical

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20 * ℓ < P.period)

/-- The total changed graph volume needs no choice of a partition. -/
theorem chart_volume {n m N : ℕ} [NeZero m] [NeZero N] (hn : 0 < n) :
    (∑ i, (P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).mesh.w i) ≤
      25 ^ 3 * (P.period * (4 * π * P.R ^ 2)) := by
  let f := fun x : ZMod N × Latitude.Sites n m =>
    (P.smoothFactor ℓ hℓ hT).f (P.instant x.1)
  have hf : ∀ i, 1 ≤ f i ∧ f i ≤ 25 := fun _ => P.smooth_bounds hℓ hT _
  have hh := ((P.ring_valid n m N).mass_change zero_le_one hf
    (v := fun _ => 1) (fun _ => zero_le_one)).2
  simpa only [Mesh.mass, mul_one, P.ring_volume hn] using! hh

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {n m N : ℕ → ℕ} [∀ r, NeZero (m r)] [∀ r, NeZero (N r)]

/-- Cell constants of the transformed heat converge strongly in both
conventions. The half-time operator norm difference is expressed by
`Heat.Kernel.Small`; `Heat.Kernel.Represents.difference` gives it from
the corresponding operator distance. -/
theorem chart_kernel_limit
    (hn : ∀ r, 2 ≤ n r)
    (Q : ∀ r, Cells μ (P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)).mesh)
    (hd : ∀ x, Tendsto (fun r => (Q r).density ((Q r).site x)) atTop (𝓝 1))
    (H : ℝ → Heat.Kernel X)
    (hsemi : ∀ t > 0, ((H t).mix (H t) μ).val = (H (t+t)).val)
    (hop : ∀ t > 0, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ r, (((Q r).embedded t).diff (H t)).Small μ (δ r)) :
    let R := fun r => P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)
    ∀ t > 0, Strong (μ.prod μ) 2 (fun r => ((Q r).embedded t).val) (H t).val ∧
      Strong (μ.prod μ) 2 (Cells.kernel Q fun r => (R r).mesh.kernel t) (H t).val := by
  intro R t ht
  obtain ⟨δ,hδ,ho⟩ := hop _ (half_pos ht)
  have hv (r : ℕ) := P.chart_volume hℓ hT (m := m r) (N := N r) (show 0 < n r by
    have := hn r; omega)
  have he := Cells.kernel_limit Q (fun r => (R r).ok)
    (fun r => P.chart_heat hℓ hT (hn r) (m r) (N r)) hv hd (half_pos ht) ho hδ
  rw [hsemi _ (half_pos ht), add_halves] at he
  exact he

/-- Strong convergence of the untruncated resolvent and the actual
coefficient increment row under simultaneous or diagonal refinement.
For the common-space labels use representatives satisfying the given
time and volume consistency. No assumptions on the limiting Green
singularity or on convergence of the weighted rows are needed. -/
theorem chart_row_limit
    (hn : ∀ r, 2 ≤ n r)
    (Q : ∀ r, Cells μ (P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)).mesh)
    {D : ℝ} (hD : 0 ≤ D)
    (hvol : ∀ r i, 1 ≤ D * (Q r).density i ∧ (Q r).density i ≤ D)
    (hd : ∀ x, Tendsto (fun r => (Q r).density ((Q r).site x)) atTop (𝓝 1))
    (H : ℝ → Heat.Kernel X)
    (hsemi : ∀ t > 0, ((H t).mix (H t) μ).val = (H (t+t)).val)
    (hop : ∀ t > 0, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ r, (((Q r).embedded t).diff (H t)).Small μ (δ r))
    (hm : Measurable (fun p : (X × X) × ℝ => (H p.2).val p.1))
    (τ : X → ℝ) (ht : ∀ x, Tendsto (fun r => P.instant ((Q r).site x).1) atTop (𝓝 (τ x)))
    (a : ∀ r, ZMod (N r) → ℝ) (a₀ : X → ℝ)
    (ha : ∀ x, Tendsto (fun r => a r ((Q r).site x).1) atTop (𝓝 (a₀ x)))
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hb : ∀ r, P.ProfileBounds B L (a r)) :
    let F := P.smoothFactor ℓ hℓ hT
    let R := fun r => P.ringModel F (n r) (m r) (N r)
    let k := fun x => P.k (a₀ x) (F.f (τ x))
    let C := Heat.resolventCut (fun s => (H s).val) 0
    Strong (μ.prod μ) 2 (Cells.kernel Q fun r => (R r).C) C ∧
    Strong μ 1 (fun r x => (R r).deltaRow P (fun i => a r i.1) ((Q r).site x))
      (fun x => ∫ y, (k x - k y) * C (x,y)^3 ∂μ) := by
  intro F R k C
  let K := fun r => (R r).k P (fun i => a r i.1)
  have hP (r : ℕ) : MarkovHeatSemigroup (R r).mesh.w (R r).mesh.matrix
      (R r).mesh.kernel heatConstant := P.chart_heat hℓ hT (hn r) _ _
  have hS := P.chart_kernel_limit hℓ hT hn Q hd H hsemi hop
  have hi : Strong (μ.prod μ) 2 (Cells.kernel Q fun r => (R r).C) C :=
    Cells.inverse_limit (P := fun s => (H s).val) Q (fun r => (R r).ok) hP hD
      (fun r i => (hvol r i).1) hm (fun s hs => (hS s hs).2)
  have hk (x : X) : Tendsto (fun r => K r ((Q r).site x)) atTop (𝓝 (k x)) := by
    have hu := F.continuous.continuousAt.tendsto.comp (ht x)
    exact ((ha x).const_mul P.lam).div (hu.pow 2) (F.positive _).ne'
  have hlam := P.hlam
  have hbk (r : ℕ) (i : ZMod (N r) × Latitude.Sites (n r) (m r)) : |K r i| ≤ P.lam * B := by
    change |P.lam * a r i.1 / F.f (P.instant i.1)| ≤ _
    rw [abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (F.positive _)]
    exact (div_le_self (by positivity) (P.smooth_bounds hℓ hT _).1).trans
      (mul_le_mul_of_nonneg_left ((hb r).1 _) hlam.le)
  obtain ⟨M,hM,htail⟩ := P.quartic_rows hℓ hT hB hL
  exact ⟨hi, Cells.increment_limit Q (fun r => (R r).ok) heatConstant_pos hP K hd hk
    hD (fun r i => (hvol r i).2) (mul_nonneg hlam.le hB) hbk hi hM
    (fun r i => (htail (n r) (m r) (N r) (hn r) (a r) (hb r) i).2)⟩

end Physical

end Ordered.Charts
