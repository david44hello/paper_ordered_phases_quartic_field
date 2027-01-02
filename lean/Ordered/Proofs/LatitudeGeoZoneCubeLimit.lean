-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoZoneCube

/-! The limit of the cube rows of all ring graphs. The counts are arbitrary sequences going to infinity. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.Charts

/-- Finitely many terms do not matter for convergence in measure. -/
theorem Converges.of_shift {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : ℕ → X → ℝ}
    {f : X → ℝ} (k : ℕ) (hm : ∀ r, Measurable (u r)) (h : Converges μ (fun r => u (r+k)) f) :
    Converges μ u f :=
  ⟨hm,fun ε he => (tendsto_add_atTop_iff_nat k).mp (h.lim ε he)⟩

namespace Physical
open RingModes.Model

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hS : P.RingLimit hℓ hT S)
  (K : FiniteParts.Flux.Resolution P.R)
include hS

/-- The integrands converge in L¹ on pairs of points, for at least three times. -/
theorem ring_gap_strong (n m N : ℕ → ℕ) [∀ r, NeZero (n r)] [∀ r, NeZero (m r)]
    [∀ r, NeZero (N r)] (hr : ∀ r, 2 ≤ n r) (h3 : ∀ r, 3 ≤ N r) (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop atTop) (hN : Tendsto N atTop atTop) :
    let μ := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    Strong (μ.prod μ) 1 (fun i => (P.partition hℓ hT (n i) (m i) (N i)).integrand
        (profileGap P hℓ hT (n i) (m i) (N i)))
      (fun p => P.ringCubic a (P.smoothFactor ℓ hℓ hT) K S p.1 p.2) := by
  intro μ
  let F := P.smoothFactor ℓ hℓ hT
  let W := fun i => P.partition hℓ hT (n i) (m i) (N i)
  let R := fun i => P.ringModel F (n i) (m i) (N i)
  have hC := P.resolvent_strong hℓ hT S hS hr hn hm hN
  have hI := P.image_strong a K hℓ hT S hS hr hn hm hN
  obtain ⟨c,hc,hb⟩ := P.ring_gap_bound hℓ hT
  obtain ⟨T,_,hT'⟩ := P.image_tail
  have hsum : Converges (μ.prod μ) (fun i p => ∑' l : ℤ, P.ringImage (n i)
      (m i) (N i) l ((W i).site p.1) ((W i).site p.2) ^ 3)
      (fun p => ∑' l : ℤ, P.image a K l p.1 p.2 ^ 3) := by
    refine Converges.series (a := fun l => (|T| / (l:ℝ)^2)^3) (fun i => (W i).measurable_pair
      (fun s t => ∑' l : ℤ, P.ringImage (n i) (m i) (N i) l s t ^ 3))
      (fun l => ?_) ?_ (fun l => by positivity)
      (fun l i p => pow_nonneg (P.ring_images_nonneg (hr i) _ _ l _ _) 3)
      (fun l p => pow_nonneg (K.positive _ _) 3) ?_
    · have h := (hI l).conv (by norm_num)
      exact (h.sq.mul h).congr (fun i p => (pow_succ _ 2).symm) (fun p => (pow_succ _ 2).symm)
    · have h : Summable (fun l : ℤ => |T|^3 * (1/(l:ℝ)^6)) :=
        (Real.summable_one_div_int_pow.mpr (by decide : 1 < 6)).mul_left _
      refine h.congr fun l => ?_
      rw [div_pow,← pow_mul,mul_one_div]
    · intro l hl i p
      refine pow_le_pow_left₀ (P.ring_images_nonneg (hr i) _ _ l _ _) ?_ 3
      exact (hT' _ _ _ (hr i) ((by norm_num : 2 ≤ 3).trans (h3 i)) _ _ l hl).trans
        (div_le_div_of_nonneg_right (le_abs_self T) (sq_nonneg _))
  have hf : Converges (μ.prod μ) (fun i p => (R i).f ((W i).site p.2) ^ 3)
      (fun p => F.f (P.clock p.2) ^ 3) := by
    refine Converges.ae (fun i => ((W i).step (fun t => (R i).f t ^ 3)).comp measurable_snd)
      (ae_of_all _ fun p => ?_)
    have ht := P.sampled_time (n' := n) (m' := m) hN p.2
    have hc : Continuous F.f := F.continuous.pow 2
    exact (hc.continuousAt.tendsto.comp ht).pow 3
  have hd : Converges (μ.prod μ) (fun i p => (W i).density ((W i).site p.2)) (fun _ => 1) :=
    Converges.ae (fun i => ((W i).step (W i).density).comp measurable_snd)
      (ae_of_all _ fun p => P.partition_density hℓ hT (n' := n) (m' := m) hN p.2)
  have hk := hC.conv (by norm_num)
  have hl : Converges (μ.prod μ) (fun i => (W i).integrand
      (profileGap P hℓ hT (n i) (m i) (N i))) (fun p => P.ringCubic a F K S p.1 p.2) := by
    refine (hd.mul ((hsum.div hf (ae_of_all _ fun p => (pow_pos (F.positive _) 3).ne')).sub
      (hk.sq.mul hk))).congr (fun i p => ?_) (fun p => ?_)
    · simp only [Cells.integrand,profileGap,Cells.kernel]
      rw [← pow_succ]
    · rw [one_mul,← pow_succ]
      rfl
  have hv : Strong (μ.prod μ) 1 (fun i p => 25^3*c * (Cells.kernel W (fun i => (R i).C) i p *
      Cells.kernel W (fun i => (R i).C) i p) + 25^3*c)
      (fun p => 25^3*c * (P.resolvent S p * P.resolvent S p) + 25^3*c) :=
    ((hC.prod hC).weight (Converges.const _ (25^3*c)) (M := |25^3*c|)
      (fun _ => ae_of_all _ fun _ => le_rfl)).add
      ((Converges.const (μ.prod μ) (25^3*c)).bounded_strong (M := |25^3*c|)
        (fun _ _ => le_rfl)).two_one
  refine hl.dominated hv fun i p => ?_
  have h1 := P.partition_bounds hℓ hT (n := n i) (m := m i) (N := N i) ((W i).site p.2)
  have h2 := hb (n i) (m i) (N i) (hr i) (h3 i) ((W i).site p.1) ((W i).site p.2)
  have h0 : 0 ≤ (W i).density ((W i).site p.2) := by
    have := h1.1
    by_contra! hx
    linarith
  change |(W i).density _ * profileGap P hℓ hT _ _ _ _ _| ≤ _
  rw [abs_mul,abs_of_nonneg h0]
  refine (mul_le_mul h1.2 h2 (abs_nonneg _) (by norm_num)).trans_eq ?_
  simp only [Cells.kernel]
  ring

/-- The statement of `ring_cube` for all ring graphs. -/
theorem ring_cube_counts :
    (∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT),
      Integrable (P.ringCubic a (P.smoothFactor ℓ hℓ hT) K S x)
        (P.coordMeasure (P.smoothFactor ℓ hℓ hT))) ∧
    Measurable (fun x => ∫ y, P.ringCubic a (P.smoothFactor ℓ hℓ hT) K S x y
      ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) ∧
    ∀ (n m N : ℕ → ℕ) [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)],
      (∀ r, 2 ≤ n r) → Tendsto n atTop atTop → Tendsto m atTop atTop → Tendsto N atTop atTop →
      Converges (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) (fun r x =>
        let y := P.label (n r) (m r) (N r) x
        let G := P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)
        ∑ z, G.mesh.w z * ((∑' l : ℤ, P.ringImage (n r) (m r) (N r) l y z ^ 3) / G.f z ^ 3 -
          G.C y z ^ 3))
        (fun x => ∫ y, P.ringCubic a (P.smoothFactor ℓ hℓ hT) K S x y
          ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) := by
  refine ⟨?_,(P.ringCubic_measurable a _ K S).stronglyMeasurable.integral_prod_right'.measurable,
    fun n m N _ _ _ hr hn hm hN => ?_⟩
  · have ht : Tendsto (fun r : ℕ => r+3) atTop atTop := tendsto_add_atTop_nat 3
    have h := P.ring_gap_strong a hℓ hT S hS K (fun r => r+3) (fun r => r+3) (fun r => r+3)
      (fun r => by omega) (fun r => by omega) ht ht ht
    exact (memLp_one_iff_integrable.mp h.limit).prod_right_ae
  · obtain ⟨k,hk⟩ := eventually_atTop.mp (hN.eventually (eventually_ge_atTop 3))
    refine Converges.of_shift k (fun r => (P.partition hℓ hT (n r) (m r) (N r)).step fun y =>
      ∑ z, (P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)).mesh.w z *
        profileGap P hℓ hT (n r) (m r) (N r) y z) ?_
    have ht : Tendsto (fun r : ℕ => r+k) atTop atTop := tendsto_add_atTop_nat k
    have h := P.ring_gap_strong a hℓ hT S hS K (fun r => n (r+k)) (fun r => m (r+k))
      (fun r => N (r+k)) (fun r => hr _) (fun r => hk _ (Nat.le_add_left _ _)) (hn.comp ht)
      (hm.comp ht) (hN.comp ht)
    refine (h.rows.conv one_ne_zero).congr (fun r x => ?_) (fun _ => rfl)
    exact (P.partition hℓ hT (n (r+k)) (m (r+k)) (N (r+k))).integrate_row
      (profileGap P hℓ hT (n (r+k)) (m (r+k)) (N (r+k))) x

end Physical
end Ordered.Charts
end
