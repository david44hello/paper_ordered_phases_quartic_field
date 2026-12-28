-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingUnique

/-! The product resolvents of the ring grids converge to the line kernel summed over the periods, first in the changed volume by stability of the resolvent identity, then without the conformal factors. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal
namespace Ordered.Charts.Physical
open FiniteParts FiniteParts.Flux Square

variable (P : Physical) {v : E} (a : Motion.Axes v) (K : Resolution P.R)
variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

section Bound
variable {n m N : ℕ} [NeZero n] [NeZero m] [NeZero N]

/-- Bounded square rows give a bounded Hilbert-Schmidt norm. -/
theorem kernel_norm {B : ℝ} (U : RingSites n m N → RingSites n m N → ℝ)
    (h : ∀ i, ∑ j, (P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).mesh.w j * U i j^2 ≤ B) :
    let ν := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    let Q := P.partition hℓ hT n m N
    eLpNorm (fun p : Coordinates × Coordinates => U (Q.site p.1) (Q.site p.2)) 2 (ν.prod ν) ≤
      ENNReal.ofReal (ν.real univ * (25^3*B)) ^ (2:ℝ)⁻¹ := by
  intro ν Q
  have hm : Measurable fun p : Coordinates × Coordinates => U (Q.site p.1) (Q.site p.2) :=
    Q.measurable_pair U
  have hl : MemLp (fun p : Coordinates × Coordinates => U (Q.site p.1) (Q.site p.2)) 2 (ν.prod ν) :=
    Q.pair_mem U 2
  rw [ENNReal.le_rpow_inv_iff (by norm_num)]
  rw [ENNReal.rpow_ofNat,square_norm hm]
  have he (r : ℝ) : ‖r‖ₑ^2 = ENNReal.ofReal (r^2) := by
    rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  simp only [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hl.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Q.integral_bound (by norm_num)
    (fun i => (P.partition_bounds hℓ hT i).1) (fun i j => U i j^2) (fun _ _ => sq_nonneg _) h)

end Bound

variable (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hS : P.RingLimit hℓ hT S)
  {n m N : ℕ → ℕ} [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)]
  (hn : ∀ r, 2 ≤ n r) (hn' : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
  (hN : Tendsto N atTop atTop) (hN2 : ∀ r, 2 ≤ N r)

section Resolvent
include hS hn hn' hm hN

/-- Strong convergence of the ring resolvents. -/
theorem resolvent_strong :
    let μ := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    Strong (μ.prod μ) 2 (Cells.kernel (fun r => P.partition hℓ hT (n r) (m r) (N r))
      fun r => (P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)).C) (P.resolvent S) :=
  (P.coordinate_rows hℓ hT hn hN S.kernel S.half (hS n m N hn hn' hm hN) S.measurable
    (a := P.profile) (u := fun _ => P.profile)
    (by unfold profile; fun_prop) (tendstoUniformlyOn_iff_tendsto.mpr (by
      simp only [Metric.uniformity_eq_comap_nhds_zero,tendsto_comap_iff,Function.comp_def,dist_self]
      exact tendsto_const_nhds)) (by norm_num) (by norm_num) (fun _ => P.physical_bounds)).1

end Resolvent

def shiftAt (F : Factor P) (Q : ∀ r, Cells (P.coordMeasure F) (P.ringModel F (n r) (m r) (N r)).mesh)
    (r : ℕ) (x : Coordinates) :=
  (Q r).density ((Q r).site x) * ((P.ringModel F (n r) (m r) (N r)).V ((Q r).site x) - 1)

section Transformed
include hS hn hn' hm hN hN2

theorem product_strong :
    let F := P.smoothFactor ℓ hℓ hT
    let ν := P.coordMeasure F
    Strong (ν.prod ν) 2 (Cells.kernel (fun r => P.partition hℓ hT (n r) (m r) (N r))
      fun r => (P.ringModel F (n r) (m r) (N r)).KT) (fun p => P.perK a K F p.1 p.2) := by
  intro F ν
  let Q := fun r => P.partition hℓ hT (n r) (m r) (N r)
  let R := fun r => P.ringModel F (n r) (m r) (N r)
  let θ := P.shiftAt F Q
  obtain ⟨M,hM0,hM⟩ := P.potential_bound hℓ hT
  obtain ⟨M',hM0',hM'⟩ := P.shift_bound hℓ hT
  obtain ⟨B,hB0,hB⟩ := P.square_rows hℓ hT
  have hden (r) (i) : 0 ≤ (Q r).density i ∧ (Q r).density i ≤ 25^3 := by
    have h := P.partition_bounds hℓ hT i (n := n r) (m := m r) (N := N r)
    exact ⟨by have := h.1; change 1 ≤ 25^3*(Q r).density i at this; nlinarith,h.2⟩
  have hb (r x) : |θ r x| ≤ 25^3*(M+1) + M' := by
    have h1 := hden r ((Q r).site x)
    have h2 : |(R r).V ((Q r).site x) - 1| ≤ M+1 :=
      (abs_sub _ _).trans (by simpa using hM (n r) (m r) (N r) ((Q r).site x))
    change |(Q r).density ((Q r).site x) * ((R r).V ((Q r).site x) - 1)| ≤ _
    rw [abs_mul,abs_of_nonneg h1.1]
    exact (mul_le_mul h1.2 h2 (abs_nonneg _) (by norm_num)).trans (le_add_of_nonneg_right hM0')
  have hθ : Converges ν θ (P.shift F) := by
    have h1 : Converges ν (fun r x => (Q r).density ((Q r).site x)) (fun _ => 1) :=
      Converges.ae (fun r => (Q r).step _) (ae_of_all _ fun x =>
        P.partition_density hℓ hT (n' := n) (m' := m) hN x)
    have h2 := P.coordinate_potential hℓ hT hN n m
    refine (h1.mul (h2.sub (Converges.const ν 1))).congr (fun r x => rfl) (fun x => ?_)
    rw [one_mul]
    rfl
  have key (r) (i j) : ∫ z, (R r).C i ((Q r).site z) * θ r z * (R r).KT ((Q r).site z) j ∂ν =
      (R r).C i j - (R r).KT i j := by
    have h1 := (R r).valid.resolvent_identity (R r).pos i j
    refine Eq.trans ?_ h1.symm
    have h2 := (Q r).sum_eq fun l => (R r).C i l * (((R r).V l - 1) * (R r).KT l j)
    refine Eq.trans ?_ (h2.trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change _ * ((Q r).density ((Q r).site z) * ((R r).V ((Q r).site z) - 1)) * _ = _
      ring
    · refine Finset.sum_congr rfl fun l _ => ?_
      exact (mul_assoc _ _ _).symm
  refine stable (C := Cells.kernel Q fun r => (R r).C) (θ := θ) (η := P.shift F)
    (M := 25^3*(M+1) + M') (B := ENNReal.ofReal (ν.real univ * (25^3*B)) ^ (2:ℝ)⁻¹)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (P.resolvent_strong hℓ hT S hS hn hn' hm hN)
    (fun r => (Q r).measurable_pair _) (fun r => ?_) (P.resolvent_measurable hℓ hT S)
    (P.perK_measurable a K F) (P.perK_mem a K hℓ hT) hθ (P.shift_measurable F) hb
    (fun x => (hM' x).trans (le_add_of_nonneg_left (by positivity))) (fun r p => ?_) (fun r p => ?_)
    (P.limit_identity a K hℓ hT S hS)
  · refine P.kernel_norm hℓ hT (R r).KT fun i => ?_
    have h := (hB (n r) (m r) (N r) (hn r) (hN2 r) i).2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
    rw [(R r).KT_symm]
  · exact (key r ((Q r).site p.1) ((Q r).site p.2)).symm
  · have h1 := key r ((Q r).site p.2) ((Q r).site p.1)
    have h2 : (R r).C ((Q r).site p.2) ((Q r).site p.1) = (R r).C ((Q r).site p.1) ((Q r).site p.2) :=
      (R r).ok.C_symm _ _
    rw [h2,(R r).KT_symm] at h1
    change (R r).C ((Q r).site p.1) ((Q r).site p.2) - (R r).KT ((Q r).site p.1) ((Q r).site p.2) = _
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have h3 : (R r).C ((Q r).site p.2) ((Q r).site z) = (R r).C ((Q r).site z) ((Q r).site p.2) :=
      (R r).ok.C_symm _ _
    change (R r).C ((Q r).site p.2) ((Q r).site z) * θ r z * (R r).KT ((Q r).site z) ((Q r).site p.1) =
      (R r).KT ((Q r).site p.1) ((Q r).site z) * θ r z * (R r).C ((Q r).site z) ((Q r).site p.2)
    rw [h3,(R r).KT_symm]
    ring

/-- The same without conformal factors. -/
theorem base_strong :
    let ν := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    Strong (ν.prod ν) 2 (Cells.kernel (fun r => P.partition hℓ hT (n r) (m r) (N r))
      fun r => (P.ring_valid (n r) (m r) (N r)).C) (fun p => P.per a K p.1 p.2) := by
  intro ν
  let F := P.smoothFactor ℓ hℓ hT
  let Q := fun r => P.partition hℓ hT (n r) (m r) (N r)
  let w := fun (r : ℕ) (x : Coordinates) => F.u (P.instant ((Q r).site x).1)
  have hw : ∀ r x, 0 < w r x ∧ w r x ≤ 5 := fun r x => ⟨F.pos _,(P.root_one hℓ hT _).2⟩
  have hc : Converges (ν.prod ν) (fun r p => w r p.1 * w r p.2)
      (fun p => F.u (P.clock p.1) * F.u (P.clock p.2)) := by
    refine Converges.ae (fun r => ?_) (ae_of_all _ fun p => ?_)
    · exact (((Q r).step fun i => F.u (P.instant i.1)).comp measurable_fst).mul
        (((Q r).step fun i => F.u (P.instant i.1)).comp measurable_snd)
    · have h (x : Coordinates) : Tendsto (fun r => w r x) atTop (𝓝 (F.u (P.clock x))) :=
        F.continuous.continuousAt.tendsto.comp (P.sampled_time (n' := n) (m' := m) hN x)
      exact (h p.1).mul (h p.2)
  have h := (P.product_strong a K hℓ hT S hS hn hn' hm hN hN2).weight_two hc (M := 25)
    (fun r => ae_of_all _ fun p => by
      have h1 := hw r p.1
      have h2 := hw r p.2
      rw [abs_of_pos (mul_pos h1.1 h2.1)]
      nlinarith [h1.1,h2.1])
  have e1 : (fun r (p : Coordinates × Coordinates) => w r p.1 * w r p.2 * Cells.kernel Q
      (fun r => (P.ringModel F (n r) (m r) (N r)).KT) r p) =
      Cells.kernel Q fun r => (P.ring_valid (n r) (m r) (N r)).C := by
    funext r p
    have h1 := (hw r p.1).1
    have h2 := (hw r p.2).1
    change w r p.1 * w r p.2 * ((P.ring_valid (n r) (m r) (N r)).C ((Q r).site p.1) ((Q r).site p.2) /
      √(w r p.1^2 * w r p.2^2)) = _
    rw [← mul_pow,sqrt_sq (by positivity)]
    exact mul_div_cancel₀ _ (by positivity)
  have e2 : (fun p : Coordinates × Coordinates => F.u (P.clock p.1) * F.u (P.clock p.2) *
      P.perK a K F p.1 p.2) = fun p => P.per a K p.1 p.2 := by
    funext p
    have h1 := F.pos (P.clock p.1)
    have h2 := F.pos (P.clock p.2)
    exact mul_div_cancel₀ _ (by positivity)
  rw [← e1,← e2]
  exact h

end Transformed

end Ordered.Charts.Physical
end
