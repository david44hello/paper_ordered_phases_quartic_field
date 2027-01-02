-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatLimit
public import Ordered.Proofs.LatitudeRingHeatSections

/-! Norm convergence of the ring heat operators at every positive time, and the limiting semigroup. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal RealInnerProductSpace
namespace Ordered.Charts.RingHeat
open Latitude AxisCells

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

abbrev heat (t : ℝ) (p : Counts) := heatOp (ringCells P hℓ hT p) t

theorem heat_norm {t : ℝ} (ht : 0 < t) (p : Counts) (x : Space (vol P hℓ hT)) :
    ‖heat P hℓ hT t p x‖ ≤ ‖x‖ :=
  ((heat P hℓ hT t p).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (heatOp_norm _ (ringValid P hℓ hT p) ht.le))

theorem heat_symm (t : ℝ) (p : Counts) (x y : Space (vol P hℓ hT)) :
    ⟪heat P hℓ hT t p x, y⟫ = ⟪x, heat P hℓ hT t p y⟫ :=
  conj_symm _ (ringValid P hℓ hT p) _ (flow_symm (ringValid P hℓ hT p) t) x y

variable {q : ℝ} (hq : 1 ≤ q) {L : Space (vol P hℓ hT) →L[ℝ] Space (vol P hℓ hT)}

/-- Weak matrix elements are Cauchy between vectors in the range of the limit resolvent. -/
theorem heat_weak (hL : Tendsto (fun p => res P hℓ hT hq p) fine (𝓝 L)) {t : ℝ} (ht : 0 < t)
    (x y : Space (vol P hℓ hT)) :
    Tendsto (fun r : Counts × Counts => ⟪heat P hℓ hT t r.1 (L x), L y⟫ -
      ⟪heat P hℓ hT t r.2 (L x), L y⟫) (fine ×ˢ fine) (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  let R := res P hℓ hT hq
  let dx (p : Counts) := ‖L x - R p x‖
  let dy (p : Counts) := ‖L y - R p y‖
  have lx : Tendsto dx fine (𝓝 0) := by
    have := (tendsto_const_nhds (x := L x)).sub (apply_tendsto hL x)
    simpa [dx] using this.norm
  have ly : Tendsto dy fine (𝓝 0) := by
    have := (tendsto_const_nhds (x := L y)).sub (apply_tendsto hL y)
    simpa [dy] using this.norm
  have ln : Tendsto (fun r : Counts × Counts => ‖R r.1 - R r.2‖) (fine ×ˢ fine) (𝓝 0) := by
    have := (hL.comp tendsto_fst).sub (hL.comp (tendsto_snd (f := fine)))
    simpa using this.norm
  have move (s : Counts) (r : Counts × Counts) :
      |⟪heat P hℓ hT t s (L x), L y⟫ - ⟪heat P hℓ hT t s (R r.1 x), R r.2 y⟫| ≤
        dx r.1*‖L y‖ + ‖x‖*dy r.2 := by
    have e : ⟪heat P hℓ hT t s (L x), L y⟫ - ⟪heat P hℓ hT t s (R r.1 x), R r.2 y⟫ =
        ⟪heat P hℓ hT t s (L x - R r.1 x), L y⟫ + ⟪heat P hℓ hT t s (R r.1 x), L y - R r.2 y⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (heat_norm P hℓ hT ht _ _) (norm_nonneg _))
    · refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (heat_norm P hℓ hT ht _ _).trans (res_norm P hℓ hT hq _ _)
  have mid (r : Counts × Counts) :
      |⟪heat P hℓ hT t r.1 (R r.1 x), R r.2 y⟫ - ⟪heat P hℓ hT t r.2 (R r.1 x), R r.2 y⟫| ≤
        q*t*‖R r.1 - R r.2‖*‖x‖*‖y‖ := by
    have h := duhamel (slowSite P hℓ hT q r.1) (slowSite P hℓ hT q r.2)
      (slowValid P hℓ hT hq r.1) (slowValid P hℓ hT hq r.2) (mul_pos hq0 ht) x y
    rw [slow_heat _ hq0, slow_heat _ hq0] at h
    rw [heat_symm P hℓ hT t r.2]
    exact h
  have hb : Tendsto (fun r : Counts × Counts => 2*(dx r.1*‖L y‖ + ‖x‖*dy r.2) +
      q*t*‖R r.1 - R r.2‖*‖x‖*‖y‖) (fine ×ˢ fine) (𝓝 0) := by
    have h1 := (((lx.comp (tendsto_fst (g := fine))).mul_const ‖L y‖).add
      ((ly.comp (tendsto_snd (f := fine))).const_mul ‖x‖)).const_mul 2
    have h2 := ((ln.const_mul (q*t)).mul_const ‖x‖).mul_const ‖y‖
    simpa using h1.add h2
  refine squeeze_zero_norm (fun r => ?_) hb
  rw [Real.norm_eq_abs]
  have a1 := abs_le.mp (move r.1 r)
  have a2 := abs_le.mp (move r.2 r)
  have a3 := abs_le.mp (mid r)
  rw [abs_le]
  constructor <;> linarith [a1.1,a1.2,a2.1,a2.2,a3.1,a3.2]

theorem heat_cauchy (hL : Tendsto (fun p => res P hℓ hT hq p) fine (𝓝 L)) (hd : DenseRange L)
    {t : ℝ} (ht : 0 < t) (x y : Space (vol P hℓ hT)) :
    Cauchy (map (fun p => ⟪heat P hℓ hT t p x, y⟫) fine) := by
  refine cauchy_map_iff.mpr ⟨inferInstance, Metric.uniformity_basis_dist.tendsto_right_iff.mpr ?_⟩
  intro ε hε
  let δ := ε/(4*(‖x‖ + ‖y‖ + 2))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : δ*(‖x‖ + ‖y‖ + 2) = ε/4 := by unfold δ; field_simp
  obtain ⟨a,ha⟩ := hd.exists_dist_lt x (lt_min hδ one_pos)
  obtain ⟨b,hb⟩ := hd.exists_dist_lt y (lt_min hδ one_pos)
  rw [dist_eq_norm, lt_min_iff] at ha hb
  have move (p : Counts) : |⟪heat P hℓ hT t p x, y⟫ - ⟪heat P hℓ hT t p (L a), L b⟫| ≤ ε/4 := by
    have e : ⟪heat P hℓ hT t p x, y⟫ - ⟪heat P hℓ hT t p (L a), L b⟫ =
        ⟪heat P hℓ hT t p (x - L a), y⟫ + ⟪heat P hℓ hT t p (L a), y - L b⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring
    have h1 : ‖L a‖ ≤ ‖x‖ + 1 := by
      have := norm_sub_norm_le (L a) x
      rw [norm_sub_rev] at this
      linarith [ha.2]
    rw [e, ← hδε]
    calc _ ≤ δ*‖y‖ + (‖x‖+1)*δ := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
              ((heat_norm P hℓ hT ht _ _).trans ha.1.le) (norm_nonneg _))
          · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
              ((heat_norm P hℓ hT ht _ _).trans h1) hb.1.le (norm_nonneg _) (by positivity))
      _ ≤ _ := by nlinarith
  filter_upwards [(Metric.tendsto_nhds.mp (heat_weak P hℓ hT hq hL ht a b)) (ε/4) (by positivity)]
    with r hr
  change dist ⟪heat P hℓ hT t r.1 x, y⟫ ⟪heat P hℓ hT t r.2 x, y⟫ < ε
  rw [Real.dist_eq, sub_zero] at hr
  rw [Real.dist_eq]
  have a1 := abs_le.mp (move r.1)
  have a2 := abs_le.mp (move r.2)
  have a3 := abs_lt.mp hr
  rw [abs_lt]
  constructor <;> linarith [a1.1,a1.2,a2.1,a2.2,a3.1,a3.2]

/-- One contractive symmetric semigroup is the norm limit along all fine meshes. -/
theorem exists_semigroup : ∃ T : ℝ → Space (vol P hℓ hT) →L[ℝ] Space (vol P hℓ hT),
    Semigroup T ∧ ∀ t > 0, Tendsto (fun p => heat P hℓ hT t p) fine (𝓝 (T t)) := by
  obtain ⟨q,hq,L,hL,hd⟩ := exists_resolvent P hℓ hT
  have hq0 : 0 < q := by linarith
  have hlim (t : ℝ) (ht : 0 < t) : ∃ A, Tendsto (fun p => heat P hℓ hT t p) fine (𝓝 A) :=
    norm_cauchy (heat_symm P hℓ hT t) (heat_cauchy P hℓ hT hq hL hd ht) (heat_tight P hℓ hT ht)
  choose T0 hT0 using hlim
  let T (t : ℝ) := if h : 0 < t then T0 t h else 0
  have hT' (t : ℝ) (ht : 0 < t) : Tendsto (fun p => heat P hℓ hT t p) fine (𝓝 (T t)) := by
    simp only [T, dite_eq_left ht]
    exact hT0 t ht
  have hn (t : ℝ) (ht : t > 0) (x : Space (vol P hℓ hT)) : ‖T t x‖ ≤ ‖x‖ :=
    le_of_tendsto (apply_tendsto (hT' t ht) x).norm
      (Eventually.of_forall fun p => heat_norm P hℓ hT ht p x)
  refine ⟨T, ⟨fun s hs t ht x => ?_, fun t ht x y => ?_, hn, fun x => ?_⟩, hT'⟩
  · have h1 : Tendsto (fun p => heat P hℓ hT s p (heat P hℓ hT t p x)) fine (𝓝 (T s (T t x))) := by
      have h2 := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Space (vol P hℓ hT))
        (F := Space (vol P hℓ hT))).continuous.tendsto (T s, T t x)
      exact h2.comp ((hT' s hs).prodMk_nhds (apply_tendsto (hT' t ht) x))
    refine tendsto_nhds_unique h1 ((apply_tendsto (hT' (s+t) (add_pos hs ht)) x).congr fun p => ?_)
    have hv := ringValid P hℓ hT p
    unfold heat heatOp
    rw [conj_comp _ hv]
    simp only [conj_apply, ContinuousLinearMap.comp_apply, flow_add hv]
  · exact tendsto_nhds_unique (((apply_tendsto (hT' t ht) x).inner tendsto_const_nhds).congr
      fun p => heat_symm P hℓ hT t p x y) (tendsto_const_nhds.inner (apply_tendsto (hT' t ht) y))
  · have small (t : ℝ) (ht : 0 < t) (y : Space (vol P hℓ hT)) :
        ‖T t (L y) - L y‖ ≤ 2*(q*t)*‖y‖ := by
      have h1 : Tendsto (fun p => heat P hℓ hT t p (res P hℓ hT hq p y)) fine (𝓝 (T t (L y))) := by
        have h2 := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Space (vol P hℓ hT))
          (F := Space (vol P hℓ hT))).continuous.tendsto (T t, L y)
        exact h2.comp ((hT' t ht).prodMk_nhds (apply_tendsto hL y))
      refine le_of_tendsto (h1.sub (apply_tendsto hL y)).norm (Eventually.of_forall fun p => ?_)
      have h3 := heat_small (slowSite P hℓ hT q p) (slowValid P hℓ hT hq p)
        (mul_pos hq0 ht).le y
      rw [slow_heat _ hq0] at h3
      exact h3
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨y,hy⟩ := hd.exists_dist_lt x (show 0 < ε/3 by positivity)
    refine ⟨ε/(3*(2*q*(‖y‖+1))), by positivity, fun {t} ht htd => ?_⟩
    rw [mem_Ioi] at ht
    rw [Real.dist_eq, sub_zero, abs_of_pos ht, lt_div_iff₀ (by positivity)] at htd
    have h1 := small t ht y
    have h2 : ‖T t x - T t (L y)‖ ≤ ‖x - L y‖ := by rw [← map_sub]; exact hn t ht _
    rw [dist_eq_norm] at hy
    have h3 := norm_add₃_le (a := T t x - T t (L y)) (b := T t (L y) - L y) (c := L y - x)
    rw [dist_eq_norm, show T t x - x = (T t x - T t (L y)) + (T t (L y) - L y) + (L y - x) by abel]
    rw [norm_sub_rev (L y) x] at h3
    have h4 : 2*(q*t)*‖y‖ ≤ ε/3 := by nlinarith [mul_pos hq0 ht, norm_nonneg y]
    linarith

end Ordered.Charts.RingHeat
end
