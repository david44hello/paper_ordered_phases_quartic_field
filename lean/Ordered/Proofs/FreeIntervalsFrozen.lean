-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsProducts

/-! §§22–23. Freeze the profile at the left endpoint of each coarse cell.
The inner midpoint resolution may vary arbitrarily with the outer mesh. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings LineOperator

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}

section Grid
variable {a b : ℝ} {m i : ℕ}

def node (a b : ℝ) (m : ℕ) := edge a (width a b m)

@[simp] theorem node_zero (a b : ℝ) (m : ℕ) : node a b m 0 = a := edge_zero _ _
@[simp] theorem node_end (a b : ℝ) (m : ℕ) : node a b m (m+1) = b := edge_end _ _ _

theorem node_width (a b : ℝ) (m i : ℕ) :
    node a b m (i+1) - node a b m i = width a b m := by
  unfold node
  rw [edge_step]
  ring

theorem node_lt (h : a < b) (m i : ℕ) : node a b m i < node a b m (i+1) :=
  sub_pos.mp ((node_width a b m i).symm ▸ width_pos h m)

theorem node_mem (h : a < b) (hi : i < m+1) : node a b m i ∈ Icc a b :=
  cell_subset h hi ⟨le_rfl,(node_lt h m i).le⟩

theorem abs_cell {x y l r : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    |x-y| ≤ r-l := by
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

def nested (f : ℝ → ℝ → B) (a b : ℝ) (m n : ℕ) :=
  ∑ i ∈ Finset.range (m+1),
    sum (f (node a b m i)) (node a b m i) (node a b m (i+1)) n

omit [CompleteSpace B] in
theorem sum_error {f : ℝ → B} {x : B} {C : ℝ} (h : a < b)
    (hf : ∀ t ∈ Icc a b, ‖f t - x‖ ≤ C) (n : ℕ) :
    ‖sum f a b n - (b-a) • x‖ ≤ (b-a) * C := by
  let d := width a b n
  have hd : ((n+1 : ℕ):ℝ) * d = b-a := by unfold d width; field_simp
  have he : ∑ _i ∈ Finset.range (n+1), d • x = (b-a) • x := by
    rw [Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hd]
  rw [← he,sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _i ∈ Finset.range (n+1), d*C)
  · refine Finset.sum_le_sum fun i hi => ?_
    change ‖d • f _ - d • x‖ ≤ _
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (width_pos h n)]
    exact mul_le_mul_of_nonneg_left (hf _ (mid_mem h (Finset.mem_range.mp hi))) (width_pos h n).le
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,hd]

theorem nested_limit {f : ℝ → ℝ → B} (hf : Continuous (Function.uncurry f))
    (h : a < b) (n : ℕ → ℕ) :
    Tendsto (fun m => nested f a b m (n m)) atTop (𝓝 (∫ t in a..b, f t t)) := by
  let g := fun t => f t t
  have hg : Continuous g := hf.comp (continuous_id.prodMk continuous_id)
  have hw : Tendsto (width a b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine (tendsto_sum hg h).congr_dist ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let C := ε / 2 / (b-a)
  have hc : 0 < C := div_pos (half_pos hε) (sub_pos.mpr h)
  obtain ⟨δ,hδ,hc'⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hf.continuousOn (s := Icc a b ×ˢ Icc a b))) C hc
  filter_upwards [hw.eventually (gt_mem_nhds hδ)] with m hm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,dist_eq_norm,sum,nested,
    ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (norm_sum_le _ _) ?_
  apply lt_of_le_of_lt (b := ∑ _i ∈ Finset.range (m+1), width a b m*C)
  · apply Finset.sum_le_sum
    intro i hi
    let l := node a b m i
    let r := node a b m (i+1)
    let y := mid a (width a b m) i
    have hy : y ∈ Icc l r := ⟨(edge_le_mid a (width_pos h m) i).le,
      (mid_le_edge a (width_pos h m) i).le⟩
    have he : r-l = width a b m := node_width _ _ _ _
    have hy' := mid_mem h (Finset.mem_range.mp hi)
    have hl : l ∈ Icc l r := ⟨le_rfl,(node_lt h m i).le⟩
    have hbnd : ∀ t ∈ Icc l r, ‖f l t - g y‖ ≤ C := by
      intro t ht
      rw [← dist_eq_norm]
      apply (hc' (l,t) ⟨node_mem h (Finset.mem_range.mp hi),
        cell_subset h (Finset.mem_range.mp hi) ht⟩ (y,y) ⟨hy',hy'⟩ ?_).le
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact lt_of_le_of_lt (max_le (abs_cell hl hy) (abs_cell ht hy)) (he.trans_lt hm)
    have he' := sum_error (node_lt h m i) hbnd (n m)
    rw [node_width] at he'
    exact he'
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  calc
    _ = ε / 2 := by unfold C width; field_simp
    _ < ε := half_lt_self hε

end Grid

section Jensen

omit [IsProbabilityMeasure ν] in
theorem average_bound {I : Type} (s : Finset I) (z : I → Λ → ℝ) {w : ℝ}
    (hw : 0 ≤ w) (hs : (s.card : ℝ) * w = 1)
    (hm : ∀ i, Measurable (z i)) {p C : ℝ≥0∞} (hp : 1 ≤ p)
    (hc : ∀ i ∈ s, eLpNorm (fun x => Real.exp (z i x)) p ν ≤ C) :
    eLpNorm (fun x => Real.exp (∑ i ∈ s, w * z i x)) p ν ≤ C := by
  let F := fun i x => Real.exp (z i x)
  apply le_trans (b := eLpNorm (w • ∑ i ∈ s, F i) p ν)
  · have hmeas : Measurable (fun x => Real.exp (∑ i ∈ s, w * z i x)) :=
      (Finset.measurable_sum _ fun i _ => measurable_const.mul (hm i)).exp
    apply eLpNorm_mono_real hmeas.aestronglyMeasurable
    intro x
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Pi.smul_apply,Finset.sum_apply,
      smul_eq_mul,Finset.mul_sum]
    have hsum : ∑ _i ∈ s, w = 1 := by rw [Finset.sum_const,nsmul_eq_mul,hs]
    exact convexOn_exp.map_sum_le (fun _ _ => hw) hsum (fun i _ => mem_univ (z i x))
  rw [eLpNorm_const_smul]
  refine (mul_le_mul' le_rfl (eLpNorm_sum_le hp)).trans ?_
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum hc)).trans ?_
  have he : ‖w‖ₑ * (s.card:ℝ≥0∞) = 1 := by
    rw [Real.eNorm_of_nonneg hw,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hw,mul_comm,hs,ENNReal.ofReal_one]
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,he,one_mul]

def nestedAction (v : ℝ → ℝ → Λ → ℝ) (a b : ℝ) (m n : ℕ) (x : Λ) :=
  ∑ i ∈ Finset.range (m+1),
    action (v (node a b m i)) (node a b m i) (node a b m (i+1)) n x

variable {a b : ℝ} {v : ℝ → ℝ → Λ → ℝ}

omit [IsProbabilityMeasure ν] in
theorem nested_bound (h : a < b) (m n : ℕ) {p C : ℝ≥0∞} (hp : 1 ≤ p)
    (hm : ∀ s t, Measurable (v s t))
    (hc : ∀ s ∈ Icc a b, ∀ t, eLpNorm (fun x => Real.exp (-(b-a) * v s t x)) p ν ≤ C) :
    eLpNorm (fun x => Real.exp (-nestedAction v a b m n x)) p ν ≤ C := by
  let T := node a b m
  let z := fun (ij : ℕ × ℕ) x => -(b-a) *
    v (T ij.1) (mid (T ij.1) (width (T ij.1) (T (ij.1+1)) n) ij.2) x
  let w := ((m+1 : ℕ):ℝ)⁻¹ * ((n+1 : ℕ):ℝ)⁻¹
  let s := Finset.range (m+1) ×ˢ Finset.range (n+1)
  have hs : (s.card:ℝ) * w = 1 := by
    simp only [s,Finset.card_product,Finset.card_range,Nat.cast_mul,w]
    field_simp
  have he (x : Λ) : -nestedAction v a b m n x = ∑ ij ∈ s, w * z ij x := by
    rw [nestedAction,← Finset.sum_neg_distrib,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [action,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hd : width (T i) (T (i+1)) n =
        width a b m / ((n+1 : ℕ):ℝ) := by unfold T; rw [width,node_width]
    simp only [z,T,w]
    unfold T at hd
    rw [hd]
    unfold width
    ring
  simp_rw [he]
  refine average_bound s z (by unfold w; positivity) hs
    (fun i => measurable_const.mul (hm _ _)) hp ?_
  exact fun i hi => hc _ (node_mem h (Finset.mem_range.mp (Finset.mem_product.mp hi).1)) _

end Jensen

end Ordered.MeridianApprox.FreeIntervals
end
