-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFrame
public import Ordered.Proofs.ScaleWindowSeries
public import Ordered.Proofs.ScaleWindowJump
public import Ordered.Proofs.ScaleHeat

/-! The hypotheses of the row lemma and the near mass of any walk. At fixed volume `RowInput.of_volume` supplies the field `reference`. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal


/-- The hypotheses at one finite graph. The distance ρ may be a distance in one direction only,
for instance the time distance on the ring graph. Near pairs have distance at most r₁. Above the
mesh scale η₀ the walk is in a set of width η with probability at most Mη/√u at time u. -/
structure RowInput {I : Type} [Fintype I] (w : I → ℝ) (L : I → I → ℝ) (T : ℝ → I → I → ℝ)
    (A V M r₁ η₀ : ℝ) (K ρ : I → I → ℝ) : Prop where
  heat : MarkovHeatSemigroup w L T A
  volume : ∑ i, w i ≤ V
  symm : ∀ i j, K j i = K i j
  dist_nonneg : ∀ i j, 0 ≤ ρ i j
  dist_self : ∀ i, ρ i i = 0
  dist_symm : ∀ i j, ρ j i = ρ i j
  triangle : ∀ i j l, ρ i l ≤ ρ i j + ρ j l
  bounded : ∀ i j, ρ i j ≤ r₁ → |K i j - freeResolvent T 1 i j| ≤ M
  regular : ∀ i j, ρ i j ≤ r₁ →
    |(K i j - freeResolvent T 1 i j) - (K i i - freeResolvent T 1 i i)| ≤
      M * Real.sqrt (∑ l, w l * (freeResolvent T 1 i l - freeResolvent T 1 j l)^2)
  walk : ∀ s ∈ Ioc (0:ℝ) 1, ∀ i, ∑ j, w j * T s i j * ρ i j ^ 2 ≤ M * s
  near : ∀ u ∈ Ioc (0:ℝ) 1, ∀ η ∈ Icc η₀ 1, ∀ i l,
    ∑ j, (if ρ i j ≤ η then w j * T u l j else 0) ≤ M * η / Real.sqrt u
  /-- The reference kernel is itself a resolvent. This excludes a constant difference K - C. -/
  reference : ∀ η ∈ Icc η₀ r₁, ∀ i,
    ∑ j, (if ρ i j ≤ η then w j * |K i j| else 0) ≤ M * η

namespace RowInput
open ScaleEvolution

variable {I : Type} [Fintype I] {w : I → ℝ} {L : I → I → ℝ} {T : ℝ → I → I → ℝ}
  {A V M r₁ η₀ η : ℝ} {K ρ : I → I → ℝ}

/-- The weights of the sites near a center. -/
def close (w : I → ℝ) (ρ : I → I → ℝ) (η : ℝ) (i j : I) : ℝ := if ρ i j ≤ η then w j else 0

omit [Fintype I] in
lemma close_mul (w : I → ℝ) (ρ : I → I → ℝ) (η : ℝ) (i j : I) (x : ℝ) :
    close w ρ η i j * x = if ρ i j ≤ η then w j * x else 0 := by
  unfold close
  split <;> simp

lemma close_nonneg (h : MarkovHeatSemigroup w L T A) (ρ : I → I → ℝ) (η : ℝ) (i j : I) :
    0 ≤ close w ρ η i j := by
  unfold close
  split
  · exact (h.hω j).le
  · exact le_rfl

lemma close_le (h : MarkovHeatSemigroup w L T A) (ρ : I → I → ℝ) (η : ℝ) (i j : I) :
    close w ρ η i j ≤ w j := by
  unfold close
  split
  · exact le_rfl
  · exact (h.hω j).le

/-- Exchange a near set and a step of the walk. -/
lemma step_bound (h : MarkovHeatSemigroup w L T A) {i : I} {c : ℝ}
    (hn : ∀ l, ∑ j, close w ρ η i j * T 1 l j ≤ c) {t : ℝ} (ht : 1 ≤ t) (l : I) :
    ∑ j, close w ρ η i j * T t l j ≤ c := by
  have hs := sub_nonneg.mpr ht
  calc
    _ = ∑ u, w u * T (t-1) l u * ∑ j, close w ρ η i j * T 1 u j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hh := h.semi (t-1) hs 1 zero_le_one l j
      rw [sub_add_cancel] at hh
      rw [← hh,Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ ∑ u, w u * T (t-1) l u * c := Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (hn u) (mul_nonneg (h.hω u).le (h.nonneg _ hs l u))
    _ = c := by rw [← Finset.sum_mul,h.markov _ hs l,one_mul]

/-- At fixed volume the near set itself is small. -/
lemma close_volume (h : MarkovHeatSemigroup w L T A) (hV : ∑ i, w i ≤ V) {i : I} {c : ℝ}
    (hc : 0 ≤ c) (hn : ∀ l, ∑ j, close w ρ η i j * T 1 l j ≤ c) :
    ∑ j, close w ρ η i j ≤ V * c := by
  calc
    _ = ∑ l, w l * ∑ j, close w ρ η i j * T 1 l j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [← mul_one (close w ρ η i j),← h.markov 1 zero_le_one j,Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h.symm 1 zero_le_one j l]
      ring
    _ ≤ ∑ l, w l * c := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hn l) (h.hω l).le
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hV hc

/-- The near mass of one heat slice, for any center and any walk with the near bound. -/
lemma slice_near (h : MarkovHeatSemigroup w L T A) (hM : 0 ≤ M) (h0 : 0 < η) {i : I}
    (hn : ∀ u ∈ Ioc (0:ℝ) 1, ∀ l, ∑ j, close w ρ η i j * T u l j ≤ M*η/Real.sqrt u) (n : ℕ) (l : I) :
    ∑ j, close w ρ η i j * Windows.slice T n l j ≤ 4 * M * η * Scale.radius n := by
  have hr := Scale.radius_pos n
  have hi (j : I) : IntegrableOn (fun t => close w ρ η i j * (Real.exp (-t)*T t l j))
      (Windows.window n) := (Windows.integrable h n l j).const_mul _
  have hc {t : ℝ} (ht : t ∈ Windows.window n) :
      ∑ j, close w ρ η i j * T t l j ≤ M*η/Scale.radius n := by
    rcases le_or_gt t 1 with h2 | h2
    · refine (hn t ⟨mem_Ioi.mp (Windows.subset n ht),h2⟩ l).trans ?_
      have hs : Scale.radius n ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (Windows.Size.lower ht).le
      gcongr
    · have hh := step_bound h (fun l => hn 1 ⟨zero_lt_one,le_rfl⟩ l) h2.le l
      rw [Real.sqrt_one] at hh
      refine hh.trans ?_
      have := Scale.radius_le_one n
      gcongr
  calc
    _ = ∫ t in Windows.window n, ∑ j, close w ρ η i j * (Real.exp (-t)*T t l j) := by
      rw [Thermal.setIntegral_finset_sum_fn _ fun j _ => hi j]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    _ ≤ ∫ t in Windows.window n, Real.exp (-t)*(M*η/Scale.radius n) := by
      refine setIntegral_mono_on (Thermal.integrableOn_finset_sum_fn _ fun j _ => hi j)
        ((Windows.Size.exp_integrable n).mul_const _) (Windows.measurable n) fun t ht => ?_
      have he : ∑ j, close w ρ η i j * (Real.exp (-t)*T t l j) =
          Real.exp (-t)*∑ j, close w ρ η i j * T t l j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [he]
      exact mul_le_mul_of_nonneg_left (hc ht) (Real.exp_pos _).le
    _ ≤ 4*Scale.radius n^2*(M*η/Scale.radius n) := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (Windows.Size.mass n) (by positivity)
    _ = _ := by field_simp

lemma radius_sum (N : ℕ) : ∑ n ∈ Finset.range N, Scale.radius n ≤ 2 - 2*Scale.radius N := by
  induction N with
  | zero => norm_num [Scale.radius]
  | succ N ih =>
    have he : Scale.radius N = 2*Scale.radius (N+1) := by
      unfold Scale.radius
      rw [pow_succ]
      ring
    rw [Finset.sum_range_succ]
    linarith

/-- The near row of the resolvent. -/
lemma resolvent_near (h : MarkovHeatSemigroup w L T A) (hM : 0 ≤ M) (h0 : 0 < η) {i : I}
    (hn : ∀ u ∈ Ioc (0:ℝ) 1, ∀ l, ∑ j, close w ρ η i j * T u l j ≤ M*η/Real.sqrt u) (l : I) :
    ∑ j, close w ρ η i j * freeResolvent T 1 l j ≤ 8 * M * η := by
  have hs : HasSum (fun n => ∑ j, close w ρ η i j * Windows.slice T n l j)
      (∑ j, close w ρ η i j * freeResolvent T 1 l j) :=
    hasSum_sum fun j _ => (Windows.series h l j).mul_left _
  refine le_of_tendsto' hs.tendsto_sum_nat fun N => ?_
  calc
    _ ≤ ∑ n ∈ Finset.range N, 4*M*η*Scale.radius n :=
      Finset.sum_le_sum fun n _ => slice_near h hM h0 hn n l
    _ ≤ 4*M*η*2 := by
      rw [← Finset.mul_sum]
      have := radius_sum N
      have := Scale.radius_pos N
      gcongr
      linarith
    _ = _ := by ring

/-- At fixed volume the near row of K follows from the other fields. -/
theorem of_volume (hM : 0 ≤ M) (hr : r₁ ≤ 1) (h0 : 0 < η₀)
    (heat : MarkovHeatSemigroup w L T A) (volume : ∑ i, w i ≤ V)
    (symm : ∀ i j, K j i = K i j) (dist_nonneg : ∀ i j, 0 ≤ ρ i j) (dist_self : ∀ i, ρ i i = 0)
    (dist_symm : ∀ i j, ρ j i = ρ i j) (triangle : ∀ i j l, ρ i l ≤ ρ i j + ρ j l)
    (bounded : ∀ i j, ρ i j ≤ r₁ → |K i j - freeResolvent T 1 i j| ≤ M)
    (regular : ∀ i j, ρ i j ≤ r₁ →
      |(K i j - freeResolvent T 1 i j) - (K i i - freeResolvent T 1 i i)| ≤
        M * Real.sqrt (∑ l, w l * (freeResolvent T 1 i l - freeResolvent T 1 j l)^2))
    (walk : ∀ s ∈ Ioc (0:ℝ) 1, ∀ i, ∑ j, w j * T s i j * ρ i j ^ 2 ≤ M * s)
    (near : ∀ u ∈ Ioc (0:ℝ) 1, ∀ η ∈ Icc η₀ 1, ∀ i l,
      ∑ j, (if ρ i j ≤ η then w j * T u l j else 0) ≤ M * η / Real.sqrt u) :
    RowInput w L T A V (9*M+V*M^2) r₁ η₀ K ρ := by
  have hV : 0 ≤ V := (Finset.sum_nonneg fun i _ => (heat.hω i).le).trans volume
  have hle : M ≤ 9*M+V*M^2 := by
    have : 0 ≤ V*M^2 := by positivity
    linarith
  refine ⟨heat,volume,symm,dist_nonneg,dist_self,dist_symm,triangle,
    fun i j hj => (bounded i j hj).trans hle,
    fun i j hj => (regular i j hj).trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)),
    fun s hs i => (walk s hs i).trans (mul_le_mul_of_nonneg_right hle hs.1.le),
    fun u hu η hη i l => (near u hu η hη i l).trans ?_,fun η hη i => ?_⟩
  · have := h0.le.trans hη.1
    gcongr
  have hη0 := h0.trans_le hη.1
  have hn : ∀ u ∈ Ioc (0:ℝ) 1, ∀ l, ∑ j, close w ρ η i j * T u l j ≤ M*η/Real.sqrt u :=
    fun u hu l => by simpa only [close_mul] using near u hu η ⟨hη.1,hη.2.trans hr⟩ i l
  have hv : ∑ j, close w ρ η i j ≤ V*(M*η) := close_volume heat volume (by positivity) fun l => by
    simpa only [Real.sqrt_one,div_one] using hn 1 ⟨zero_lt_one,le_rfl⟩ l
  calc
    _ ≤ ∑ j, (close w ρ η i j * freeResolvent T 1 i j + close w ρ η i j * M) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [close_mul,close_mul]
      split
      · rename_i hj
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (heat.hω j).le
        have ht := abs_add_le (freeResolvent T 1 i j) (K i j-freeResolvent T 1 i j)
        rw [add_sub_cancel,abs_of_nonneg (freeResolvent_nonneg heat i j)] at ht
        exact ht.trans (add_le_add_right (bounded i j (hj.trans hη.2)) _)
      · simp
    _ ≤ 8*M*η+V*(M*η)*M := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul]
      exact add_le_add (resolvent_near heat hM hη0 hn i) (mul_le_mul_of_nonneg_right hv hM)
    _ ≤ _ := by nlinarith [mul_nonneg hM hη0.le]

end RowInput

end Ordered.Profile.Built
end
