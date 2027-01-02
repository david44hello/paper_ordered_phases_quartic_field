-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatChart
public import Aesop.Main
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-!
# Centered coordinate cells of the product ring
Time and longitude
wrap at zero. Meridian labels are the original half-offset centers.
Endpoints are assigned consistently using half-open intervals.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Ordered.Charts

namespace AxisCells

/-- Representatives outside the fundamental interval have zero mass.
Choose the representative 0 there. -/
def rep (T x : ℝ) := if x ∈ Ico 0 T then x else 0
def count (T : ℝ) (N : ℕ) (x : ℝ) := ⌊rep T x / (T / N) + 1/2⌋₊
def tick (T : ℝ) (N : ℕ) (x : ℝ) := (count T N x : ZMod N)
def band (T : ℝ) (n : ℕ) [NeZero n] (x : ℝ) :=
  Fin.ofNat n ⌊rep T x / (T / n)⌋₊

variable {T : ℝ} {N : ℕ} [NeZero N]

lemma rep_mem (hT : 0 < T) (x : ℝ) : rep T x ∈ Ico 0 T := by
  unfold rep
  split
  · assumption
  · exact ⟨le_rfl, hT⟩

lemma rep_eq {x : ℝ} (hx : x ∈ Ico 0 T) : rep T x = x := ite_eq_left hx

lemma rep_measurable (T : ℝ) : Measurable (rep T) :=
  Measurable.ite measurableSet_Ico measurable_id measurable_const

omit [NeZero N] in
theorem tick_measurable (T : ℝ) (N : ℕ) (j : ZMod N) :
    MeasurableSet {x | tick T N x = j} := by
  have hm : Measurable (count T N) := by
    have := rep_measurable T
    unfold count
    fun_prop
  exact hm (show MeasurableSet {k : ℕ | (k : ZMod N) = j} from .of_discrete)

theorem band_measurable (T : ℝ) (N : ℕ) [NeZero N] (j : Fin N) :
    MeasurableSet {x | band T N x = j} := by
  have hm : Measurable (fun x => ⌊rep T x / (T / N)⌋₊) := by
    have := rep_measurable T
    fun_prop
  exact hm (show MeasurableSet {k : ℕ | Fin.ofNat N k = j} from .of_discrete)

theorem step (hT : 0 < T) (N : ℕ) [NeZero N] :
    0 < T/N ∧ T/N ≤ T ∧ N*(T/N) = T := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (NeZero.pos N)
  have hp : (0:ℝ) < N := by linarith
  exact ⟨div_pos hT hp,div_le_self hT.le hn,mul_div_cancel₀ _ hp.ne'⟩

theorem band_cell (hT : 0 < T) (i : Fin N) :
    {x | band T N x = i} ∩ Ico 0 T =
      Ico (i.val * (T/N)) ((i.val+1 : ℝ)*(T/N)) := by
  obtain ⟨hp,-,he⟩ := step hT N
  have hu : (i.val:ℝ)+1 ≤ N := by exact_mod_cast i.isLt
  ext x
  have hm (hx : x ∈ Ico 0 T) :
      band T N x = i ↔ x ∈ Ico (i.val * (T/N)) ((i.val+1:ℝ)*(T/N)) := by
    have hn : ⌊x/(T/N)⌋₊ < N := (Nat.floor_lt (div_nonneg hx.1 hp.le)).mpr
      ((div_lt_iff₀ hp).mpr (hx.2.trans_eq he.symm))
    rw [band, rep_eq hx, Fin.ext_iff]
    change (⌊x/(T/N)⌋₊ % N = i.val) ↔ _
    rw [Nat.mod_eq_of_lt hn, Nat.floor_eq_iff (div_nonneg hx.1 hp.le),
      le_div_iff₀ hp, div_lt_iff₀ hp]
    rfl
  constructor
  · exact fun h => (hm h.2).mp h.1
  · intro hx
    have hd : x ∈ Ico 0 T := ⟨(by positivity : 0 ≤ i.val*(T/N)).trans hx.1,
      hx.2.trans_le ((mul_le_mul_of_nonneg_right hu hp.le).trans_eq he)⟩
    exact ⟨(hm hd).mpr hx, hd⟩

theorem count_bounds (hT : 0 < T) (N : ℕ) [NeZero N] (x : ℝ) :
    count T N x ≤ N ∧
    |rep T x - count T N x * (T/N)| ≤ T/N/2 := by
  obtain ⟨hp,-,he⟩ := step hT N
  obtain ⟨hx,hu⟩ := rep_mem hT x
  have hs : 0 ≤ rep T x / (T/N) + 1/2 := by positivity
  have hlo := Nat.floor_le hs
  have hhi := Nat.lt_floor_add_one (rep T x / (T/N) + 1/2)
  change (count T N x:ℝ) ≤ _ at hlo
  change _ < (count T N x:ℝ) + 1 at hhi
  have h1 := mul_le_mul_of_nonneg_right hlo hp.le
  have h2 := mul_lt_mul_of_pos_right hhi hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne'] at h1 h2
  constructor
  · by_contra! hn
    have h3 : (N:ℝ)+1 ≤ count T N x := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right h3 hp.le]
  · rw [abs_le]
    constructor <;> linarith

lemma index_eq (hT : 0 < T) (N : ℕ) [NeZero N] (x : ℝ) :
    (tick T N x).val = count T N x ∨
    (count T N x = N ∧ (tick T N x).val = 0) := by
  rw [tick, ZMod.val_natCast]
  rcases (count_bounds hT N x).1.eq_or_lt with e | e
  · right; simp [e]
  · left; exact Nat.mod_eq_of_lt e

lemma count_iff (hT : 0 < T) (N : ℕ) [NeZero N] (k : ℕ) {x : ℝ} (hx : x ∈ Ico 0 T) :
    count T N x = k ↔
      x ∈ Ico ((k:ℝ)*(T/N)-T/N/2) ((k:ℝ)*(T/N)+T/N/2) := by
  have hp := (step hT N).1
  have hx0 := hx.1
  rw [count, rep_eq hx, Nat.floor_eq_iff (by positivity), mem_Ico]
  rw [← sub_le_iff_le_add, ← lt_sub_iff_add_lt, le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem tick_cell (hT : 0 < T) (j : ZMod N) (hj : j ≠ 0) :
    {x | tick T N x = j} ∩ Ico 0 T =
    Ico (j.val*(T/N)-T/N/2) (j.val*(T/N)+T/N/2) := by
  obtain ⟨hp,-,he⟩ := step hT N
  have hj0 : j.val ≠ 0 := by simpa using hj
  have hlu : 1 ≤ (j.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
  have hhi : (j.val:ℝ) + 1 ≤ N := by exact_mod_cast ZMod.val_lt j
  ext x
  constructor
  · rintro ⟨hx,ht⟩
    apply (count_iff hT N _ ht).mp
    change tick T N x = j at hx
    rcases index_eq hT N x with h | ⟨-,h⟩
    · rw [← hx]; exact h.symm
    · rw [hx] at h; contradiction
  · intro hx
    have ht : x ∈ Ico 0 T := by
      constructor
      · linarith [hx.1, mul_le_mul_of_nonneg_right hlu hp.le]
      · linarith [hx.2, mul_le_mul_of_nonneg_right hhi hp.le]
    exact ⟨by rw [mem_ofPred, tick, (count_iff hT N _ ht).mpr hx, ZMod.natCast_zmod_val],ht⟩

theorem tick_zero (hT : 0 < T) (N : ℕ) [NeZero N] :
    {x | tick T N x = 0} ∩ Ico 0 T =
      Ico 0 (T/N/2) ∪ Ico (T-T/N/2) T := by
  obtain ⟨hp,hl,he⟩ := step hT N
  ext x
  constructor
  · rintro ⟨hx,ht⟩
    change tick T N x = 0 at hx
    rcases index_eq hT N x with h | ⟨h,-⟩
    · rw [hx, ZMod.val_zero] at h
      have hi := (count_iff hT N 0 ht).mp h.symm
      exact Or.inl ⟨ht.1, by simpa using hi.2⟩
    · have hi := (count_iff hT N N ht).mp h
      exact Or.inr ⟨by simpa [he] using hi.1,ht.2⟩
  · intro hx
    rcases hx with hx | hx
    · have ht : x ∈ Ico 0 T := ⟨hx.1, by linarith [hx.2]⟩
      have hz := (count_iff hT N 0 ht).mpr (by
        simp only [mem_Ico, Nat.cast_zero, zero_mul]; constructor <;> linarith [hx.1,hx.2])
      exact ⟨by simp [tick,hz],ht⟩
    · have ht : x ∈ Ico 0 T := ⟨by linarith [hx.1],hx.2⟩
      have hz := (count_iff hT N N ht).mpr (by
        rw [he]; constructor <;> linarith [hx.1,hx.2])
      exact ⟨by simp [tick,hz],ht⟩

theorem tick_length (hT : 0 < T) (j : ZMod N) :
    volume.real ({x | tick T N x = j} ∩ Ico 0 T) = T / N := by
  obtain ⟨hp,hl,-⟩ := step hT N
  by_cases hj : j = 0
  · subst j
    have hd : Disjoint (Ico 0 (T/N/2)) (Ico (T-T/N/2) T) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2,h2.1]
    rw [tick_zero hT, measureReal_union hd measurableSet_Ico,
      Real.volume_real_Ico_of_le (by linarith), Real.volume_real_Ico_of_le (by linarith)]
    ring
  · rw [tick_cell hT j hj, Real.volume_real_Ico_of_le (by linarith)]
    ring

end AxisCells

namespace AxisCells

variable {T : ℝ}

/-- The nearest lift of a sampled center lies in the closed period.
At the seam the lift T and the center 0 have equal values for every
periodic function. -/
theorem nearest (hT : 0 < T) (N : ℕ) [NeZero N] {x : ℝ} (hx : x ∈ Ico 0 T)
    (f : ℝ → ℝ) (hf : Function.Periodic f T) :
    ∃ t ∈ Icc 0 T, |x-t| ≤ T/N/2 ∧ f t = f ((tick T N x).val * (T/N)) := by
  obtain ⟨ha, hb⟩ := count_bounds hT N x
  obtain ⟨hp, -, he⟩ := step hT N
  rw [rep_eq hx] at hb
  refine ⟨count T N x * (T/N), ⟨by positivity, ?_⟩, hb, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hp.le).trans_eq he
  · rcases index_eq hT N x with h | ⟨h,h'⟩
    · rw [h]
    · rw [h, he, h', Nat.cast_zero, zero_mul]
      simpa using hf 0

theorem center_limit (hT : 0 < T) {N : ℕ → ℕ} [∀ r, NeZero (N r)]
    (hN : Tendsto N atTop atTop) (x : ℝ) :
    Tendsto (fun r => (tick T (N r) x).val * (T/N r)) atTop (𝓝 (rep T x)) := by
  have hm := rep_mem hT x
  have ht : Tendsto (fun r => T/N r) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat T).comp hN
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have h0 : 0 < T - rep T x := sub_pos.mpr hm.2
  filter_upwards [ht.eventually (gt_mem_nhds (lt_min h0 hδ))] with r hr
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hr
  have hu := (count_bounds hT (N r) x).2
  rcases index_eq hT (N r) x with he | ⟨he,-⟩
  · rw [Real.dist_eq, he, abs_sub_comm]
    linarith
  · rw [he, (step hT (N r)).2.2] at hu
    linarith [(abs_le.mp hu).1]

end AxisCells

end Ordered.Charts
