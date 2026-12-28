-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
public import QuarticField.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Threshold

def chi (p : Parameters) (m : ℝ) (n s : ℕ) :=
  susceptibility {p with mass := m, field := 0} n s

def spatialSecond (p : Parameters) (m : ℝ) (n s : ℕ) :=
  chi p m n s / (side s : ℝ)^3

/-- s = 2^j - 1 indexes the reference side 2^(j+1). -/
def refIndex (j : ℕ) : ℕ := 2^j - 1

theorem ref_side (j : ℕ) : (side (refIndex j) : ℝ) = 2^(j+1) := by
  have hp : 1 ≤ 2^j := Nat.one_le_two_pow
  simp [side, refIndex, Nat.sub_add_cancel hp, pow_succ, mul_comm]

theorem ref_tendsto : Tendsto (fun j => (side (refIndex j) : ℝ)) atTop atTop := by
  simp_rw [ref_side]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)

/-- The mesh threshold in these bounds may depend on the fixed side.
Only reference sides are needed to exclude two distinct accumulation points. -/
def hotCold (p : Parameters) (d : ℕ → ℝ) : Prop :=
  ∀ m τ : ℝ, 0 < τ → ∃ c C : ℝ, 0 < c ∧
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      (d n + τ ≤ m → chi p m n (refIndex j) ≤ C) ∧
      (m + τ ≤ d n → c ≤ spatialSecond p m n (refIndex j))

def fixedLimits (p : Parameters) : Prop :=
  ∀ m, ∀ᶠ j in atTop, ∃ v : ℝ,
    Tendsto (fun n => spatialSecond p m n (refIndex j)) atTop (𝓝 v)

theorem no_gap {p : Parameters} {d : ℕ → ℝ}
    (lim : fixedLimits p) (hc : hotCold p d)
    {σ ρ : ℕ → ℕ} (hs : Tendsto σ atTop atTop) (hr : Tendsto ρ atTop atTop)
    {a b : ℝ} (ha : Tendsto (d ∘ σ) atTop (𝓝 a))
    (hb : Tendsto (d ∘ ρ) atTop (𝓝 b)) : ¬ a < b := by
  intro h
  let m := (a+b)/2
  let τ := (b-a)/4
  have ht : 0 < τ := by unfold τ; linarith
  obtain ⟨c, C, hpos, estimates⟩ := hc m τ ht
  have large : ∀ᶠ j in atTop, C / (side (refIndex j) : ℝ)^3 < c := by
    have hd := (tendsto_const_nhds (x := C)).div_atTop
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp ref_tendsto)
    exact hd.eventually (gt_mem_nhds hpos)
  obtain ⟨j, hj, ⟨v, hv⟩, bounds⟩ := (large.and ((lim m).and estimates)).exists
  have hot : ∀ᶠ n in atTop, d (σ n) < m - τ :=
    ha.eventually (gt_mem_nhds (show a < m - τ by unfold m τ; linarith))
  have cold : ∀ᶠ n in atTop, m + τ < d (ρ n) :=
    hb.eventually (lt_mem_nhds (show m + τ < b by unfold m τ; linarith))
  have hu : v ≤ C / (side (refIndex j) : ℝ)^3 := by
    apply le_of_tendsto (hv.comp hs)
    filter_upwards [hs.eventually bounds, hot] with n hu' hn
    exact div_le_div_of_nonneg_right (hu'.1 (by linarith)) (by positivity)
  have hl : c ≤ v := by
    apply ge_of_tendsto (hv.comp hr)
    filter_upwards [hr.eventually bounds, cold] with n hl' hn
    exact hl'.2 hn.le
  exact hj.not_ge (hl.trans hu)

/-- The renormalized critical masses converge. No uniform-in-side fine
mesh assumption is used in this part of Section 7.3. -/
theorem limit_exists {p : Parameters} {d : ℕ → ℝ}
    (bd : ∃ M : ℝ, ∀ᶠ n in atTop, |d n| ≤ M)
    (lim : fixedLimits p) (hc : hotCold p d) :
    ∃ a : ℝ, Tendsto d atTop (𝓝 a) := by
  obtain ⟨M, hM⟩ := bd
  have mem : ∀ᶠ n in atTop, d n ∈ Icc (-M) M := hM.mono fun _ hn => abs_le.mp hn
  obtain ⟨a, _, σ, hs, ha⟩ := isCompact_Icc.tendsto_subseq' mem.frequently
  refine ⟨a, tendsto_of_subseq_tendsto ?_⟩
  intro u hu
  obtain ⟨b, _, ρ, hr, hb⟩ := isCompact_Icc.tendsto_subseq' (x := d ∘ u)
    (hu.eventually mem).frequently
  have hρ := hu.comp hr.tendsto_atTop
  have eq : a = b := le_antisymm
    (le_of_not_gt (no_gap lim hc hρ hs.tendsto_atTop hb ha))
    (le_of_not_gt (no_gap lim hc hs.tendsto_atTop hρ ha hb))
  rw [eq]
  exact ⟨ρ, hb⟩


/-- Finite-volume derivative inequality in the physical-spin convention,
with C absorbing the fixed coupling dependence. -/
def differential (p : Parameters) : Prop :=
  ∃ C : ℝ, ∀ (n s : ℕ) (m τ : ℝ), 0 < τ →
    τ ≤ 1 / chi p m n s + C / Real.sqrt (chi p m n s) +
      3 * (4 * p.coupling) * (spatialSecond p (m-τ) n s - spatialSecond p m n s)

/-- Vanishing of the critical mean square uniformly beyond a fixed
inner cube. The fine mesh threshold is independent of the large side. -/
def smallMean (p : Parameters) (d : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ, ∀ᶠ n in atTop, ∀ s ≥ s₀,
    spatialSecond p (d n) n s ≤ ε

def finiteSides (p : Parameters) : Prop :=
  ∀ (m : ℝ) (s : ℕ), ∃ C : ℝ, ∀ᶠ n in atTop, chi p m n s ≤ C

theorem finite_bound {p : Parameters} (hf : finiteSides p) (m : ℝ) (S : ℕ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s < S, chi p m n s ≤ C := by
  induction S with
  | zero => exact ⟨0, Eventually.of_forall fun _ _ hs => (Nat.not_lt_zero _ hs).elim⟩
  | succ S ih =>
    obtain ⟨A, ha⟩ := ih
    obtain ⟨B, hb⟩ := hf m S
    refine ⟨max A B, ?_⟩
    filter_upwards [ha, hb] with n hn hn'
    intro s hs
    rcases (Nat.lt_succ_iff.mp hs).eq_or_lt with rfl | h
    · exact le_max_of_le_right hn'
    · exact le_max_of_le_left (hn s h)

/-- Absorb the volume term in the derivative inequality. This uses no
assumption that the fixed-side hot estimates are uniform in the side. -/
theorem hot {p : Parameters} {d : ℕ → ℝ} {a m : ℝ} (ha : Tendsto d atTop (𝓝 a))
    (hder : differential p) (hsmall : smallMean p d) (hfin : finiteSides p)
    (hanti : ∀ n s, Antitone (fun t => chi p t n s))
    (hnn : ∀ t n s, 0 ≤ chi p t n s) (hm : a < m) : m ∈ hotMasses p := by
  let τ := (m-a)/2
  have ht : 0 < τ := by unfold τ; linarith
  have hc : 0 < 3 * (4 * p.coupling) := by have := p.positive; positivity
  obtain ⟨C, hd⟩ := hder
  obtain ⟨S, hs⟩ := hsmall (τ/2 / (3*(4*p.coupling))) (by positivity)
  obtain ⟨A, hA⟩ := finite_bound hfin m S
  have small : Tendsto (fun t : ℝ => 1/t + C/Real.sqrt t) atTop (𝓝 0) := by
    simpa using ((tendsto_id.const_div_atTop (1:ℝ)).add (Real.tendsto_sqrt_atTop.const_div_atTop C))
  obtain ⟨B, hB⟩ := eventually_atTop.1
    (small.eventually (gt_mem_nhds (show 0 < τ/2 by positivity)))
  have hl : ∀ᶠ n in atTop, d n < m - τ :=
    ha.eventually (gt_mem_nhds (by unfold τ; linarith))
  change ∃ C, ∀ᶠ n in atTop, ∀ s, chi p m n s ≤ C
  refine ⟨max A B, ?_⟩
  filter_upwards [hs, hA, hl] with n hn hn' hl'
  intro s
  rcases lt_or_ge s S with h | h
  · exact le_max_of_le_left (hn' s h)
  refine le_max_of_le_right (le_of_not_gt fun hbig => ?_)
  have vol : spatialSecond p (m-τ) n s - spatialSecond p m n s ≤
      spatialSecond p (d n) n s := by
    apply sub_le_iff_le_add.mpr
    exact le_add_of_le_of_nonneg
      (div_le_div_of_nonneg_right (hanti n s hl'.le) (by positivity))
      (div_nonneg (hnn _ _ _) (by positivity))
  have harr := (le_div_iff₀' hc).mp (vol.trans (hn s h))
  have hz := hB _ hbig.le
  linarith only [hz, harr, hd n s m τ ht]


/-- Critical finite-side lower bound. Quantification over the mesh
deliberately comes after the choice of side. -/
def criticalLower (p : Parameters) (d : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    c * (side (refIndex j) : ℝ) * Real.sqrt (side (refIndex j) : ℝ) ≤
      chi p (d n) n (refIndex j)

def massComparison (p : Parameters) (d : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ᶠ j in atTop, Tendsto
    (fun n => chi p (d n) n (refIndex j) - chi p a n (refIndex j)) atTop (𝓝 0)

theorem not_hot {p : Parameters} {d : ℕ → ℝ} {a m : ℝ}
    (lower : criticalLower p d) (comp : massComparison p d a)
    (hanti : ∀ n s, Antitone (fun t => chi p t n s))
    (hm : m ≤ a) : m ∉ hotMasses p := by
  rintro ⟨C, hC⟩
  obtain ⟨c, hc, hl⟩ := lower
  obtain ⟨j, hL, h1, hj, hlower⟩ :=
    ((ref_tendsto.eventually (eventually_gt_atTop ((C+1)/c))).and
      ((ref_tendsto.eventually (eventually_ge_atTop 1)).and (comp.and hl))).exists
  obtain ⟨n, hn, hc', hd⟩ :=
    (hC.and ((hj.eventually (gt_mem_nhds zero_lt_one)).and hlower)).exists
  have hc1 : C + 1 < c * (side (refIndex j) : ℝ) := (div_lt_iff₀' hc).mp hL
  have ht : 1 ≤ Real.sqrt (side (refIndex j) : ℝ) := by
    simpa using Real.sqrt_le_sqrt h1
  have hu := mul_le_mul_of_nonneg_left ht (show 0 ≤ c * (side (refIndex j) : ℝ) by positivity)
  have hmax : chi p a n (refIndex j) ≤ C := (hanti n _ hm).trans (hn _)
  linarith only [hu, hmax, hd, hc1, hc']

/-- The lattice-susceptibility conclusion of Theorem 7.1 conditional on
the estimates of Sections 3 and 7. Includes nonemptiness, a lower bound
and identification of the real infimum. -/
theorem identify {p : Parameters} {d : ℕ → ℝ}
    (bd : ∃ M : ℝ, ∀ᶠ n in atTop, |d n| ≤ M)
    (lim : fixedLimits p) (hc : hotCold p d) (hl : criticalLower p d)
    (cmp : ∀ a, Tendsto d atTop (𝓝 a) → massComparison p d a)
    (hder : differential p) (hsmall : smallMean p d) (hfin : finiteSides p)
    (hanti : ∀ n s, Antitone (fun t => chi p t n s))
    (hnn : ∀ t n s, 0 ≤ chi p t n s) :
    (hotMasses p).Nonempty ∧ BddBelow (hotMasses p) ∧
    hotMasses p = Ioi (criticalMass p) ∧ Tendsto d atTop (𝓝 (criticalMass p)) := by
  obtain ⟨a, ha⟩ := limit_exists bd lim hc
  have he : hotMasses p = Ioi a := by
    ext m
    exact ⟨fun h => lt_of_not_ge fun hm => not_hot hl (cmp a ha) hanti hm h,
      fun h => hot ha hder hsmall hfin hanti hnn h⟩
  have hi : criticalMass p = a := by
    rw [criticalMass, he]
    exact isGLB_Ioi.sInf_eq
  rw [hi, he]
  exact ⟨nonempty_Ioi, bddBelow_Ioi, rfl, ha⟩

end Threshold

end QuarticField
end
