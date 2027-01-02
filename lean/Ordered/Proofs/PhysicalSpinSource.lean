-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinPhysical

/-! What is required of the source comparison for the actual Gaussian
channel. Every signed source occurs for each strictly positive
decrement. At zero decrement we can use GHS directly. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set Filter LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open Ordered.TruePair

variable {I : Type} [Fintype I]

namespace Channel
variable (d : Channel I)

theorem surjective (ha : 0 < d.a) : Function.Surjective d.source := by
  intro f
  refine ⟨fun i => (f i - d.h i)/(Real.sqrt d.a * d.w i) - Real.sqrt d.a * d.mean i,?_⟩
  funext i
  have hp := mul_pos (Real.sqrt_pos.mpr ha) (d.volume_pos i)
  simp only [source,base,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sub_add_cancel,
    mul_div_cancel₀ _ hp.ne',add_sub_cancel]

theorem upper_iff (ha : 0 < d.a) : d.Upper ↔ d.DSS := by
  constructor
  · intro hu h
    obtain ⟨y,rfl⟩ := d.surjective ha h
    exact hu y
  · exact fun hd y => hd (d.source y)

theorem upper_zero (ha : d.a = 0) (hh : ∀ i, 0 ≤ d.h i)
    (hs : ∀ i j, d.J i j = d.J j i) : d.Upper := by
  let g : Mass.System I := ⟨d.J,d.l,d.bond_pos,hs,d.quartic⟩
  intro y i j
  have he : d.source y = d.h := by funext z; simp [source,ha]
  rw [K,he]
  exact (Mass.System.cov_le (g := g) (q := d.r) hh j i).2

end Channel

variable {w k r u : I → ℝ} {L : I → I → ℝ} {k₀ k₁ a₀ : ℝ}

/-- The mixed-sign case of DSS is necessary as well as sufficient
for the pointwise upper field of this specific posterior kernel. -/
theorem channel_iff (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (hk : ∀ i, 0 < k i) (r : I → ℝ) (h : ℝ) {a : ℝ} (ha : 0 < a) :
    (channel hw hL hk r h ha.le).Upper ↔ Mixed w k r L := by
  rw [Channel.upper_iff _ ha]
  exact ⟨fun d f _ _ => d f, dss_of_mixed hw hL hk⟩

/-- The reduced input is independent of the interpolation point. -/
def ofMixed (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (hk : ∀ i, 0 < k i) (hu : ∀ i, k i ≤ k₁)
    (hr : ∀ i, r i - u i ∈ Icc 0 a₀) (k₀ : ℝ)
    (hm : 0 < a₀ → Mixed w k r L) :
    PositiveField w k r L (pair w k r L) (pair w k u L) k₀ k₁ a₀ := by
  let h := lowMassField k₀ a₀
  refine physical hw hL hk hr ⟨third_lower hw hL hk hu (field_positive _ _).le r,?_⟩
  intro a ha
  let d := channel hw hL hk r h ha.1
  refine d.ofUpper ?_
  rcases ha.1.eq_or_lt with hz | hp
  · exact d.upper_zero hz.symm (field_pos hw (field_positive _ _).le) (bond_symm hL)
  · exact (channel_iff hw hL hk r h hp).mpr (hm (hp.trans_le ha.2))

section Magnetization

/-- Shift one site's source while observing another site's mean. -/
def shifted (w k r : I → ℝ) (L : I → I → ℝ) (f : I → ℝ)
    (i j : I) (t : ℝ) :=
  Field.m (bond w L) (quad w r L) (quart w k) (fun z => f z + t * Bulk.Pair.delta i z) j

def changeMean (w k r : I → ℝ) (L : I → I → ℝ) (f : I → ℝ)
    (i j : I) (t : ℝ) :=
  shifted w k r L f i j t - shifted w k r L f i j (-t)

/-- An alternative external inequality stated entirely in magnetizations.
Only one coordinate of the field is perturbed. -/
def FieldComparison (w k r : I → ℝ) (L : I → I → ℝ) : Prop :=
  ∀ f : I → ℝ, (∃ z, f z < 0) → (∃ z, 0 < f z) →
    ∀ i j t, 0 < t → changeMean w k r L f i j t ≤ changeMean w k r L 0 i j t

theorem response (hw : ∀ i, 0 < w i) (hk : ∀ i, 0 < k i)
    (r : I → ℝ) (L : I → I → ℝ) (f : I → ℝ) (i j : I) :
    HasDerivAt (changeMean w k r L f i j)
      (2 * Field.c (bond w L) (quad w r L) (quart w k) f i j) 0 := by
  let J := bond w L
  let q := quad w r L
  let l := quart w k
  let a := Tilt.single J q l f (quart_pos hw hk) i
  have ha : a.h 0 = f := by funext z; simp [a,Tilt.single]
  have hd : HasDerivAt (shifted w k r L f i j) (Field.c J q l f i j) 0 := by
    have he := a.deriv (Tilt.Poly.x j) 0
    change HasDerivAt (shifted w k r L f i j)
      (Field.c J q l (a.h 0) i j) 0 at he
    rwa [ha] at he
  have hn : HasDerivAt (shifted w k r L f i j) (Field.c J q l f i j) (-(0:ℝ)) := by
    rwa [neg_zero]
  simpa only [Function.comp_def,one_mul,mul_neg,mul_one,sub_neg_eq_add,two_mul]
    using! hd.sub (hn.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg)

theorem FieldComparison.mixed (d : FieldComparison w k r L)
    (hw : ∀ i, 0 < w i) (hk : ∀ i, 0 < k i) : Mixed w k r L := by
  intro f hf hg i j
  have h := response hw hk r L f i j
  have h₀ := response hw hk r L 0 i j
  have hz (g : I → ℝ) : changeMean w k r L g i j 0 = 0 := by simp [changeMean]
  have he := le_of_tendsto_of_tendsto h.tendsto_slope_zero_right
    h₀.tendsto_slope_zero_right (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [zero_add,hz,sub_zero,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (d f hf hg i j t ht) (inv_nonneg.mpr (le_of_lt ht)))
  have hs := Field.m_neg (bond w L) (quad w r L) (quart w k) (quart_pos hw hk) 0 i
  rw [neg_zero] at hs
  have hm : Field.m (bond w L) (quad w r L) (quart w k) 0 i = 0 := by linarith
  refine (le_of_mul_le_mul_left he zero_lt_two).trans_eq ?_
  rw [Field.c,hm,zero_mul,sub_zero]
  rfl

end Magnetization

/-- Graph-local version for the period data. Each source comparison
concerns just one of the two specified high-mass graphs. -/
theorem Endpoints.ofMixed [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2*N)]
    {ε b : ℝ} {c : Uniform} {a : GraphData N ε b w c} (e : Endpoints a)
    (h : Mixed (prodWeight N ε w) (fun z => a.lam z.2)
      (periodMass a N) (prodLapMat N ε a.space.lap))
    (h' : Mixed (prodWeight (2*N) ε w) (fun z => a.lam z.2)
      (periodMass a (2*N)) (prodLapMat (2*N) ε a.space.lap)) : PeriodInput a where
  small := e.first.trans (first_eq a)
  large := e.second.trans (second_eq a)
  first := dss_of_mixed (fun z => mul_pos a.step (a.first.vol z.2))
    (prodLapMat_is_GraphLaplacian a.first.length a.first.spatial)
    (fun z => a.first.coupling z.2) h
  second := dss_of_mixed (fun z => mul_pos a.step (a.second.vol z.2))
    (prodLapMat_is_GraphLaplacian a.second.length a.second.spatial)
    (fun z => a.second.coupling z.2) h'

end Ordered.PhysicalSpin
end
