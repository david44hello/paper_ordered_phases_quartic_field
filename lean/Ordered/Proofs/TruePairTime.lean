-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairCost
public import Ordered.Proofs.Scale

/-! Control of the entire time block by the endpoint and an integral
of derivative costs. The unit interval parametrizes s = a + ta. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block

open Function

def unit : Measure ℝ := volume.restrict (Ioc 0 1)

instance unit_prob : IsProbabilityMeasure unit := by
  constructor
  simp [unit,Real.volume_Ioc]

lemma ae_unit : ∀ᵐ t ∂unit, t ∈ Icc (0:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h

variable {I Ω : Type} [Fintype I] {g : Model I} {p : Heat g}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {a m : ℝ}

lemma average_cost {Z : ℝ → Ω → ℝ}
    (hm : Measurable (uncurry Z)) (hn : ∀ t ∈ Icc 0 1, ∀ ω, 0 ≤ Z t ω)
    (hi : ∀ t ∈ Icc 0 1, Integrable (Z t) μ)
    (hb : ∀ t ∈ Icc 0 1, (∫ ω, Z t ω ∂μ) ≤ m) :
    Integrable (fun ω => ∫ t, Z t ω ∂unit) μ ∧
      (∫ ω, ∫ t, Z t ω ∂unit ∂μ) ≤ m := by
  have hprod : Integrable (uncurry Z) (unit.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_unit.mono fun t ht => hi t ht,?_⟩
    refine Integrable.of_bound hm.aestronglyMeasurable.norm.integral_prod_right' m ?_
    filter_upwards [ae_unit] with t ht
    simp only [uncurry,Real.norm_eq_abs,abs_of_nonneg (hn t ht _)]
    rw [abs_of_nonneg (integral_nonneg (fun x => hn t ht x))]
    exact hb t ht
  refine ⟨hprod.integral_prod_right,?_⟩
  rw [← integral_integral_swap hprod]
  simpa only [uncurry,integral_const,probReal_univ,one_smul] using!
    integral_mono_ae hprod.integral_prod_left (integrable_const m)
      (ae_unit.mono fun t ht => hb t ht)

/-- Jensen on the entire unit interval after extending the derivative
by zero beyond the observation time. -/
lemma integral_cost (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {x : ℝ → I → ℝ} (hx : ContinuousOn x (Icc 0 1)) :
    p.cost a (∫ r in (0:ℝ)..t, x r) ≤ ∫ r, p.cost a (x r) ∂unit := by
  let F := (Ioc 0 t).indicator x
  have xi : Integrable x unit := hx.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have xf : Integrable F unit := xi.indicator measurableSet_Ioc
  have hi : Integrable (fun r => p.cost a (x r)) unit :=
    ((p.cost_cont a).comp_continuousOn hx).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : p.cost a ∘ F = (Ioc 0 t).indicator (fun r => p.cost a (x r)) := by
    funext r
    by_cases h : r ∈ Ioc 0 t
    · simp [F,h]
    · simp [F,h,Heat.cost]
  have hf : Integrable (p.cost a ∘ F) unit := he.symm ▸ hi.indicator measurableSet_Ioc
  have hav := (p.cost_convex ha).map_integral_le (p.cost_cont a).continuousOn isClosed_univ
    (ae_of_all _ fun r => mem_univ (F r)) xf hf
  have heq : (∫ r, F r ∂unit) = ∫ r in (0:ℝ)..t, x r := by
    rw [intervalIntegral.integral_of_le ht.1]
    unfold F unit
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_right ht.2)]
  rw [← heq]
  refine hav.trans (integral_mono hf hi fun r => ?_)
  change p.cost a (F r) ≤ p.cost a (x r)
  by_cases h : r ∈ Ioc 0 t
  · simp [F,h]
  · rw [show F r = 0 from indicator_of_notMem h _]
    simpa [Heat.cost] using p.cost_pos ha (x r)

/-- A uniform integrable majorant on a block. -/
def OnBlock (p : Heat g) (μ : Measure Ω) (a m : ℝ) (Y : ℝ → Ω → I → ℝ) :=
  ∃ B : Ω → ℝ, Integrable B μ ∧ (∀ ω, 0 ≤ B ω) ∧
    (∀ ω, ∀ s ∈ Icc a (2*a), p.cost a (Y s ω) ≤ B ω) ∧ (∫ ω, B ω ∂μ) ≤ m * a^32

theorem of_derivative (ha : 0 < a) {Y : ℝ → Ω → I → ℝ}
    {x d : ℝ → ℝ → Ω → I → ℝ} {B : Ω → ℝ} {Z : ℝ → Ω → ℝ} {m₀ m₁ : ℝ}
    (hb : Integrable B μ) (hb0 : ∀ ω, 0 ≤ B ω) (hb' : (∫ ω, B ω ∂μ) ≤ m₀ * a^32)
    (hm : Measurable (uncurry Z)) (hn : ∀ t ∈ Icc 0 1, ∀ ω, 0 ≤ Z t ω)
    (hi : ∀ t ∈ Icc 0 1, Integrable (Z t) μ)
    (hz : ∀ t ∈ Icc 0 1, (∫ ω, Z t ω ∂μ) ≤ m₁ * a^32)
    (hw : ∀ ω, Integrable (fun t => Z t ω) unit)
    (hpath : ∀ s ∈ Icc a (2*a), ∀ ω,
      x s ((s-a)/a) ω = Y s ω ∧ p.cost a (x s 0 ω) ≤ B ω ∧
      ContinuousOn (fun t => d s t ω) (Icc 0 1) ∧
      ∀ t ∈ Icc 0 1, HasDerivAt (fun r => x s r ω) (d s t ω) t ∧ p.cost a (d s t ω) ≤ Z t ω) :
    OnBlock p μ a (2^128*(m₀+m₁)) Y := by
  obtain ⟨hzi,hze⟩ := average_cost hm hn hi hz
  refine ⟨fun ω => 2^128*(B ω + ∫ t, Z t ω ∂unit),(hb.add hzi).const_mul _,?_,?_,?_⟩
  · intro ω
    exact mul_nonneg (by positivity) (add_nonneg (hb0 ω)
      (integral_nonneg_of_ae (ae_unit.mono fun t ht => hn t ht ω)))
  · intro ω s hs
    obtain ⟨he,hstart,hc,hd⟩ := hpath s hs ω
    let t := (s-a)/a
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hs.1) ha.le,
      (div_le_iff₀ ha).mpr (by linarith [hs.2])⟩
    have ht' : uIcc (0:ℝ) t ⊆ Icc (0:ℝ) 1 := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hf : (∫ r in (0:ℝ)..t, d s r ω) = Y s ω - x s 0 ω := by
      rw [← he]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r => x s r ω) (fun r hr => (hd r (ht' hr)).1)
        ((hc.mono ht').intervalIntegrable)
    have hi' : Integrable (fun r => p.cost a (d s r ω)) unit :=
      ((p.cost_cont a).comp_continuousOn hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hk := (integral_cost (p := p) ha ht hc).trans
      (integral_mono_ae hi' (hw ω) (ae_unit.mono fun r hr => (hd r hr).2))
    rw [hf] at hk
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hstart hk) (by positivity))
    simpa only [add_sub_cancel] using p.cost_add ha (x s 0 ω) (Y s ω - x s 0 ω)
  · rw [integral_const_mul,integral_add hb hzi,mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hb' hze) (by positivity)

omit [IsProbabilityMeasure μ] in
theorem OnBlock.add (ha : 0 < a) {X Y : ℝ → Ω → I → ℝ} {b : ℝ}
    (hx : OnBlock p μ a m X) (hy : OnBlock p μ a b Y) :
    OnBlock p μ a (2^128*(m+b)) (fun s ω => X s ω + Y s ω) := by
  obtain ⟨F,hF,hf,hu,h₁⟩ := hx
  obtain ⟨G,hG,hg,hv,h₂⟩ := hy
  refine ⟨fun ω => 2^128*(F ω+G ω),(hF.add hG).const_mul _,fun ω =>
    mul_nonneg (by positivity) (add_nonneg (hf ω) (hg ω)),fun ω s hs =>
    (p.cost_add ha _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hu ω s hs) (hv ω s hs)) (by positivity)),?_⟩
  rw [integral_const_mul,integral_add hF hG,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)

omit [IsProbabilityMeasure μ] in
theorem moments {q : ℝ} (hq : 1 ≤ q) {Y : ℝ → Ω → I → ℝ}
    (h : ∀ a ≥ q, OnBlock p μ a m Y) :
    Scale.BlockMoment μ q m (fun s ω => p.size s (Y s ω)) := by
  intro a ha
  have ha' : 0 < a := by linarith
  obtain ⟨B,hb,hb0,he,hi⟩ := h a ha
  refine ⟨B,hb,hb0,fun ω s hs => ?_,hi⟩
  rw [p.size_pow (ha'.trans_le hs.1)]
  exact (p.decreasing ha' hs.1 _).trans (he ω s hs)

end Block
end Ordered.TruePair
end
