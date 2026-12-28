-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkKernel
public import Ordered.Proofs.WeakSlabs
public import Ordered.Proofs.SurfaceCost

/-! Finite-volume comparison with a graph which is cubic in the window.
Coefficients outside the window can vary. The error only involves the
sites of the window and the immediate layer of pins. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk

open Ordered.Comparison Ordered.Surface Ordered.Surface.Split
open LatticeGibbs.Quartic

variable {n s : ℕ} {R b δ ε : ℝ} {D : Finset Site} {p : Parameters}
  {F : (↥D → ℝ) → ℝ}

/-- A finite quartic Gibbs model with the exact physical chart. The chart
identifies the interior bonds and the incoming linear field for every
outside configuration. Only the local quadratic and quartic coefficients
have to match the infinite cubic prescription. -/
structure Graph (p : Parameters) (n : ℕ) (D : Finset Site) where
  I : Type
  [finite : Fintype I]
  J : I → I → ℝ
  h : I → ℝ
  r : I → ℝ
  l : I → ℝ
  sym : ∀ i j, J i j = J j i
  pos : ∀ i, 0 < l i
  d : Chart p n D J h
  quadratic : ∀ i : In d.A, r i.val = diagonal p n
  quartic : ∀ i : In d.A, l i.val = p.coupling * mesh n ^ 3

attribute [instance] Graph.finite

namespace Graph

def torus (p : Parameters) (fit : Periodic.Fits n s D) : Graph p n D where
  I := Torus n s
  J := interaction n adj
  h := bulk p n _
  r := quad p n _
  l := quart p n _
  sym := symmetric _
  pos := qp p n
  d := Periodic.chart p fit
  quadratic _ := rfl
  quartic _ := rfl

variable (g : Graph p n D)

def law := gibbsLaw g.J g.h g.r g.l g.pos

def smears : WeakSlabs.RingLaw where
  Ω := g.I → ℝ
  law := g.law
  lift := boxField n D ∘ g.d.read
  measurable := (measurable_boxField _ _).comp g.d.measurable

def restricted := normalized g.law.toMeasure g.d.event

theorem event_pos : 0 < g.law.toMeasure g.d.event := by
  refine pos_of_ne_zero fun hz => ?_
  change gibbsMeasure g.J g.h g.r g.l g.d.event = 0 at hz
  rw [gibbsMeasure,withDensity_apply_eq_zero (measurable_density _ _ _ _)] at hz
  have hpos := Metric.isOpen_ball.measure_pos (volume : Measure (g.I → ℝ))
    ((Metric.nonempty_ball (x := (0 : g.I → ℝ))).mpr (inv_pos.mpr (mesh_pos n)))
  refine hpos.ne' (measure_mono_null ?_ hz)
  intro φ hφ
  have hclip : φ ∈ clip n g.I := by
    intro j
    rw [Metric.mem_ball,dist_zero_right] at hφ
    exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm φ j).trans hφ.le)
  exact ⟨(ENNReal.ofReal_pos.mpr (density_pos _ _ _ _ g.pos φ)).ne',
    fun i => hclip i.val,fun j => hclip (g.d.layer j).val⟩

theorem prob : IsProbabilityMeasure g.restricted := normalized_prob _ g.event_pos

/-- Equality of normalized conditional kernels, with no restriction on
the exterior values. -/
theorem conditional_eq (y : Out g.d.A → ℝ) :
    Split.law g.d.A g.J g.h g.r g.l y =
      full p n (Jl g.d.A g.J) (source g.d.A g.J g.h y) := by
  have hr : left g.d.A g.r = quad p n _ := funext g.quadratic
  have hl : left g.d.A g.l = quart p n _ := funext g.quartic
  rw [Split.law,hr,hl]
  rfl

theorem average_cut (hf : Measurable F) (hb : ∀ x, |F x| ≤ 1) :
    let f := fun φ => ∫ x, F x ∂cut p n D (right g.d.A φ ∘ g.d.layer)
    (∫ φ, F (g.d.read φ) ∂g.restricted) = (∫ φ, f φ ∂g.restricted) ∧
      Integrable f g.restricted ∧
      ∀ᵐ φ ∂g.restricted, admissible n (B := D) (right g.d.A φ ∘ g.d.layer) := by
  have := g.prob
  have ht (y : Out g.d.A → ℝ) :
      0 < Split.law g.d.A g.J g.h g.r g.l y (clip n (In g.d.A)) :=
    (g.conditional_eq y).symm ▸ clip_pos p n (Jl g.d.A g.J) (source g.d.A g.J g.h y)
  have hm := hf.comp g.d.measurable
  have hu (φ) : |(F ∘ g.d.read) φ| ≤ 1 := hb _
  let u := conditional g.d.A g.J g.h g.r g.l (clip n (In g.d.A)) (F ∘ g.d.read)
  have he (y : Out g.d.A → ℝ) : (∫ x, F x ∂cut p n D (y ∘ g.d.layer)) = u y := by
    rw [← g.d.transport F]
    unfold u Chart.given conditional
    rw [g.conditional_eq]
    rfl
  dsimp only
  simp_rw [he]
  refine ⟨?_, ?_, ?_⟩
  · exact cut_resample g.d.A g.J g.h g.r g.l g.sym g.pos
      (clip_meas _ _) g.d.good_meas ht hm hu
  · have hmeas := conditional_measurable g.d.A g.J g.h g.r g.l
      g.pos (clip_meas n (In g.d.A)) hm
    refine Integrable.of_bound (hmeas.comp (right_measurable g.d.A)).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun φ => by
      rw [Real.norm_eq_abs]
      exact conditional_bound g.d.A g.J g.h g.r g.l g.pos ht hu _
  · apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem g.d.event_meas] with φ hφ
    exact hφ.2

/-- Only the graph vertices that will actually be cut. -/
def localSite (i : g.I) : Prop :=
  (∃ j : ↥D, (g.d.e j).val = i) ∨ (∃ j, (g.d.layer j).val = i)

def SiteTail (δ : ℝ) : Prop :=
  ∀ i, g.localSite i → g.law.toMeasure.real {φ | (mesh n)⁻¹ < |φ i|} ≤ δ

theorem event_cost (fit : Periodic.Fits n s D) (hδ : 0 ≤ δ) (ht : g.SiteTail δ) :
    g.law.toMeasure.real g.d.eventᶜ ≤ Fintype.card (Torus n s) * δ := by
  let bad (i : g.I) := {φ : g.I → ℝ | (mesh n)⁻¹ < |φ i|}
  have hsub : g.d.eventᶜ ⊆ (⋃ i : ↥D, bad (g.d.e i).val) ∪
      (⋃ j : ↥(exteriorSites D), bad (g.d.layer j).val) := by
    intro φ hx
    by_contra hh
    apply hx
    constructor
    · intro u
      obtain ⟨i,rfl⟩ := g.d.e.surjective u
      exact le_of_not_gt fun he => hh (.inl (mem_iUnion.mpr ⟨i,he⟩))
    · intro j
      exact le_of_not_gt fun he => hh (.inr (mem_iUnion.mpr ⟨j,he⟩))
  have hcost (V : Type) [Fintype V] (f : V → g.I) (hl : ∀ i, g.localSite (f i)) :
      g.law.toMeasure.real (⋃ i, bad (f i)) ≤ Fintype.card V * δ :=
    (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => ht (f i) (hl i)).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]))
  have hdis : Disjoint D (exteriorSites D) :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi
  have hc := site_count fit
  rw [Finset.card_union_of_disjoint hdis] at hc
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hcost ↥D (fun i => (g.d.e i).val) (fun i => .inl ⟨i,rfl⟩))
      (hcost ↥(exteriorSites D) (fun j => (g.d.layer j).val) (fun j => .inr ⟨j,rfl⟩))).trans ?_))
  rw [Fintype.card_coe,Fintype.card_coe,← add_mul,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hδ

theorem tv : TVLe g.law.toMeasure g.restricted (g.law.toMeasure.real g.d.eventᶜ) := by
  intro A ha
  have h := cut_difference g.law.toMeasure g.d.event_meas g.event_pos
    (A.indicator (1 : (g.I → ℝ) → ℝ)) (measurable_const.indicator ha)
    (fun x => by by_cases hx : x ∈ A <;> simp [hx])
  rwa [integral_indicator_one ha,integral_indicator_one ha] at h

theorem compare (k : Graph p n D)
    (w : Window n R D) (hR : 4 ≤ R) (hn : mesh n ≤ 1/32)
    (fit : Periodic.Fits n s D) (hb : 0 ≤ b) (hd : AtQuarter p n s b)
    (hg : g.law.toMeasure.real g.d.eventᶜ ≤ δ) (hk : k.law.toMeasure.real k.d.eventᶜ ≤ ε)
    (hf : Reads D (Seen n R) F) :
    let C := Real.exp (b*area*R^2)
    (∫ φ, F (g.d.read φ) ∂g.law.toMeasure) ≤
      C * (∫ φ, F (k.d.read φ) ∂k.law.toMeasure) + (δ+C*ε) := by
  let C := Real.exp (b*area*R^2)
  have hc : 0 ≤ C := (Real.exp_pos _).le
  have := g.prob
  have := k.prob
  obtain ⟨eg,ig,ag⟩ := g.average_cut hf.1 hf.bound
  obtain ⟨ek,ik,ak⟩ := k.average_cut hf.1 hf.bound
  have hr : (∫ φ, F (g.d.read φ) ∂g.restricted) ≤ C * ∫ φ, F (k.d.read φ) ∂k.restricted := by
    rw [eg,ek]
    refine (integral_mono_ae ig (integrable_const (C * ∫ φ, ∫ x, F x ∂cut p n D
      (right k.d.A φ ∘ k.d.layer) ∂k.restricted)) ?_).trans_eq ?_
    · filter_upwards [ag] with φ hφ
      have hw := integral_mono_ae (integrable_const
        (∫ x, F x ∂cut p n D (right g.d.A φ ∘ g.d.layer))) (ik.const_mul C)
        (ak.mono fun _ hy => pinned_comparison w hR hn fit hb hd hf hφ hy)
      rw [integral_const,probReal_univ,one_smul,integral_const_mul] at hw
      exact hw
    · rw [integral_const,probReal_univ,one_smul]
  have aux (a : Graph p n D) :
      |(∫ φ, F (a.d.read φ) ∂a.law.toMeasure) - ∫ φ, F (a.d.read φ) ∂a.restricted| ≤
        a.law.toMeasure.real a.d.eventᶜ :=
    cut_difference _ a.d.event_meas a.event_pos (F ∘ a.d.read) (hf.1.comp a.d.measurable)
      (fun _ => hf.2.1 _)
  have hl := (abs_le.mp ((aux g).trans hg)).2
  have hu := (abs_le.mp ((aux k).trans hk)).1
  dsimp only
  unfold C at *
  linarith only [hl,hr,mul_le_mul_of_nonneg_left hu hc]

end Graph

end Ordered.Bulk
end
