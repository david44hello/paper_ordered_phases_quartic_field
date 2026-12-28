-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkGraph
public import Ordered.Proofs.Surface

/-! Section 17. Cut costs for the actual finite laws, and passage to the
limits of finite lists of physical smears. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk

open Ordered.Comparison Ordered.Surface Ordered.Surface.Split
open LatticeGibbs.Quartic

variable {n s : ℕ} {R b M κ : ℝ} {D : Finset Site} {p : Parameters}
  {F : Field → ℝ} {Q T : State}

namespace Graph

variable (g : Graph p n D)

/-- At fixed geometry only the eighth single-site moment is needed. -/
def Eighth (M : ℝ) : Prop :=
  ∀ i, g.localSite i → (∫ φ, (φ i)^8 ∂g.law.toMeasure) ≤ M / mesh n ^ 4

theorem site_tail (h : g.Eighth M) : g.SiteTail (M * mesh n ^ 4) := by
  intro i hi
  have hp := mesh_pos n
  let S := {φ : g.I → ℝ | (mesh n)⁻¹ < |φ i|}
  have hs : MeasurableSet S := measurableSet_lt measurable_const (measurable_pi_apply i).abs
  have hint : Integrable (fun φ => (φ i)^8) g.law.toMeasure := by
    change Integrable (fun φ => (φ i)^8) (gibbsMeasure g.J g.h g.r g.l)
    simpa using integrable_coordProd g.J g.h g.r g.l g.pos (Finset.range 8) (fun _ => i)
  have he : ∀ φ : g.I → ℝ,
      S.indicator (1 : (g.I → ℝ) → ℝ) φ ≤ mesh n ^ 8 * (φ i)^8 := by
    intro φ
    by_cases hx : φ ∈ S
    · rw [indicator_of_mem hx, Pi.one_apply,← mul_pow]
      have hl : 1 ≤ mesh n * |φ i| := by
        rw [mul_comm]
        exact (inv_le_iff_one_le_mul₀ hp).mp (le_of_lt hx)
      simpa only [mul_pow, one_pow, (by decide : Even 8).pow_abs] using pow_le_pow_left₀
        (by norm_num : (0 : ℝ) ≤ 1) hl 8
    · rw [indicator_of_notMem hx]
      positivity
  rw [show {φ : g.I → ℝ | (mesh n)⁻¹ < |φ i|} = S from rfl, ← integral_indicator_one hs]
  refine (integral_mono ((integrable_const (1:ℝ)).indicator hs)
    (hint.const_mul (mesh n ^ 8)) he).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (h i hi) (by positivity : 0 ≤ mesh n ^ 8)).trans_eq
    (by field_simp)

theorem eighth_cost (fit : Periodic.Fits n s D) (hm : 0 ≤ M) (h : g.Eighth M) :
    g.law.toMeasure.real g.d.eventᶜ ≤ (side s : ℝ)^3 * M * mesh n := by
  have hp := mesh_pos n
  refine (g.event_cost fit (by positivity) (g.site_tail h)).trans_eq ?_
  simp only [Torus, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  rw [← mesh_period n s]
  ring

theorem torus_cost (fit : Periodic.Fits n s D) (ht : Tail n κ (periodic p n s).toMeasure) :
    let t := torus p fit
    t.law.toMeasure.real t.d.eventᶜ ≤ cutError κ n s := by
  have he : (torus p fit).law.toMeasure = (periodic p n s).toMeasure :=
    (periodic_eq p n s).symm
  rw [← he] at ht
  refine ((torus p fit).event_cost fit (by positivity : 0 ≤ 2 * Real.exp (-κ / Real.sqrt (mesh n)))
    (fun i _ => ht i)).trans_eq ?_
  unfold cutError
  ring

end Graph

theorem test_eq (hf : Cylinder (annulus 0 R) F) {X Y : Field}
    (he : observe (annulus 0 R) X = observe (annulus 0 R) Y) : F X = F Y := by
  obtain ⟨I,u,_,rfl⟩ := hf
  simp only [he]

theorem reads (hf : Cylinder (annulus 0 R) F) (D : Finset Site) (n : ℕ) :
    Reads D (Seen n R) (F ∘ boxField n D) := by
  refine ⟨hf.measurable.comp (measurable_boxField _ _),fun _ => hf.unit _,fun φ ψ h => ?_⟩
  apply test_eq hf
  funext f
  unfold observe boxField
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : f.val (point n i.val) = 0
  · simp [he]
  rw [h i (f.property (subset_tsupport _ he))]

/-- Periodization does not alter any of these smears. -/
theorem reference_eval (w : Window n R D) (hR : 4 ≤ R) (p : Parameters)
    (fit : Periodic.Fits n s D) (hf : Cylinder (annulus 0 R) F) :
    mean (torusState p n s) F = (Graph.torus p fit).smears.eval F := by
  have he (φ : Spins n s) : F (torusField n s φ) =
      F (boxField n D ((Periodic.chart p fit).read φ)) := by
    apply test_eq hf
    funext f
    let u := fun x : Site => f.val (point n x) * φ (residue n s x)
    change mesh n^3 * (∑' x, u x) = _
    have hu (x) (hx : x ∉ D) : u x = 0 := by
      have h0 : f.val (point n x) = 0 := by
        by_contra hz
        exact hx (w.contains hR (f.property (subset_tsupport _ hz)))
      simp only [u,h0,zero_mul]
    rw [tsum_eq_sum hu, ← Finset.sum_coe_sort]
    rfl
  have hmap : mean (torusState p n s) F =
      ∫ φ, F (torusField n s φ) ∂(periodic p n s).toMeasure :=
    integral_map (measurable_torusField n s).aemeasurable hf.measurable.aestronglyMeasurable
  rw [hmap,periodic_eq]
  simp_rw [he]
  rfl

/-- The chart subsequence need not coincide with any box subsequence.
The window and the graph vary with the mesh. -/
structure Sequence (p : Parameters) (R : ℝ) where
  index : ℕ → ℕ
  fine : Tendsto index atTop atTop
  sites : ℕ → Finset Site
  window : ∀ᶠ j in atTop, Window (index j) R (sites j)
  graph : ∀ j, Graph p (index j) (sites j)

namespace Sequence

variable (a : Sequence p R)

def smears (j : ℕ) := (a.graph j).smears

def Matches (Q : State) := WeakSlabs.WeakLists a.smears Q (annulus 0 R)

def Moments : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop, (a.graph j).Eighth M

def loss (j : ℕ) : ℝ :=
  (a.graph j).law.toMeasure.real (a.graph j).d.eventᶜ

theorem tv (j : ℕ) : TVLe (a.graph j).law.toMeasure (a.graph j).restricted (a.loss j) :=
  (a.graph j).tv

theorem loss_tendsto (hR : 4 ≤ R) (hm : a.Moments) : Tendsto a.loss atTop (𝓝 0) := by
  obtain ⟨M,hM,hu⟩ := hm
  obtain ⟨s,_,_,hs,_⟩ := dyadic_side (s₀ := 0) (by linarith : 1 ≤ R) (by simp; linarith)
  have h : Tendsto mesh atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num : (2:ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)
  have h' := (h.comp a.fine).const_mul ((side s : ℝ)^3 * M)
  rw [mul_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hu,a.window,a.fine.eventually mesh_small] with j hj hw hn
  exact (a.graph j).eighth_cost (hw.fits hR hn hs) hM hj

/-- Before taking limits we have two separate errors. Neither needs to
be uniform as R or the chosen fixed dyadic side increases. -/
theorem compare_reference (hR : 4 ≤ R) (hs : 64*R ≤ (side s : ℝ))
    (ht : Cutoff p κ) (hb : 0 ≤ b) (hd : Surface.FixedDistance p b)
    (hf : Cylinder (annulus 0 R) F) :
    let C := Real.exp (b*area*R^2)
    ∀ᶠ j in atTop,
      let u := mean (torusState p (a.index j) s) F
      let v := (a.smears j).eval F
      let δ := cutError κ (a.index j) s
      u ≤ C*v + (δ + C*a.loss j) ∧ v ≤ C*u + (a.loss j + C*δ) := by
  filter_upwards [a.window,a.fine.eventually mesh_small,a.fine.eventually (ht s),
    a.fine.eventually (hd s)] with j w hn ht' hd'
  have fit := w.fits hR hn hs
  let t := Graph.torus p fit
  have he := Graph.torus_cost fit ht'.1
  have he' : (a.graph j).law.toMeasure.real (a.graph j).d.eventᶜ ≤ a.loss j := le_rfl
  dsimp only
  rw [reference_eval w hR p fit hf]
  exact ⟨t.compare (a.graph j) w hR hn fit hb hd' he he' (reads hf _ _),
    (a.graph j).compare t w hR hn fit hb hd' he' he (reads hf _ _)⟩

/-- Both measure inequalities on the product sigma field of all the
physical smears, using the actual fixed-torus limit. -/
theorem reference_bounds (hR : 4 ≤ R) (hs : 64*R ≤ (side s : ℝ))
    (hκ : 0 < κ) (ht : Cutoff p κ) (hb : 0 ≤ b) (hd : Surface.FixedDistance p b)
    (hr : Reference p s T) (hδ : Tendsto a.loss atTop (𝓝 0)) (hq : a.Matches Q) :
    let U := annulus 0 R
    let C := ENNReal.ofReal (Real.exp (b*area*R^2))
    QuarticField.marginal T U ≤ C • QuarticField.marginal Q U ∧
    QuarticField.marginal Q U ≤ C • QuarticField.marginal T U := by
  let C := Real.exp (b*area*R^2)
  have both (F : Field → ℝ) (hf : Cylinder (annulus 0 R) F) :
      mean T F ≤ C * mean Q F ∧ mean Q F ≤ C * mean T F := by
    have hT := (hr.2.2.2 F hf.observable).comp a.fine
    have hQ := (WeakSlabs.WeakLists.weakOn hq).test (WeakSlabs.of_unit hf) hf.abs_le
    have he := (cutError_tendsto hκ s).comp a.fine
    have hu := a.compare_reference hR hs ht hb hd hf
    have h₁ := le_of_tendsto_of_tendsto hT ((hQ.const_mul C).add (he.add (hδ.const_mul C)))
      (hu.mono fun _ h => h.1)
    have h₂ := le_of_tendsto_of_tendsto hQ ((hT.const_mul C).add (hδ.add (he.const_mul C)))
      (hu.mono fun _ h => h.2)
    rw [mul_zero,add_zero,add_zero] at h₁ h₂
    exact ⟨h₁,h₂⟩
  exact ⟨marginal_bound (Real.exp_pos _).le fun F hf => (both F hf).1,
    marginal_bound (Real.exp_pos _).le fun F hf => (both F hf).2⟩

end Sequence

end Ordered.Bulk
end
