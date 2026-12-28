-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Model
public import Ordered.Proofs.SurfaceMesh
public import Ordered.Proofs.SurfaceRatio
public import Ordered.Proofs.Results
public import Ordered.Inputs.Comparison

/-! The same two estimates of [G] also imply the existing eventwise
lattice input for the finite-ball comparison in Section 25. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Surface

open Ordered.Comparison Split

variable {n s : ℕ} {p : Parameters} {κ b : ℝ}

theorem cutLaw_eq (p : Parameters) (n s : ℕ) :
    cutLaw p n s = normalized (full p n (interaction n adj) (bulk p n (Torus n s)))
      (clip n (Torus n s)) := by
  rw [cutLaw,periodic_eq]
  rfl

theorem cutLaw_prob (p : Parameters) (n s : ℕ) : IsProbabilityMeasure (cutLaw p n s) := by
  rw [cutLaw_eq]
  have := full_prob p n (interaction n adj) (bulk p n (Torus n s))
  exact normalized_prob _ (clip_pos _ _ _ _)

def averageOutside (p : Parameters) (A : Torus n s → Prop) (G : Spins n s → ℝ) :=
  conditional A (interaction n adj) (bulk p n _) (quad p n _) (quart p n _)
    (clip n (In A)) G ∘ right A

theorem averageOutside_eq (p : Parameters) (A : Torus n s → Prop)
    {G : Spins n s → ℝ} (hg : Measurable G) (hb : ∀ x, |G x| ≤ 1) :
    (∫ φ, G φ ∂cutLaw p n s) = (∫ φ, averageOutside p A G φ ∂cutLaw p n s) ∧
      Integrable (averageOutside p A G) (cutLaw p n s) := by
  have := cutLaw_prob p n s
  have ht (y : Out A → ℝ) :
      0 < Split.law A (interaction n adj) (bulk p n _) (quad p n _) (quart p n _) y
        (clip n (In A)) :=
    clip_pos p n (Jl A (interaction n adj)) (source A (interaction n adj) (bulk p n _) y)
  constructor
  · rw [cutLaw_eq,clip_split n A]
    exact cut_resample A (interaction n adj) (bulk p n _) (quad p n _) (quart p n _)
      (symmetric n) (qp p n) (clip_meas _ _) (clip_meas _ _) ht hg hb
  · have hm := conditional_measurable A (interaction n adj) (bulk p n _)
      (quad p n _) (quart p n _) (qp p n) (clip_meas n (In A)) hg
    refine Integrable.of_bound (hm.comp (right_measurable A)).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun φ => by
      rw [Real.norm_eq_abs]
      exact conditional_bound A (interaction n adj) (bulk p n _) (quad p n _) (quart p n _)
        (qp p n) ht hb _

theorem outside_admissible (p : Parameters) (A : Torus n s → Prop) :
    ∀ᵐ φ ∂cutLaw p n s, right A φ ∈ clip n (Out A) := by
  rw [cutLaw_eq]
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (clip_meas n (Torus n s))] with φ hφ
  exact fun j => hφ j.val

/-- Integrating the pointwise comparison first in the second exterior,
then on a conditioning event in the first exterior. -/
theorem AtQuarter.marginal (hd : AtQuarter p n s b)
    {I J : Set (Torus n s)} {F : Finset E} (hf : SiteCover (1/4) F I J) :
    CutMarginal p n s I J (Real.exp (b * F.card)) := by
  intro D B hD hB hpos
  let A : Torus n s → Prop := fun i => i ∉ J
  let _ : DecidablePred A := fun i => Classical.propDecidable (A i)
  let C := Real.exp (b * F.card)
  let ν := cutLaw p n s
  have hν := cutLaw_prob p n s
  have bu (S : Set (Spins n s)) (x : Spins n s) :
      S.indicator (1 : Spins n s → ℝ) x ∈ Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ S <;> simp [hx]
  have ba (S : Set (Spins n s)) (x : Spins n s) :
      |S.indicator (1 : Spins n s → ℝ) x| ≤ 1 :=
    (abs_of_nonneg (bu S x).1).trans_le (bu S x).2
  let G := B.indicator (1 : Spins n s → ℝ)
  have hg : Measurable G := measurable_one.indicator hB.1
  have sep : ∀ c ∈ F.image coord, ∀ x ∈ Metric.closedBall c (1/8),
      ∀ z, ¬ A (residue n s z) → 1/4 ≤ dist (point n z) x := by
    rintro _ hc x hx z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc
    exact hf.sep u hu x (by convert hx using 2; norm_num) z (not_not.mp hz)
  have localG : ∀ φ ψ : Spins n s, (∀ z, (∃ c ∈ F.image coord, dist (point n z) c ≤ 1/8) →
      φ (residue n s z) = ψ (residue n s z)) → G φ = G ψ := by
    intro φ ψ he
    have hh : EqOn φ ψ I := by
      intro i hi
      obtain ⟨z,rfl,c,hc,hz⟩ := hf.cover i hi
      refine he z ⟨coord c,Finset.mem_image_of_mem _ hc,?_⟩
      exact (Metric.mem_ball.mp hz).le.trans (by norm_num)
    simp only [G,Set.indicator,hB.2 _ _ hh,Pi.one_apply]
  obtain ⟨havg,hi⟩ := averageOutside_eq p A hg (ba B)
  rw [integral_indicator_one hB.1] at havg
  have hle : ∀ᵐ φ ∂ν, averageOutside p A G φ ≤ C * ν.real B := by
    filter_upwards [outside_admissible p A] with φ hφ
    have hw : ∀ᵐ ψ ∂ν, averageOutside p A G φ ≤ C * averageOutside p A G ψ := by
      filter_upwards [outside_admissible p A] with ψ hψ
      have hh := hd A _ sep G hg (bu B) localG _ hφ _ hψ
      rw [Finset.card_image_of_injective _ coord.injective] at hh
      exact hh
    have hh := integral_mono_ae (integrable_const _) (hi.const_mul C) hw
    rw [integral_const,probReal_univ,one_smul,integral_const_mul,← havg] at hh
    exact hh
  have hBD := hB.1.inter hD.1
  obtain ⟨hj,hj'⟩ := averageOutside_eq p A (measurable_one.indicator hBD) (ba (B ∩ D))
  rw [integral_indicator_one hBD] at hj
  apply (div_le_iff₀ hpos).mpr
  rw [hj]
  refine (integral_mono_ae hj' ((integrable_const (C * ν.real B)).indicator hD.1) ?_).trans_eq ?_
  · filter_upwards [hle] with φ hφ
    have he (x : In A → ℝ) : Split.join A x (right A φ) ∈ D ↔ φ ∈ D := by
      refine hD.2 _ _ fun i hi => ?_
      exact join_right A x (right A φ) ⟨i,not_not.mpr hi⟩
    by_cases hd' : φ ∈ D
    · rw [indicator_of_mem hd']
      refine le_trans (le_of_eq ?_) hφ
      unfold averageOutside conditional
      simp only [Function.comp_apply]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [G,Set.indicator,mem_inter_iff,he x,hd',and_true]
    · rw [indicator_of_notMem hd']
      simp [averageOutside,conditional,Set.indicator,he,hd']
  · rw [integral_indicator hD.1,setIntegral_const,smul_eq_mul,mul_comm]

/-- The two lattice hypotheses suffice for both Sections 3 and 25. -/
structure Inputs (p : Parameters) : Prop where
  tail : ∃ κ, 0 < κ ∧ Cutoff p κ
  distance : ∃ b, 0 ≤ b ∧ Surface.FixedDistance p b

theorem Inputs.lattice (h : Inputs p) : LatticeComparison p := by
  obtain ⟨κ,hκ,ht⟩ := h.tail
  obtain ⟨b,hb,hd⟩ := h.distance
  refine ⟨cutCost_of_single_site hκ (fun s => (ht s).mono fun _ hh => hh.1),
    1/4,b,by norm_num,le_rfl,hb,fun s => ?_⟩
  filter_upwards [hd s] with n hn
  exact fun _ _ _ hf => hn.marginal hf


theorem Inputs.of_ratio (hκ : 0 < κ) (ht : Cutoff p κ) (hb : 0 ≤ b)
    (hr : ∀ s, ∀ᶠ n in atTop, RatioAtQuarter p n s b) : Inputs p :=
  ⟨⟨κ,hκ,ht⟩,⟨b,hb,fun s => (hr s).mono fun _ hn => hn.tests⟩⟩

end Ordered.Surface
end
