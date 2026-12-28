-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.WeakSlabs

/-! Slab observables on the tilted loop. Only a separate statement for
each smear is required, both for restriction and for rotation. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set InformationTheory
open scoped ENNReal
namespace Ordered.SlabReadings
open WeakSlabs Angular

variable {c : E} {R : ℝ} {n j : ℕ} {a : O} {U : Set Space}
  {S : Type} [MeasurableSpace S] {σ : Measure S} {L : RingLaw}
  {x : L.Ω → S} {u : S → S} {f : Field → ℝ}

def spin (c : E) (a : O) (s : ↥(regionTests (slab c R n j))) :
    ↥(regionTests (slab c R n j)) :=
  ⟨pull a (c - a c) s.val, by
    simpa only [preimage_slab] using Transport.pull_mem a (c - a c) s.property⟩

/-- The local coordinates Y are read on the retained path alone. An
action u rotates the first factor there, before adding the collars. -/
structure Local (L : RingLaw) (c : E) (a : O) (R : ℝ) (n j : ℕ)
    (σ : Measure S) (x : L.Ω → S) (u : S → S) where
  Y : S → Inside (slab c R n j)
  measurable : Measurable Y
  restriction : ∀ s, ∀ᵐ ω ∂L.law.toMeasure, Y (x ω) s = L.lift ω s.val
  transport : ∀ s, ∀ᵐ y ∂σ, Y (u y) s = Y y (spin c a s)

/-- This holds even if the coordinate space itself has uncountably
many tests. The exceptional sets are intersected only for a finite list. -/
theorem cyl_eq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Field} {Y : Ω → Inside U} (hf : Cyl U f)
    (h : ∀ s, ∀ᵐ ω ∂μ, Y ω s = X ω s.val) :
    (fun ω => f (pad U (Y ω))) =ᵐ[μ] f ∘ X := by
  obtain ⟨ι,_,s,v,_,rfl⟩ := hf
  have hh : ∀ᵐ ω ∂μ, ∀ i, Y ω (s i) = X ω (s i).val :=
    ae_all_iff.mpr fun i => h (s i)
  filter_upwards [hh] with ω hω
  apply congrArg v
  funext i
  exact (congrFun (observe_pad U (Y ω)) (s i)).trans (hω i)

namespace Local
variable (d : Local L c a R n j σ x u)

def read (f : Field → ℝ) := f ∘ pad (slab c R n j) ∘ d.Y

theorem read_measurable (hf : Cyl (slab c R n j) f) : Measurable (d.read f) :=
  hf.measurable.comp ((measurable_pad _).comp d.measurable)

theorem read_bound {b : ℝ} (hb : ∀ X, |f X| ≤ b) (s) : |d.read f s| ≤ b := hb _

theorem read_eq (hf : Cyl (slab c R n j) f) :
    d.read f ∘ x =ᵐ[L.law.toMeasure] f ∘ L.lift :=
  cyl_eq (Y := d.Y ∘ x) hf d.restriction

theorem rotated_eq (hx : QuasiMeasurePreserving x L.law.toMeasure σ)
    (hf : Cyl (slab c R n j) f) :
    (fun ω => d.read f (u (x ω))) =ᵐ[L.law.toMeasure] f ∘ rotate c a ∘ L.lift := by
  apply cyl_eq (Y := d.Y ∘ u ∘ x) hf
  intro s
  filter_upwards [hx.ae (d.transport s),d.restriction (spin c a s)] with ω h₁ h₂
  exact h₁.trans h₂

theorem sine {ν : Measure L.Ω} (ha : ν ≪ L.law.toMeasure)
    (hx : QuasiMeasurePreserving x L.law.toMeasure σ) (t : ℝ)
    (F : ℕ → Field → ℝ) (hf : Cyl (slab c R n j) (F j)) :
    (∫ ω, Real.sin (t * (d.read (F j) (u (x ω)) - d.read (F j) (x ω))) ∂ν) =
      ∫ ω, sineTest c a t F j (L.lift ω) ∂ν := by
  apply integral_congr_ae
  apply ha.ae_le
  filter_upwards [d.read_eq hf,d.rotated_eq hx hf] with ω h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁,h₂]
  rfl

end Local

/-- Existence of the entropy used in the finite chain, even before the
sequence of normalizers crosses one half. -/
theorem tilt_finite {b : ℝ} {w : Field → ℝ} (hw : Weight U b w) (hp : 0 < L.eval w) :
    klDiv (L.tilt hw hp).toMeasure L.law.toMeasure ≠ ∞ := by
  let μ := (L.tilt hw hp).toMeasure
  let ν := L.law.toMeasure
  have ha : μ ≪ ν := withDensity_absolutelyContinuous _ _
  apply klDiv_ne_top ha
  rw [← integrable_rnDeriv_mul_log_iff ha]
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.exp b / L.eval w)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  refine Integrable.of_bound (Real.continuous_mul_log.measurable.comp
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal).aestronglyMeasurable C ?_
  have he : μ.rnDeriv ν =ᵐ[ν] fun ω => ENNReal.ofReal (L.ratio w ω) :=
    Measure.rnDeriv_withDensity ν (L.measurable_ratio hw).ennreal_ofReal
  filter_upwards [he] with ω hω
  refine hC _ ⟨ENNReal.toReal_nonneg,?_⟩
  rw [hω, ENNReal.toReal_ofReal (L.ratio_nonneg hw hp ω)]
  exact div_le_div_of_nonneg_right (hw.range _).2 hp.le

end Ordered.SlabReadings
end
