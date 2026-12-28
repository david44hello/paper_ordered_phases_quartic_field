-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeProbeGap
public import Mathlib.Topology.Separation.CompletelyRegular

/-! Existence and uniform square error estimates for the smeared
coordinates of the ring law. Each estimate is for a fixed test. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real
open scoped Topology
namespace Ordered.Longitude.GaussianSites

variable {T : Type} [MeasurableSpace T] {X : Interaction} (ν : Measure T)
    [IsProbabilityMeasure ν] (F : ℕ → GaussianSites T X) (p : Probe T)

def field : Interaction where
  Ω := X.Ω
  μ := X.μ
  cut n := (F n).smear ν p
  V z := limUnder atTop (fun n => (F n).smear ν p z)
  measurable := (StronglyMeasurable.limUnder (l := atTop)
    (fun n => ((F n).smear_meas ν p).stronglyMeasurable)).measurable
  cut_measurable n := (F n).smear_meas ν p

variable {ν F} {B M C : ℝ}

structure Bounds (ν : Measure T) [IsProbabilityMeasure ν]
    (F : ℕ → GaussianSites T X) (B M : ℝ) : Prop where
  rows : RowBounds ν F B M
  bounded : ∀ n, ∃ A, (F n).dataBound A
  act : ∀ n, X.cut n =ᵐ[X.μ] (F n).action ν
  val : X.V =ᵐ[X.μ] X.cutoffValue

variable (h : Bounds ν F B M)
include h

theorem Bounds.linear_tail (hc : p.cap^2*M ≤ C^2) :
    (field ν F p).FiniteTail C := by
  intro n hn m hm
  obtain ⟨_,h₁⟩ := h.bounded m
  obtain ⟨_,h₂⟩ := h.bounded n
  have he := (F m).smear_gap (F n) ν p (h.rows.cross n hn m hm) h₁ h₂
    (by positivity) (h.rows.rows n hn m hm)
  exact ⟨he.1,he.2.trans ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq
    (mul_pow C _ 2).symm)⟩

theorem Bounds.potential (hc : 100*B^2*M ≤ C^2) : X.FiniteTail C :=
  (h.rows.nested h.bounded hc).finiteTail h.bounded h.act

omit h in
def bound (x : ℝ) := 1 + √|x|

omit h in
theorem bound_pos (x : ℝ) : 0 < bound x := by unfold bound; positivity

omit h in
theorem bound_le (x : ℝ) : x ≤ bound x ^ 2 := by
  unfold bound
  nlinarith [Real.sq_sqrt (abs_nonneg x),Real.sqrt_nonneg |x|,le_abs_self x]

theorem Bounds.field_limit : ∀ᵐ z ∂X.μ,
    Tendsto (fun n => (F n).smear ν p z) atTop (𝓝 ((field ν F p).V z)) :=
  (h.linear_tail p (bound_le _)).tendsto_ae (bound_pos _)

theorem Bounds.action_limit : ∀ᵐ z ∂X.μ,
    Tendsto (fun n => X.cut n z) atTop (𝓝 (X.V z)) := by
  filter_upwards [(h.potential (bound_le _)).tendsto_ae (bound_pos _), h.val] with z hz he
  rwa [he]

end Ordered.Longitude.GaussianSites
end
