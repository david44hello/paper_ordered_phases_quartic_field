-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeJointInput
public import Ordered.Proofs.Longitude
public import Mathlib.Topology.Separation.CompletelyRegular
public import Ordered.Proofs.LongitudeCutoff

/-! Section 11. Change the deterministic time profile while keeping
the common probability space, the joint fields and the line variances.
Each cutoff uses the same full cubic subtraction. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace Ordered.Longitude

structure Coefficients (T : Type) [MeasurableSpace T] where
  L : T → ℝ
  J : T → ℝ
  d : T → ℝ
  ml : Measurable L
  mj : Measurable J
  md : Measurable d

namespace Coefficients
variable {T : Type} [MeasurableSpace T] {X : Interaction} (B : Coefficients T)

def Bounded (l A : ℝ) : Prop :=
  ∀ t, B.L t ∈ Icc l A ∧ |B.J t| ≤ A ∧ |B.d t| ≤ A

def cap (A : ℝ) := 48*A*A + A/2

theorem quad {l A : ℝ} (h : B.Bounded l A) (hl : 0 < l) (t : T) :
    |quadratic (B.L t) (B.J t) (B.d t)| ≤ cap A := by
  obtain ⟨h₁,h₂,h₃⟩ := h t
  have hp := hl.trans_le h₁.1
  have ha := hp.trans_le h₁.2
  unfold quadratic cap
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ) < 48),abs_div,abs_of_pos (two_pos : (0:ℝ) < 2)]
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h₁.2 (by norm_num))
    h₂ (abs_nonneg _) (by positivity)) (div_le_div_of_nonneg_right h₃ zero_le_two)

variable (ν : Measure T) (F : ℕ → GaussianSites T X)

def point (n : ℕ) (z : X.Ω) (t : T) :=
  site (B.L t) ((F n).v t) (B.J t) (B.d t) ((F n).φ z t)

def integral (n : ℕ) (z : X.Ω) := ∫ t, B.point F n z t ∂ν

variable (hv : ∀ n, Measurable (F n).v)

theorem joint (n : ℕ) (h : Measurable (F n).v) :
    Measurable (Function.uncurry (B.point F n)) := by
  have h1 : Measurable (fun p : X.Ω × T => B.L p.2) := B.ml.comp measurable_snd
  have h2 : Measurable (fun p : X.Ω × T => B.J p.2) := B.mj.comp measurable_snd
  have h3 : Measurable (fun p : X.Ω × T => B.d p.2) := B.md.comp measurable_snd
  have h4 : Measurable (fun p : X.Ω × T => (F n).v p.2) := h.comp measurable_snd
  have h5 : Measurable (fun p : X.Ω × T => (F n).φ p.1 p.2) := (F n).field_meas
  unfold Function.uncurry
  unfold point site quadratic wick₄ wick₂
  fun_prop

variable [IsProbabilityMeasure ν]
include hv in
theorem integral_meas (n : ℕ) : StronglyMeasurable (B.integral ν F n) :=
  (B.joint F n (hv n)).stronglyMeasurable.integral_prod_right

def law (hv : ∀ n, Measurable (F n).v) : Interaction where
  Ω := X.Ω
  μ := X.μ
  cut := B.integral ν F
  V z := limUnder atTop (fun n => B.integral ν F n z)
  measurable := (StronglyMeasurable.limUnder (l := atTop)
    (B.integral_meas ν F hv)).measurable
  cut_measurable n := (B.integral_meas ν F hv n).measurable

def sites (n : ℕ) : GaussianSites T (B.law ν F hv) where
  φ := (F n).φ
  L := B.L
  J := B.J
  v := (F n).v
  d := B.d
  K := (F n).K
  projections := (F n).projections
  field_meas := (F n).field_meas
  site_meas := B.joint F n (hv n)

theorem bounded {l A C : ℝ} (h : B.Bounded l A) (hl : 0 < l) {n : ℕ}
    (hc : (F n).dataBound C) : (B.sites ν F hv n).dataBound (max A C) := by
  intro t
  obtain ⟨h1,h2,h3⟩ := h t
  obtain ⟨_,h4,_,_,h5⟩ := hc t
  exact ⟨le_max_of_le_left ((abs_of_pos (hl.trans_le h1.1)).le.trans h1.2),
    le_max_of_le_right h4,le_max_of_le_left h2,le_max_of_le_left h3,le_max_of_le_right h5⟩

end Coefficients
end Ordered.Longitude
end
