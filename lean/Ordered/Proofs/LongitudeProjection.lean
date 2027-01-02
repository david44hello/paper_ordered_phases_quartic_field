-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeProbeTail
public import Ordered.Proofs.LongitudeProbeCut
public import Ordered.Proofs.LongitudeTailWeak

/-! One scalar projection of the free interaction and field. The
potential cutoffs and the linear observations have a common rate
after changing the constant by the norm of the test. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology
namespace Ordered.Longitude.GaussianSites

variable {T : Type} [MeasurableSpace T] {X : Interaction} (ν : Measure T)
    [IsProbabilityMeasure ν] (F : ℕ → GaussianSites T X) (p : Probe T) (c : ℝ)

def project : Interaction where
  Ω := X.Ω
  μ := X.μ
  V z := c*X.V z + (field ν F p).V z
  cut n z := c*X.cut n z + (F n).smear ν p z
  measurable := (measurable_const.mul X.measurable).add (field ν F p).measurable
  cut_measurable n := (measurable_const.mul (X.cut_measurable n)).add ((F n).smear_meas ν p)

def rate (B M : ℝ) := bound (2*c^2*(bound (100*B^2*M))^2 + 2*(bound (p.cap^2*M))^2)

variable {ν F} {B M : ℝ} (h : Bounds ν F B M)

include h in
theorem Bounds.project_limit :
    ∀ᵐ z ∂X.μ, Tendsto (fun k => (project ν F p c).cut k z) atTop
      (𝓝 ((project ν F p c).V z)) := by
  filter_upwards [h.action_limit,h.field_limit p] with z hv hz
  exact (hv.const_mul c).add hz

include h in
theorem Bounds.project_tail : (project ν F p c).FiniteTail (rate p c B M) := by
  intro n hn m hm
  let x := fun z => X.cut m z - X.cut n z
  let y := fun z => (F m).smear ν p z - (F n).smear ν p z
  let f := fun z => |(project ν F p c).cut m z - (project ν F p c).cut n z|^2
  obtain ⟨hx,h₁⟩ := h.potential (bound_le _) n hn m hm
  obtain ⟨hy,h₂⟩ := h.linear_tail p (bound_le _) n hn m hm
  let W := fun z => 2*c^2*|x z|^2 + 2*|y z|^2
  have hw : Integrable W X.μ := (hx.const_mul _).add (hy.const_mul _)
  have he (z) : f z ≤ W z := by
    have hf : f z = (c * x z + y z)^2 := by
      unfold f x y
      simp only [project,sq_abs]
      ring
    rw [hf]
    unfold W
    rw [sq_abs,sq_abs]
    linarith [sq_nonneg (c*x z-y z)]
  have hi : Integrable f X.μ := by
    have hf : Measurable f := (((project ν F p c).cut_measurable m).sub
      ((project ν F p c).cut_measurable n)).abs.pow_const _
    refine hw.mono' hf.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f z by unfold f; positivity)]
    exact he _
  refine ⟨hi,(integral_mono hi hw he).trans ?_⟩
  change (∫ z, W z ∂X.μ) ≤ _
  unfold W
  erw [integral_add (hx.const_mul (2*c^2)) (hy.const_mul (2:ℝ)),integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ two_pos.le)).trans ?_
  rw [mul_pow,mul_pow,mul_pow,← mul_assoc,← mul_assoc 2 ((bound (p.cap^2*M))^2),← add_mul]
  exact mul_le_mul_of_nonneg_right (bound_le _) (sq_nonneg _)

variable {U : ℕ → Interaction} {Y : Interaction}

structure JointLimit (ν : Measure T) [IsProbabilityMeasure ν] (U : ℕ → Interaction) (Y : Interaction) where
  fixed : ∀ n, Fixed ν U Y n
  B : ℝ
  M : ℝ
  grids : ∀ i, Bounds ν (fun n => (fixed n).grid i) B M
  limit : Bounds ν (fun n => (fixed n).limit) B M

namespace JointLimit
variable (W : JointLimit ν U Y)

def mesh (i : ℕ) := field ν (fun n => (W.fixed n).grid i) p
def circle := field ν (fun n => (W.fixed n).limit) p

theorem scalar :
    TendstoInDistribution (fun i z => c*(U i).V z + (W.mesh p i).V z)
      atTop (fun z => c*Y.V z + (W.circle p).V z) (fun i => (U i).μ) Y.μ := by
  exact Interaction.weak (U := fun i => project ν (fun n => (W.fixed n).grid i) p c)
    (Y := project ν (fun n => (W.fixed n).limit) p c)
    (fun n _ f hf hb => (W.fixed n).blended ν p c hf hb) (bound_pos _)
    (fun i => (W.grids i).project_tail p c) (W.limit.project_tail p c)
    (fun i => (W.grids i).project_limit p c) (W.limit.project_limit p c)

end JointLimit
end Ordered.Longitude.GaussianSites
end
