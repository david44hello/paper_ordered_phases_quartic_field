-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeBound
public import Ordered.Proofs.LongitudeEnergy

/-! Section 9. Identify the actual cutoff error as an element of the
closed span of polynomials of degree at most four in a joint Gaussian
family. This is the domain of the usual Gaussian hypercontractive
inequality. The integral over the sites need only be jointly measurable. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter ProbabilityTheory
open scoped RealInnerProductSpace NNReal Topology
namespace Ordered.Longitude.GaussianSites

variable {T : Type} [MeasurableSpace T] {X : Interaction}
    (F : ℕ → GaussianSites T X)

def Joint : Prop :=
  ∀ (r : ℕ) (n : Fin r → ℕ) (t : Fin r → T) (u : Fin r → ℝ),
    ∃ q : ℝ≥0, HasLaw (fun z => ∑ i, u i * (F (n i)).φ z (t i)) (gaussianReal 0 q) X.μ

def space : Submodule ℝ (Lp ℝ 2 X.μ) :=
  Submodule.span ℝ {f | ∃ (n : ℕ) (t : T),
    ⇑f =ᵐ[X.μ] (fun z => (F n).density z t)}

/-- The Gaussian hypercontractive inequality, restricted to the
closed linear span of site polynomials of degree at most four.
There is no reference here to the full or cutoff interactions. -/
def DegreeFour : Prop :=
  ∀ {T : Type} [MeasurableSpace T] {X : Interaction} (F : ℕ → GaussianSites T X),
    Joint F → ∀ (f : X.Ω → ℝ), (∃ g ∈ (space F).topologicalClosure, ⇑g =ᵐ[X.μ] f) →
      ∀ p : ℕ, 2 ≤ p → Integrable (fun z => |f z|^p) X.μ ∧
        (∫ z, |f z|^p ∂X.μ) ≤ ((p:ℝ)^2 * Real.sqrt (∫ z, |f z|^2 ∂X.μ))^p

def siteLp (A : GaussianSites T X) (t : T) : Lp ℝ 2 X.μ :=
  let h : MemLp (fun z => A.density z t) 2 X.μ :=
    (memLp_two_iff_integrable_sq
      (A.site_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr
      (A.site_second t).integrable
  h.toLp _

theorem site_coe (A : GaussianSites T X) (t : T) :
    ⇑(A.siteLp t) =ᵐ[X.μ] (fun z => A.density z t) := by
  unfold siteLp
  exact MemLp.coeFn_toLp _

theorem eval_inner (f g : Lp ℝ 2 X.μ) : ⟪f,g⟫ = ∫ z, f z * g z ∂X.μ := by
  simp only [L2.inner_def,Real.inner_apply]

theorem orthogonal_mean (f : Lp ℝ 2 X.μ) (hf : f ∈ (space F)ᗮ) (n : ℕ) (t : T) :
    Mean X.μ (fun z => f z * (F n).density z t) 0 := by
  let g := (F n).siteLp t
  have hg : g ∈ space F := Submodule.subset_span ⟨n,t,(F n).site_coe t⟩
  have e := ((space F).mem_orthogonal' f).mp hf g hg
  rw [eval_inner] at e
  have he : (fun z => f z * g z) =ᵐ[X.μ] (fun z => f z * (F n).density z t) :=
    ((F n).site_coe t).mono fun _ h => congrArg _ h
  have hi : Integrable (fun z => f z * g z) X.μ := by
    simpa only [Real.inner_apply,mul_comm] using L2.integrable_inner (𝕜 := ℝ) f g
  exact ⟨hi.congr he,(integral_congr_ae he).symm.trans e⟩

variable (ν : Measure T) [IsProbabilityMeasure ν]
include ν in
theorem action_mem (n : ℕ) {B : ℝ} (hb : (F n).dataBound B)
    (ha : X.cut n =ᵐ[X.μ] (F n).action ν) :
    ∃ g ∈ (space F).topologicalClosure, ⇑g =ᵐ[X.μ] X.cut n := by
  have h2 := (F n).action_product (F n) ν ((F n).pair) hb hb
  have h : MemLp (X.cut n) 2 X.μ := by
    apply (memLp_two_iff_integrable_sq (X.cut_measurable n).aestronglyMeasurable).mpr
    exact h2.integrable.congr (ha.symm.mono fun _ e => by simp only [e,sq])
  let g := h.toLp _
  have hg : ⇑g =ᵐ[X.μ] X.cut n := MemLp.coeFn_toLp _
  refine ⟨g,?_,hg⟩
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro f hf
  rw [eval_inner]
  obtain ⟨_,hB⟩ := uniform_second (T := T) B
  let p := (F n).process (hB _ hb)
  have e := p.avg_mul ν (Lp.stronglyMeasurable f).measurable (Lp.memLp f).integrable_sq
    (a := fun _ => 0) (orthogonal_mean F f hf n)
  refine (integral_congr_ae ?_).trans (e.value.trans (integral_zero _ _))
  exact (hg.trans ha).mono fun _ h => congrArg _ h

end Ordered.Longitude.GaussianSites
end
