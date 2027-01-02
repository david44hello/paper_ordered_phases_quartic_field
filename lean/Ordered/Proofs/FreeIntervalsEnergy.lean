-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsRegular

/-! §22. Continuous convex interpolation of finitely many interactions.
For instance a compact box of coefficient vectors with positive quartic
coefficients can be treated using the interactions at its vertices. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings LineOperator

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}

variable {I : Type} [Fintype I]

structure Mixture (S : Slice P μ ι) (I : Type) [Fintype I] where
  base : I → Energy S
  square : ∀ i, MemLp (potential (base i)) 2 μ
  c : ℝ → I → ℝ
  continuous : ∀ i, Continuous (fun t => c t i)
  nn : ∀ t i, 0 ≤ c t i
  total : ∀ t, ∑ i, c t i = 1

namespace Mixture
variable (D : Mixture S I)

omit [IsProbabilityMeasure μ] in
theorem domination (t d : ℝ) (v : I → ℝ) :
    Real.exp (-d * ∑ i, D.c t i * v i) ≤ ∑ i, Real.exp (-d * v i) := by
  have h := convexOn_exp.map_sum_le (fun i _ => D.nn t i) (D.total t)
    (fun i _ => mem_univ (-d * v i))
  simp only [smul_eq_mul] at h
  refine le_trans ?_ (h.trans ?_)
  · rw [Finset.mul_sum]
    exact le_of_eq (congrArg Real.exp (Finset.sum_congr rfl fun i _ => by ring))
  refine Finset.sum_le_sum fun i hi => mul_le_of_le_one_left (Real.exp_pos _).le ?_
  exact (Finset.single_le_sum (fun j _ => D.nn t j) hi).trans_eq (D.total t)

omit [IsProbabilityMeasure μ] in
theorem base_meas (i : I) : Measurable (D.base i).V :=
  (D.base i).measurable.mono (generated_le S.gaussian) le_rfl

def energy (t : ℝ) : Energy S where
  V x := ∑ i, D.c t i * (D.base i).V x
  measurable := Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (D.base i).measurable
  tail d hd := by
    have hm := Finset.measurable_sum Finset.univ (fun i _ =>
      (measurable_const (a := D.c t i)).mul (D.base_meas i))
    have hi := integrable_finsetSum Finset.univ (fun i _ => (D.base i).tail d hd)
    refine hi.mono' (measurable_const.mul hm).exp.aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact D.domination t d (fun i => (D.base i).V x)
  invariant r := by
    filter_upwards [ae_all_iff.mpr (fun i => (D.base i).invariant r)] with x hx
    simp only [← Finset.sum_add_distrib,← mul_add,hx]

omit [IsProbabilityMeasure μ] in
theorem energy_eq (t : ℝ) (x : Ω) :
    potential (D.energy t) x = ∑ i, D.c t i * potential (D.base i) x := by
  simp only [potential,energy,mul_add,Finset.sum_add_distrib]

omit [IsProbabilityMeasure μ] in
theorem full_mem (v : Energy S) {d : ℝ} (hd : 0 < d) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (ht : p ≠ ∞) : MemLp (v.full d) p μ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let := two_fact p
  let := twice p
  have h := v.moments hd (2*p) (by finiteness)
  rw [v.factorization]
  exact h.mul (h.comp_measurePreserving S.reflect)

def vector (i : I) : H μ := (D.square i).ofReal.toLp _

omit [IsProbabilityMeasure μ] in
theorem vector_ae (i : I) :
    ⇑(D.vector i) =ᵐ[μ] fun x => (potential (D.base i) x : ℂ) :=
  MemLp.coeFn_toLp _

def sliceProfile : SliceProfile D.energy where
  u t := ∑ i, D.c t i • D.vector i
  version t := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr (fun i => D.vector_ae i),
      ae_all_iff.mpr (fun i => Lp.coeFn_smul (D.c t i) (D.vector i))] with x hv hs
    simp only [Finset.sum_apply,D.energy_eq,Complex.ofReal_sum,Complex.ofReal_mul,
      hs,Pi.smul_apply,hv,Complex.real_smul]
  continuous := continuous_finsetSum _ fun i _ => (D.continuous i).smul continuous_const
  tail a b d hd p hp ht := by
    let f := ∑ i, (D.base i).full d
    have hi : MemLp f p μ := by
      have he : f = fun x => ∑ i, (D.base i).full d x := by
        funext x
        unfold f
        rw [Finset.sum_apply]
      rw [he]
      exact memLp_finsetSum Finset.univ fun i _ => full_mem (D.base i) hd hp ht
    refine ⟨_,hi.eLpNorm_lt_top.ne,fun s _ => ?_⟩
    apply eLpNorm_mono_real (full_mem (D.energy s) hd hp ht).aestronglyMeasurable
    intro x
    change ‖Real.exp (-d * potential (D.energy s) x)‖ ≤ f x
    rw [D.energy_eq,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    unfold f
    rw [Finset.sum_apply]
    exact D.domination s d (fun i => potential (D.base i) x)

def regular (F : Flow S ν) : F.Regular D.energy := D.sliceProfile.regular F

end Mixture

end Ordered.MeridianApprox.FreeIntervals
end
