-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsWeights
public import Ordered.Proofs.MeridianApproxRotation

/-! §22. A stationary free path on the ordinary line. The regression used
at each gap is only for a single terminal L² function. -/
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

structure Flow (S : Slice P μ ι) (ν : Measure Λ) where
  x : ℝ → Λ → Ω
  stationary : ∀ t, MeasurePreserving (x t) ν μ
  past : ℝ → MeasurableSpace Λ
  sub : ∀ t, past t ≤ mΛ
  mono : Monotone past
  adapted : ∀ t, Measurable[past t] (x t)
  regress : ∀ a b (h : a < b) (v : H μ),
    ν[(⇑v ∘ x b) | past a] =ᵐ[ν] untwisted P S.J (sub_pos.mpr h) v ∘ x a

namespace Flow
variable (F : Flow S ν) {a b c d : ℝ}

/-- Matrix formula with a past test. Retaining this test throughout the
induction lets us handle unbounded real weights without truncating them. -/
structure Formula (a b : ℝ) (w : Λ → ℝ) (K : Op μ) : Prop where
  le : a ≤ b
  meas : Measurable[F.past b] w
  moments : AllLp ν (fun x => (w x : ℂ))
  test : ∀ (f : Λ → ℂ), Measurable[F.past a] f → AllLp ν f → ∀ v : H μ,
    (∫ ω, f ω * (w ω : ℂ) * v (F.x b ω) ∂ν) = ∫ ω, f ω * K v (F.x a ω) ∂ν

variable {F} {w z : Λ → ℝ} {U T : Op μ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Formula.mul (hu : F.Formula a b w U) (ht : F.Formula b c z T) :
    F.Formula a c (w * z) (U * T) := by
  refine ⟨hu.le.trans ht.le, (hu.meas.mono (F.mono ht.le) le_rfl).mul ht.meas,?_,?_⟩
  · simpa only [Pi.mul_apply,Complex.ofReal_mul] using hu.moments.mul ht.moments
  intro f hf hi v
  have he := ht.test (fun ω => f ω * (w ω : ℂ))
    ((hf.mono (F.mono hu.le) le_rfl).mul hu.meas.complex_ofReal)
    (hi.mul hu.moments) v
  simp only [Pi.mul_apply,Complex.ofReal_mul,← mul_assoc]
  rw [he,hu.test f hf hi (T v)]
  rfl

variable (F)

omit [IsProbabilityMeasure μ] in
theorem identity (a : ℝ) : F.Formula a a (fun _ => 1) 1 := by
  refine ⟨le_rfl,measurable_const,fun _ _ _ => memLp_const _,?_⟩
  intro f _ _ v
  simp

omit [IsProbabilityMeasure μ] in
theorem link (a b : ℝ) (hd : 0 < d) (he : b - a = d)
    (l : Link μ) (hj : l.jump = untwisted P S.J hd) :
    F.Formula a b (l.w ∘ F.x a) l.op := by
  subst d
  have hab := sub_pos.mp hd
  refine ⟨hab.le,l.meas.comp ((F.adapted a).mono (F.mono hab.le) le_rfl),
    l.moments.pull (F.stationary a),?_⟩
  intro f hf hi v
  let g := fun ω => f ω * (l.w (F.x a ω) : ℂ)
  let y := ⇑v ∘ F.x b
  have hg : AllLp ν g := hi.mul (l.moments.pull (F.stationary a))
  have hy : MemLp y 2 ν := (Lp.memLp v).comp_measurePreserving (F.stationary b)
  have hm : Measurable[F.past a] g :=
    hf.mul (l.meas.comp (F.adapted a)).complex_ofReal
  have hc := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    (g := y) hm.stronglyMeasurable
    ((hg 2 (by norm_num)).integrable_mul hy) (hy.integrable (by norm_num))
  change (∫ ω, g ω * y ω ∂ν) = _
  rw [← integral_condExp (F.sub a)]
  refine integral_congr_ae (hc.trans ?_)
  have hreg : ν[y | F.past a] =ᵐ[ν] l.jump v ∘ F.x a := by
    rw [hj]
    exact F.regress _ _ hab v
  filter_upwards [hreg,(F.stationary a).quasiMeasurePreserving.ae_eq_comp (l.acts v)]
    with ω hω hv
  change g ω * ν[y | F.past a] ω = _
  change l.op v (F.x a ω) = _ at hv
  rw [hω,hv]
  exact mul_assoc _ _ _

/-- The integrand sampled by the ordinary process. -/
def density (V : ℝ → Energy S) (t : ℝ) (ω : Λ) :=
  (V t).V (F.x t ω) + (V t).V (S.θ (F.x t ω))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem density_meas (V : ℝ → Energy S) (t : ℝ) : Measurable (F.density V t) := by
  have hm := (V t).measurable.mono (generated_le S.gaussian) le_rfl
  exact (hm.add (hm.comp S.reflect.measurable)).comp (F.stationary t).measurable

def insertion (V : Energy S) (hd : 0 < d) : Link μ where
  jump := untwisted P S.J (half_pos hd)
  w := V.full d
  meas := by
    have hm := V.measurable.mono (generated_le S.gaussian) le_rfl
    exact (measurable_const.mul (hm.add (hm.comp S.reflect.measurable))).exp
  moments := by
    have hh : AllLp μ (fun x => (V.half d x : ℂ)) :=
      fun p _ hp => (V.moments hd p hp).ofReal
    rw [V.factorization]
    simpa only [doubled, Complex.ofReal_mul, Function.comp_apply] using hh.mul (hh.pull S.reflect)
  op := (V.step hd).ins zero_shift
  acts := by
    rw [V.factorization]
    exact (V.step hd).ins_acts zero_shift

theorem cell (V : ℝ → Energy S) (a : ℝ) (hd : 0 < d) (i : ℕ) :
    F.Formula (edge a d i) (edge a d (i+1))
      (fun ω => Real.exp (-(d * F.density V (mid a d i) ω)))
      (((V (mid a d i)).step hd).op zero_shift) := by
  have hl := F.link (edge a d i) (mid a d i) (half_pos hd)
    (by unfold edge mid; ring) (Link.bare (untwisted P S.J (half_pos hd))) rfl
  have hr := F.link (mid a d i) (edge a d (i+1)) (half_pos hd)
    (by rw [edge_step]; unfold edge mid; ring) (insertion (V (mid a d i)) hd) rfl
  have he : (Link.bare (untwisted P S.J (half_pos hd))).w ∘ F.x (edge a d i) *
      ((insertion (V (mid a d i)) hd).w ∘ F.x (mid a d i)) =
      fun ω => Real.exp (-(d * F.density V (mid a d i) ω)) := by
    funext ω
    simp only [Pi.mul_apply,Function.comp_apply,Link.bare,one_mul,insertion,Energy.full,
      density,neg_mul]
  exact he ▸ hl.mul hr

theorem cells (V : ℝ → Energy S) (a : ℝ) (hd : 0 < d) (n : ℕ) :
    F.Formula a (edge a d n)
      (fun ω => Real.exp (-(∑ i ∈ Finset.range n, d * F.density V (mid a d i) ω)))
      (((List.range n).map fun i => ((V (mid a d i)).step hd).op zero_shift).prod) := by
  induction n with
  | zero => simpa using F.identity a
  | succ n ih =>
    have he := ih.mul (F.cell V a hd n)
    simp only [Finset.sum_range_succ,neg_add,Real.exp_add,List.range_succ,List.map_append,
      List.prod_append,List.map_singleton,List.prod_singleton]
    exact he

theorem sampled (V : ℝ → Energy S) (h : a < b) (m : ℕ) :
    F.Formula a b (weights (F.density V) a b m) (Mesh.product V a (sub_pos.mpr h) m) := by
  have he := F.cells V a (width_pos h m) (m+1)
  rw [edge_end] at he
  have hr : List.range (m+1) = (List.finRange (m+1)).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [hr,List.map_map] at he
  exact he

end Flow

end Ordered.MeridianApprox.FreeIntervals
end
