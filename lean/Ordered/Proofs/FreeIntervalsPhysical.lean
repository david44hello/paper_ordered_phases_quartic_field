-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FinitePartsScalar
public import Ordered.Proofs.FreeIntervalsAssembly

/-! §§22–23. A finite family of single-slice cutoffs for the actual
rising interaction. One needs four fixed choices of coefficients. The
cube term uses the quartic coefficient twice. -/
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

namespace Cutoff

variable (D : Cutoff S)

def limitLp : Lp ℝ 2 μ := D.limit.choose_spec.2.1.toLp _

theorem limitLp_ae : ⇑D.limitLp =ᵐ[μ] D.energy.V := MemLp.coeFn_toLp _

theorem tendsto_half : Tendsto (fun n => halfLp (D.half n)) atTop (𝓝 D.limitLp) := by
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete D.cauchy
  have h := (tendstoInMeasure_of_tendsto_Lp hu).congr_left (fun i => halfLp_ae (D.half i))
  have ha := D.limit.choose_spec.2.2.choose_spec
  have he := tendstoInMeasure_ae_unique (h.comp ha.1.tendsto_atTop)
    (tendstoInMeasure_of_tendsto_ae
      (fun i => ((D.half _).property.measurable S.gaussian.meas).aestronglyMeasurable) ha.2)
  have hh : u = D.limitLp := Lp.ext (he.trans D.limitLp_ae.symm)
  rw [← hh]
  exact hu

end Cutoff

/-- The two finite parts are supplied as continuous functions of the dilation
on [1,5], matching the fixed-radius convention of §10. -/
structure Couplings (R : ℝ) where
  lam : ℝ
  positive : 0 < lam
  mass : ℝ
  B : ℝ → ℝ
  J : ℝ → ℝ
  hB : ContinuousOn B (Icc 1 5)
  hJ : ContinuousOn J (Icc 1 5)

namespace Couplings
variable {R : ℝ} (C : Couplings R)

/-- The coefficient of the integrated Wick square. -/
def quadratic (a : ℝ) := FiniteParts.residualMass R C.mass C.lam C.B C.J a / 2

theorem continuous_quadratic : ContinuousOn C.quadratic (Icc 1 5) := by
  unfold quadratic FiniteParts.residualMass
  have hb := C.hB
  have hj := C.hJ
  fun_prop

theorem bounded : ∃ M : ℝ, 0 < M ∧ ∀ a ∈ Icc 1 5, |C.quadratic a| ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn C.continuous_quadratic
  exact ⟨max 1 M,lt_of_lt_of_le one_pos (le_max_left _ _),fun a ha =>
    (Real.norm_eq_abs _).symm.le.trans ((hM a ha).trans (le_max_right _ _))⟩

/-- Harmless continuation off the outward arc. -/
def dilation (R t : ℝ) := max 1 (min 5 (rise R t))

theorem dilation_mem (R t : ℝ) : dilation R t ∈ Icc 1 5 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem continuous_dilation (R : ℝ) : Continuous (dilation R) := by
  unfold dilation rise
  fun_prop

theorem on_arc (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc 0 (halfTime R)) :
    dilation R t = rise R t := by
  have h := rise_mem hR ht
  rw [dilation,min_eq_right h.2,max_eq_right h.1]

def coefficients (M t : ℝ) : Fin 4 → ℝ :=
  let a := dilation R t
  let x := (a-1)/12
  let y := a^2/75
  let z := (C.quadratic a + M)/(6*M)
  ![1-x-y-z,x,y,z]

theorem total (M t : ℝ) : ∑ i, C.coefficients M t i = 1 := by
  simp [coefficients,Fin.sum_univ_succ]
  ring

theorem nn {M : ℝ} (hM : 0 < M) (hb : ∀ a ∈ Icc 1 5, |C.quadratic a| ≤ M)
    (t : ℝ) (i : Fin 4) : 0 ≤ C.coefficients M t i := by
  let a := dilation R t
  have ha : a ∈ Icc 1 5 := dilation_mem R t
  have hq := abs_le.mp (hb a ha)
  have hx : (a-1)/12 ≤ 1/3 := by linarith [ha.2]
  have hy : a^2/75 ≤ 1/3 := by nlinarith [ha.1,ha.2]
  have hz : (C.quadratic a+M)/(6*M) ≤ 1/3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hq.2]
  change 0 ≤ (![1-(a-1)/12-a^2/75-(C.quadratic a+M)/(6*M),
    (a-1)/12,a^2/75,(C.quadratic a+M)/(6*M)] : Fin 4 → ℝ) i
  fin_cases i <;> simp only [Fin.zero_eta,Fin.isValue,Matrix.cons_val_zero,
    Matrix.cons_val_one,Fin.reduceFinMk]
  · linarith
  · linarith [ha.1]
  · exact div_nonneg (sq_nonneg a) (by norm_num : (0:ℝ) ≤ 75)
  · exact div_nonneg (by linarith [hq.1]) (by positivity)

theorem continuous_coeff (M : ℝ) (i : Fin 4) :
    Continuous (fun t => C.coefficients M t i) := by
  have hd := continuous_dilation R
  have hq : Continuous (fun t => C.quadratic (dilation R t)) :=
    C.continuous_quadratic.comp_continuous hd (dilation_mem R)
  fin_cases i <;> simp [coefficients] <;> fun_prop

/-- x is the weighted Wick fourth power, y the weighted Wick square
with the line cube row for unit coupling, and z the unweighted-by-mass
Wick square. All three include ring weights and angular integration. -/
def interaction (a x y z : ℝ) :=
  C.lam * a * x + 48 * (C.lam * a)^2 * y + C.quadratic a * z

/-- Four fixed vertices, all with strictly positive quartic coefficient. -/
def vertex (M x y z : ℝ) : Fin 4 → ℝ :=
  ![C.lam*x-M*z,13*C.lam*x-M*z,
    C.lam*x+3600*C.lam^2*y-M*z,C.lam*x+5*M*z]

theorem interpolate {M : ℝ} (hM : 0 < M) (t x y z : ℝ) :
    (∑ i, C.coefficients M t i * C.vertex M x y z i) =
      C.interaction (dilation R t) x y z := by
  simp [coefficients,vertex,interaction,Fin.sum_univ_succ]
  field_simp
  ring

/-- The four cutoffs may share one family of three smooth half-smear
polynomials. The asserted compatibility is entirely at finite cutoff. -/
structure Data (C : Couplings R) (S : Slice P μ ι) where
  M : ℝ
  pos : 0 < M
  bound : ∀ a ∈ Icc 1 5, |C.quadratic a| ≤ M
  quartic : ℕ → Ω → ℝ
  cube : ℕ → Ω → ℝ
  second : ℕ → Ω → ℝ
  corners : Fin 4 → Cutoff S
  finite : ∀ n i x, ((corners i).half n).val x =
    C.vertex M (quartic n x) (cube n x) (second n x) i

namespace Data
variable {C} (D : C.Data S)

def mixture : Mixture S (Fin 4) :=
  Cutoff.mixture D.corners (C.coefficients D.M) (C.continuous_coeff D.M)
    (C.nn D.pos D.bound) (C.total D.M)

def V := D.mixture.energy

def halfSum (t : ℝ) (n : ℕ) :=
  ∑ i, C.coefficients D.M t i • halfLp ((D.corners i).half n)

def halfLimit (t : ℝ) :=
  ∑ i, C.coefficients D.M t i • (D.corners i).limitLp

theorem half_tendsto (t : ℝ) : Tendsto (D.halfSum t) atTop (𝓝 (D.halfLimit t)) :=
  tendsto_finsetSum _ fun i _ => tendsto_const_nhds.smul (D.corners i).tendsto_half

theorem limit_ae (t : ℝ) : ⇑(D.halfLimit t) =ᵐ[μ] (D.V t).V := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (i : Fin 4) : ⇑(C.coefficients D.M t i • (D.corners i).limitLp) =ᵐ[μ]
      C.coefficients D.M t i • (D.corners i).energy.V :=
    (Lp.coeFn_smul _ _).trans ((D.corners i).limitLp_ae.const_smul _)
  refine (eventuallyEq_sum (s := Finset.univ) fun i _ => h i).trans
    (ae_of_all _ fun x => ?_)
  rw [Finset.sum_apply]
  rfl

theorem finite_ae (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc 0 (halfTime R)) (n : ℕ) :
    ⇑(D.halfSum t n) =ᵐ[μ] fun x =>
      C.interaction (rise R t) (D.quartic n x) (D.cube n x) (D.second n x) := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (i : Fin 4) : ⇑(C.coefficients D.M t i • halfLp ((D.corners i).half n)) =ᵐ[μ]
      C.coefficients D.M t i • ((D.corners i).half n).val :=
    (Lp.coeFn_smul _ _).trans ((halfLp_ae _).const_smul _)
  refine (eventuallyEq_sum (s := Finset.univ) fun i _ => h i).trans
    (ae_of_all _ fun x => ?_)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,D.finite,C.interpolate D.pos,on_arc hR ht]

theorem physical (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc 0 (halfTime R)) :
    TendstoInMeasure μ (fun n x =>
      C.interaction (rise R t) (D.quartic n x) (D.cube n x) (D.second n x))
      atTop (D.V t).V :=
  (tendstoInMeasure_of_tendsto_Lp (D.half_tendsto t)).congr (D.finite_ae hR ht) (D.limit_ae t)

end Data
end Couplings

end Ordered.MeridianApprox.FreeIntervals
end
