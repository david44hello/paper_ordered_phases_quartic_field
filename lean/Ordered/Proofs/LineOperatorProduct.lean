-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorGaussian
public import Ordered.Proofs.LineOperatorMoment
public import Ordered.Proofs.LineOperatorMartingale

/-! Section 22. A full endpoint density from the independent
Gaussian modes in the orthogonal sum and difference basis. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

namespace Oscillator
open ProbabilityTheory

variable {Z : Type} [m : MeasurableSpace Z] {ν ρ : Measure Z}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {s : Spectrum}

/-- Finite-dimensional Gaussian input. The same coordinates on the
endpoint pair generate its sigma field. Under independent endpoints
they are independent standard normals. The line law changes their
variances by the signed correlations, preserving independence. -/
structure Coordinates (ν ρ : Measure Z) (s : Spectrum) where
  z : ℕ → Z → ℝ
  meas : ∀ k, Measurable (z k)
  gen : (⨆ k, MeasurableSpace.comap (z k) inferInstance) = m
  independent : iIndepFun z ν
  line : iIndepFun z ρ
  base : ∀ k, ν.map (z k) = standard
  law : ∀ k, ρ.map (z k) = shifted (s.a k)

namespace Spectrum
variable (s : Spectrum)

def finite (n : ℕ) (u : Fin n → ℝ) := ∏ k, ratio (s.a k.val) (u k)

theorem finite_meas (n : ℕ) : Measurable (s.finite n) :=
  Finset.measurable_fun_prod _ fun k _ => (ratio_meas _).comp (measurable_pi_apply k)

theorem finite_pos (n : ℕ) (u : Fin n → ℝ) : 0 < s.finite n u :=
  Finset.prod_pos fun _ _ => ratio_pos _ _

theorem finite_law (n : ℕ) :
    Measure.pi (fun k : Fin n => shifted (s.a k.val)) =
      density (Measure.pi (fun _ : Fin n => standard)) (s.finite n) :=
  pi_density (ι := Fin n) (Z := fun _ => ℝ) (fun _ => standard)
    (fun k => shifted (s.a k.val)) (fun k => ratio (s.a k.val))
    (fun _ => ratio_meas _) (fun _ _ => (ratio_pos _ _).le)
    (fun k => density_eq (s.variance k.val))

theorem finite_moment (n : ℕ) :
    let M := Measure.pi (fun _ : Fin n => standard)
    Integrable (fun u => ‖s.finite n u‖ ^ s.power) M ∧
    (∫ u, ‖s.finite n u‖ ^ s.power ∂M) ≤ s.budget := by
  let F := fun (k : Fin n) x => ratio (s.a k.val) x ^ s.power
  have he : (fun u => ‖s.finite n u‖ ^ s.power) =
      fun u : Fin n → ℝ => ∏ k, F k (u k) := by
    funext u
    rw [Real.norm_of_nonneg (s.finite_pos n u).le]
    simp only [finite,F,ratio,← Real.exp_sum,← Real.exp_mul,Finset.sum_mul]
  have hi (k : Fin n) := moment (s.variance k.val) (s.admissible k.val)
  dsimp only
  rw [he,integral_fintype_prod_eq_prod F]
  refine ⟨Integrable.fintype_prod_dep (f := F) (μ := fun _ => standard)
    (fun k => (hi k).1), ?_⟩
  exact (Finset.prod_congr rfl (fun k _ => (hi k).2)).trans_le (s.product_le n)

end Spectrum

namespace Coordinates
variable (c : Coordinates ν ρ s)

def proj (n : ℕ) (x : Z) (k : Fin n) := c.z k.val x

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] in
theorem proj_meas (n : ℕ) : Measurable (c.proj n) :=
  Measurable.of_eval fun k => c.meas k.val

def filtration : Filtration ℕ m where
  seq n := MeasurableSpace.comap (c.proj n) inferInstance
  mono' := by
    intro i j hij
    let r := fun x : Fin j → ℝ => fun l : Fin i => x (Fin.castLE hij l)
    have hr : Measurable r := Measurable.of_eval fun l => measurable_pi_apply _
    exact (hr.comp (show Measurable[MeasurableSpace.comap (c.proj j) inferInstance]
      (c.proj j) from Measurable.of_comap_le le_rfl)).comap_le
  le' n := (c.proj_meas n).comap_le

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] in
theorem exhaustive : (⨆ n, c.filtration n) = m := by
  refine le_antisymm (iSup_le c.filtration.le) (c.gen.ge.trans ?_)
  refine iSup_le fun k => le_trans ?_ (le_iSup (fun n => c.filtration n) (k+1))
  exact ((measurable_pi_apply (Fin.last k)).comp
    (show Measurable[c.filtration (k+1)] (c.proj (k+1)) from
      Measurable.of_comap_le le_rfl)).comap_le

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] in
theorem base_proj (n : ℕ) :
    ν.map (c.proj n) = Measure.pi (fun _ : Fin n => standard) := by
  have h := c.independent.precomp (show Function.Injective (@Fin.val n) from Fin.val_injective)
  exact (h.map_fun_eq_pi_map (fun k => (c.meas _).aemeasurable)).trans
    (congrArg Measure.pi (funext fun k => c.base _))

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] in
theorem line_proj (n : ℕ) :
    ρ.map (c.proj n) = Measure.pi (fun k : Fin n => shifted (s.a k.val)) := by
  have h := c.line.precomp (show Function.Injective (@Fin.val n) from Fin.val_injective)
  exact (h.map_fun_eq_pi_map (fun k => (c.meas _).aemeasurable)).trans
    (congrArg Measure.pi (funext fun k => c.law _))

def likelihood (n : ℕ) := s.finite n ∘ c.proj n

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] in
theorem stage (n : ℕ) (E : Set Z) (hE : MeasurableSet[c.filtration n] E) :
    ρ E = ∫⁻ z in E, ENNReal.ofReal (c.likelihood n z) ∂ν := by
  obtain ⟨t,ht,rfl⟩ := hE
  rw [← Measure.map_apply (c.proj_meas n) ht,c.line_proj,s.finite_law,density,
    withDensity_apply _ ht,← c.base_proj, setLIntegral_map ht
      (s.finite_meas n).ennreal_ofReal (c.proj_meas n)]
  rfl

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] in
theorem bounded :
    (⨆ n, eLpNorm (c.likelihood n) (ENNReal.ofReal s.power) ν) < ∞ := by
  have hp : 0 < s.power := by linarith [s.two_lt]
  refine lt_of_le_of_lt (b := ENNReal.ofReal (s.budget ^ s.power⁻¹)) (iSup_le ?_)
    ENNReal.ofReal_lt_top
  intro n
  have hm : Measurable (fun u => ‖s.finite n u‖ ^ s.power) :=
    (s.finite_meas n).norm.pow_const _
  have hi := s.finite_moment n
  rw [← c.base_proj] at hi
  have hme : Measurable (c.likelihood n) := (s.finite_meas n).comp (c.proj_meas n)
  have hl : MemLp (c.likelihood n) (ENNReal.ofReal s.power) ν :=
    (lp_iff hme hp).mpr (hi.1.comp_measurable (c.proj_meas n))
  rw [hl.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact (integral_map (c.proj_meas n).aemeasurable hm.aestronglyMeasurable).symm.trans_le hi.2

include c in
theorem result : ρ ≪ ν ∧ MemLp (fun z => (ρ.rnDeriv ν z).toReal)
    (ENNReal.ofReal s.power) ν := by
  have hp : 1 < s.power := by linarith [s.two_lt]
  refine from_stages c.filtration c.exhaustive ?_ (fun n z => (s.finite_pos n _).le)
    c.stage ?_ ENNReal.ofReal_ne_top c.bounded
  · intro n
    exact ((s.finite_meas n).comp
      (show Measurable[c.filtration n] (c.proj n) from Measurable.of_comap_le le_rfl)).stronglyMeasurable
  · simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp) |>.mpr hp)

end Coordinates
end Oscillator
end Ordered.LineOperator
end
