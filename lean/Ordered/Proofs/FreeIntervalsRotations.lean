-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsFirst

/-! §22. Explicit real sine/cosine coordinates, rotations and reflection
on the product Gaussian measure. Each nonzero harmonic uses two slots. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open ProbabilityTheory Ordered.RingModes.Noise
namespace OU

open MeridianDensity MeridianDensity.Rings

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem signed_bound (n : ℕ) :
    ((n / 2 : ℕ) : ℝ) ≤ |((Equiv.intEquivNat.symm n : ℤ) : ℝ)| := by
  obtain ⟨k,rfl⟩ := Equiv.intEquivNat.surjective n
  rw [Equiv.symm_apply_apply]
  have he : Equiv.intEquivNat k / 2 ≤ k.natAbs := by
    cases k with
    | ofNat n =>
      change (2*n) / 2 ≤ n
      omega
    | negSucc n =>
      change (2*n+1) / 2 ≤ n+1
      omega
  simpa using (show ((Equiv.intEquivNat k / 2 : ℕ) : ℝ) ≤ (k.natAbs : ℝ)
    from by exact_mod_cast he)

section
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NeZero (Module.finrank ℂ E)]

def channels : ℕ ≃ Modes (Index E) :=
  (Nat.divModEquiv (Module.finrank ℂ E)).trans
    (Equiv.prodCongr Equiv.intEquivNat.symm (Equiv.refl _))

def enumeration : Enumeration E where
  k n := (channels E n).1
  index n := (channels E n).2
  size := Module.finrank ℂ E * 2
  pos := Nat.mul_pos (NeZero.pos _) (by decide)
  lower i := by rw [← Nat.div_div_eq_div_mul]; exact signed_bound _

def mate (i : ℕ) := (channels E).symm (-(channels E i).1,(channels E i).2)

theorem channel_mate (i : ℕ) :
    channels E (mate E i) = (-(channels E i).1,(channels E i).2) :=
  (channels E).apply_symm_apply _

theorem mate_mate (i : ℕ) : mate E (mate E i) = i := by
  apply (channels E).injective
  rw [channel_mate,channel_mate]
  simp

theorem mate_eq (i j : ℕ) : mate E i = j ↔ i = mate E j :=
  ⟨fun h => h ▸ (mate_mate E i).symm,fun h => h.symm ▸ mate_mate E j⟩

def angle (r : ℝ) (i : ℕ) := ((channels E i).1 : ℝ) * r

theorem angle_mate (r : ℝ) (i : ℕ) : angle E r (mate E i) = -angle E r i := by
  rw [angle,channel_mate]
  simp [angle]

def rotateCoord (r : ℝ) (i : ℕ) : State → ℝ :=
  Real.cos (angle E r i) • eval i - Real.sin (angle E r i) • eval (mate E i)

def rotate (r : ℝ) (ω : State) (i : ℕ) := rotateCoord E r i ω

def flipSign (i : ℕ) : ℝ := if (channels E i).1 < 0 then -1 else 1

def reflect (ω : State) (i : ℕ) := flipSign E i * ω i
end

variable (R : Rate)

include R in
theorem eval_mean (i : ℕ) : (∫ s, eval i s ∂μ) = 0 := by
  have he := integral_map ((x_meas R 0).aemeasurable (μ := law))
    (eval_meas i).aestronglyMeasurable
  rw [(stationary R 0).map_eq] at he
  exact he.trans (mean R _ _)

include R in
theorem eval_cov (i j : ℕ) : covariance (eval i) (eval j) μ = if i = j then 1 else 0 := by
  have he := covariance_map ((eval_meas i).aestronglyMeasurable)
    ((eval_meas j).aestronglyMeasurable) ((x_meas R 0).aemeasurable (μ := law))
  rw [(stationary R 0).map_eq] at he
  exact he.trans (by simpa using! cov R 0 0 i j)

include R in
theorem eval_mem (i : ℕ) : MemLp (eval i) 2 μ :=
  ((eval_gaussian R).hasGaussianLaw_eval i).memLp_two

section
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NeZero (Module.finrank ℂ E)]

include R

theorem reflect_preserves : MeasurePreserving (reflect E) μ μ := by
  apply standard (Y := fun i => flipSign E i • eval i)
    (fun i => (eval_meas _).const_smul _) ((eval_gaussian R).smul (flipSign E))
  · intro i
    simp only [Pi.smul_apply,integral_smul,eval_mean R,smul_zero]
  intro i j
  rw [covariance_smul_left,covariance_smul_right,eval_cov R]
  by_cases h : i = j
  · subst j
    unfold flipSign
    split_ifs <;> norm_num
  simp [h]

theorem rotate_gaussian (r : ℝ) : IsGaussianProcess (rotateCoord E r) μ := by
  apply (eval_gaussian R).of_isGaussianProcess
  intro i
  let I : Finset ℕ := {i,mate E i}
  let L (j : ℕ) (h : j ∈ I) : (I → ℝ) →L[ℝ] ℝ := .proj ⟨j,h⟩
  exact ⟨I,Real.cos (angle E r i) • L i (by simp [I]) -
    Real.sin (angle E r i) • L (mate E i) (by simp [I]),fun _ => rfl⟩

theorem rotate_cov (r : ℝ) (i j : ℕ) :
    covariance (rotateCoord E r i) (rotateCoord E r j) μ =
      if i = j then 1 else 0 := by
  rw [rotateCoord,rotateCoord,covariance_sub_sub ((eval_mem R _).const_smul _)
    ((eval_mem R _).const_smul _) ((eval_mem R _).const_smul _) ((eval_mem R _).const_smul _)]
  simp only [covariance_smul_left,covariance_smul_right,eval_cov R,
    (show Function.Injective (mate E) from Function.LeftInverse.injective (mate_mate E)).eq_iff]
  by_cases h : i = j
  · subst j
    by_cases hi : mate E i = i
    · have hz : angle E r i = 0 := by
        have hh := angle_mate E r i
        rw [hi] at hh
        linarith
      simp [hz]
    simp only [ite_true,ite_eq_right hi,ite_eq_right (Ne.symm hi)]
    nlinarith [Real.sin_sq_add_cos_sq (angle E r i)]
  by_cases k : mate E i = j
  · subst j
    simp only [angle_mate,mate_mate,Real.cos_neg,Real.sin_neg,ite_true,ite_eq_right h]
    ring
  simp [k,h,show i ≠ mate E j from mt (mate_eq E i j).mpr k]

theorem rotate_preserves (r : ℝ) : MeasurePreserving (rotate E r) μ μ := by
  refine standard (Y := rotateCoord E r) (fun i =>
    ((eval_meas _).const_smul _).sub ((eval_meas _).const_smul _))
    (rotate_gaussian R E r) ?_ (rotate_cov R E r)
  intro i
  rw [rotateCoord,integral_sub' (((eval_mem R _).const_smul _).integrable (by norm_num))
    (((eval_mem R _).const_smul _).integrable (by norm_num))]
  simp only [Pi.smul_apply,integral_smul,eval_mean R,smul_zero,sub_zero]

end
end OU

end Ordered.MeridianApprox.FreeIntervals
end
