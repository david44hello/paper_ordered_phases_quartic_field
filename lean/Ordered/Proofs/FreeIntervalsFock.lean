-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsRotations

/-! §22. Explicit one-particle embedding in the symmetric Fock space.
The reflected raw smear is constructed by reversing the angular mode. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open ProbabilityTheory Ordered.RingModes.Noise
namespace OU

open MeridianDensity SlabTransfer MeridianDensity.Rings
open scoped Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Rings E) (e : OrthonormalBasis (Index E) ℂ E)

def particle (v : First E) : Space E := lp.single 2 1 (wick e fun _ => v)

omit [FiniteDimensional ℂ E] in
theorem particle_at (v : First E) (w : Word (Index E) 1) :
    (particle e v 1).val w = MeridianDensity.coord e v (w 0) := by
  rw [particle,lp.single_apply_self,wick]
  simp [orbit_apply,pure_apply]

omit [FiniteDimensional ℂ E] in
theorem particle_off (v : First E) (m : ℕ) (h : m ≠ 1) :
    particle e v m = 0 := by
  rw [particle,lp.single_apply_ne _ _ _ h]

def embed : First E →ₗ[ℂ] Space E where
  toFun := particle e
  map_add' x y := by
    apply MeridianDensity.Symbol.ext
    intro m w
    by_cases h : m = 1
    · subst m
      change (particle e (x+y) 1).val w =
        (particle e x 1).val w + (particle e y 1).val w
      simp [particle_at,MeridianDensity.coord]
    change (particle e (x+y) m).val w =
      (particle e x m).val w + (particle e y m).val w
    simp [particle_off _ _ _ h]
  map_smul' c x := by
    apply MeridianDensity.Symbol.ext
    intro m w
    by_cases h : m = 1
    · subst m
      change (particle e (c • x) 1).val w = c * (particle e x 1).val w
      simp [particle_at,MeridianDensity.coord]
    change (particle e (c • x) m).val w = c * (particle e x m).val w
    simp [particle_off _ _ _ h]

def field (J : Space E ≃ₗᵢ[ℂ] H μ) : First E →ₗ[ℂ] H μ := J.toLinearEquiv.toLinearMap.comp (embed e)

omit [FiniteDimensional ℂ E] in
theorem field_off (J : Space E ≃ₗᵢ[ℂ] H μ) (v : First E) (m : ℕ) (h : m ≠ 1) :
    J.symm (field e J v) m = 0 := by
  change J.symm (J (particle e v)) m = 0
  rw [J.symm_apply_apply,particle_off e v m h]

omit [FiniteDimensional ℂ E] in
theorem field_at (J : Space E ≃ₗᵢ[ℂ] H μ) (v : First E) (w : Word (Index E) 1) :
    (J.symm (field e J v) 1).val w = MeridianDensity.coord e v (w 0) := by
  change (J.symm (J (particle e v)) 1).val w = _
  rw [J.symm_apply_apply,particle_at]

abbrev Label (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := Smear × Index E

def rawSide (b : Bool) (l : Label E) : First E := by
  refine ⟨fun k => coeffSide l.1 b k • P.raw e k (e l.2),?_⟩
  rw [memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat,norm_smul,mul_pow]
  have he (k : ℤ) : ‖coeffSide l.1 b k‖ = ‖l.1.coeff k‖ := by cases b <;> simp [coeffSide]
  simp_rw [he]
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun k => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (P.raw_bound e k (e l.2)) 2) (sq_nonneg _))
    (l.1.summable_sq.mul_right (‖e l.2‖^2))

def direction (b : Bool) (l : Label E) : First E :=
  ((Real.sqrt (2*π) : ℂ)⁻¹) • rawSide P e b l

theorem direction_coord (b : Bool) (l : Label E) (k : ℤ) (i : Index E) :
    MeridianDensity.coord e (direction P e b l) (k,i) =
      coeffSide l.1 b k * (P.basis k).repr (e l.2) i * normal P k i := by
  change e.repr ((Real.sqrt (2*π) : ℂ)⁻¹ •
    (coeffSide l.1 b k • P.rebase e k (diagonal (P.basis k)
      (fun i => (P.weight 0 k i : ℂ)) (e l.2)))) i = _
  simp only [map_smul,PiLp.smul_apply,smul_eq_mul,rebase_apply,diagonal_apply,
    WienerIto.normalization,Complex.ofReal_mul]
  have h : (Real.sqrt (2*π) : ℂ) ≠ 0 := by positivity
  field_simp

theorem coeff_reflect (s : Smear) (k : ℤ) : s.coeff (-k) = conj (s.coeff k) := by
  rw [Smear.coeff,Smear.coeff]
  apply congrArg (conj : ℂ → ℂ)
  rw [← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp [wave,Complex.real_smul,← Complex.exp_conj]

theorem direction_reflect (l : Label E) (k : ℤ) :
    direction P e false l (-k) = direction P e true l k := by
  apply e.repr.injective
  ext i
  change MeridianDensity.coord e _ (-k,i) = MeridianDensity.coord e _ (k,i)
  rw [direction_coord,direction_coord]
  simp only [coeffSide,Bool.false_eq_true,ite_false,ite_true,coeff_reflect,
    normal,basis,omega,eigen,pencil,Int.cast_neg,neg_sq]

end OU

end Ordered.MeridianApprox.FreeIntervals
end
