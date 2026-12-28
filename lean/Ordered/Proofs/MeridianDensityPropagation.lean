-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityFree

/-! Section 22. The free propagation of positive-half Wick polynomials. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem Smear.interval (s : Smear) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun t => (s.f t : ℂ)) (-k) =
      (2 * Real.pi)⁻¹ • conj (s.coeff k) := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero,neg_neg,one_div,
    Smear.coeff, starRingEnd_self_apply,intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hs : ∀ t, t ∉ Ioc (0:ℝ) (2 * Real.pi) → s.f t = 0 := by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact ht ⟨(s.half h).1,by linarith [(s.half h).2,Real.pi_pos]⟩
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 (2*Real.pi))
    (f := fun t => s.f t • wave k t) (fun t ht => by rw [hs t ht,zero_smul])]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  change AddCircle.fourier k (t : Angular.Angle) • (s.f t : ℂ) = s.f t • wave k t
  rw [wave_on_circle,smul_eq_mul,Complex.real_smul,mul_comm]

theorem Smear.summable_sq (s : Smear) : Summable (fun k => ‖s.coeff k‖ ^ 2) := by
  have h : MemLp (fun t => (s.f t : ℂ)) 2 (volume.restrict (Ioc 0 (2*Real.pi))) :=
    (s.smooth.continuous.memLp_of_hasCompactSupport s.compact).ofReal
  have hs := (AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos h).summable
  have ht := (hs.comp_injective (show Function.Injective (fun k : ℤ => -k) from neg_injective)).mul_left ((2*Real.pi)^2)
  refine ht.congr fun k => ?_
  dsimp
  rw [s.interval, norm_smul,Complex.norm_conj,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  field_simp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Smear fields before propagation may have no exponential decay. -/
def rawSmear (T : ℤ → E →L[ℂ] E) (hT : ∀ k x, ‖T k x‖ ≤ ‖x‖)
    (s : Smear) (w : E) : First E := by
  refine ⟨fun k => s.coeff k • T k w, ?_⟩
  rw [memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, norm_smul, mul_pow]
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hT k w) 2)
      (sq_nonneg _)) (s.summable_sq.mul_right (‖w‖^2))

namespace Rings

variable (P : Rings E) (e : OrthonormalBasis (Index E) ℂ E) {b : ℝ}

/-- Label every ring eigenspace by a fixed copy of E. The actual
diagonalizing basis can depend on k. -/
def rebase (k : ℤ) : E ≃ₗᵢ[ℂ] E := (P.basis k).repr.trans e.repr.symm

theorem rebase_apply (k : ℤ) (x : E) (i : Index E) :
    e.repr (P.rebase e k x) i = (P.basis k).repr x i := by
  change e.repr (e.repr.symm ((P.basis k).repr x)) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]

def rotatedPropagator (hb : 0 < b) : Propagator E where
  T k := (P.rebase e k).toLinearIsometry.toContinuousLinearMap.comp ((P.propagated hb).T k)
  a := (P.propagated hb).a
  pos := (P.propagated hb).pos
  bound k x := ((P.rebase e k).norm_map _).trans_le ((P.propagated hb).bound k x)
  onto k := (P.rebase e k).surjective.comp ((P.propagated hb).onto k)

def raw (k : ℤ) : E →L[ℂ] E :=
  (P.rebase e k).toLinearIsometry.toContinuousLinearMap.comp
    (diagonal (P.basis k) fun i => (P.weight 0 k i : ℂ))

theorem raw_bound (k : ℤ) (x : E) : ‖P.raw e k x‖ ≤ ‖x‖ := by
  refine ((P.rebase e k).norm_map _).trans_le ((diagonal_bound (P.basis k)
    (d := fun i => (P.weight 0 k i : ℂ)) zero_le_one ?_ x).trans_eq (one_mul _))
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (P.weight_pos 0 k i),
    weight,neg_zero,zero_mul,Real.exp_zero]
  exact div_le_self zero_le_one (Real.one_le_sqrt.mpr (by linarith [P.one_le k i]))

def unpropagated : Test E →ₗ[ℂ] First E :=
  Finsupp.linearCombination ℂ (fun x : Smear × E =>
    rawSmear (P.raw e) (P.raw_bound e) x.1 x.2)

theorem test_coord (hb : 0 < b) (p : Test E) (u : Modes (Index E)) :
    coord e (test (P.rotatedPropagator e hb) p) u =
      (P.free hb.le).value u * coord e (P.unpropagated e p) u := by
  classical
  induction p using Finsupp.induction_linear with
  | zero => simp [coord]
  | add p q hp hq =>
    have hadd (v w : First E) : coord e (v+w) u = coord e v u + coord e w u := by
      simp [coord]
    rw [map_add,map_add,hadd,hadd,hp,hq,mul_add]
  | single x c =>
    rw [test,unpropagated,Finsupp.linearCombination_single,Finsupp.linearCombination_single]
    change e.repr (c • (x.1.coeff u.1 • (P.rebase e u.1 (diagonal (P.basis u.1)
        (fun i => (P.weight b u.1 i : ℂ)) x.2)))) u.2 =
      (P.free hb.le).value u * e.repr (c • (x.1.coeff u.1 • (P.rebase e u.1
        (diagonal (P.basis u.1) (fun i => (P.weight 0 u.1 i : ℂ)) x.2)))) u.2
    simp only [map_smul,PiLp.smul_apply,smul_eq_mul,rebase_apply,diagonal_apply,
      free_value,weight,neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_div,Complex.ofReal_one]
    ring

end Rings

section Wick

variable {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℂ E) (D : Symbol ι)

omit [FiniteDimensional ℂ E] in
theorem wick_map {m : ℕ} (u v : Fin m → First E)
    (h : ∀ i p, coord e (v i) p = D.value p * coord e (u i) p) :
    D.symmetricPower m (wick e u) = wick e v := by
  rw [wick, wick, map_smul]
  congr 1
  apply Subtype.ext
  apply lp.ext
  funext w
  change D.multiplier w * orbitSum e u w = orbitSum e v w
  rw [orbit_apply,orbit_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by
    simp only [pure_apply,Function.comp_apply,h,Finset.prod_mul_distrib,Symbol.multiplier]

omit [Fintype ι] in
theorem second_single {m : ℕ} (x : Chaos ι m) :
    D.second (lp.single 2 m x) = lp.single 2 m (D.symmetricPower m x) := by
  apply lp.ext
  funext n
  change D.symmetricPower n (lp.single 2 m x n) = _
  by_cases hn : n = m
  · subst n
    rw [lp.single_apply_self,lp.single_apply_self]
  rw [lp.single_apply_ne _ _ _ hn,lp.single_apply_ne _ _ _ hn,map_zero]

end Wick

namespace Rings

variable (P : Rings E) (e : OrthonormalBasis (Index E) ℂ E) {b : ℝ}

def rawWick (p : Monomial E) : Fock (Index E) :=
  lp.single 2 p.1 (wick e (P.unpropagated e ∘ p.2))

def rawPolynomial : Polynomial E →ₗ[ℂ] Fock (Index E) :=
  Finsupp.linearCombination ℂ (P.rawWick e)

theorem propagate (hb : 0 < b) (p : Polynomial E) :
    (P.free hb.le).second (P.rawPolynomial e p) =
      polynomial e (P.rotatedPropagator e hb) p := by
  classical
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | single x c =>
    rw [rawPolynomial,polynomial,Finsupp.linearCombination_single,Finsupp.linearCombination_single,
      map_smul,rawWick,monomial,second_single]
    congr 2
    exact wick_map e (P.free hb.le) _ _ (fun i u => P.test_coord e hb (x.2 i) u)

theorem propagated_dense [CompleteSpace E] (hb : 0 < b) :
    DenseRange (fun p => (P.free hb.le).second (P.rawPolynomial e p)) := by
  simp_rw [P.propagate e hb]
  exact poly_dense e _

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : ℤ → Submodule ℂ H} {R κ : ℝ}

/-- Direct Section 22 interface on the actual vectors P_b F. Only the Gaussian
identification, zero-mode vacuum and the four Wick entry limits remain external. -/
theorem testLimits_of_wick [CompleteSpace E] (hb : 0 < b)
    (J : Fock (Index E) ≃ₗᵢ[ℂ] H) (L : List (ShiftBlock M R κ))
    (h0 : J (vacuum _) ∈ M 0)
    (h : ∀ p : Polynomial E, ∃ y : H, ∀ k : ℕ, 0 < k → ∃ W : ℕ → WickSample,
      Tendsto (fun l => (W l).gram) atTop
        (𝓝 (endpointGram (ShiftBlock.twist L) k (J (vacuum _))
          (J ((P.free hb.le).second (P.rawPolynomial e p))) y))) :
    ShiftBlock.TestLimits L := by
  simp_rw [P.propagate e hb] at h
  exact testLimits e _ J L h0 h

end Rings

end Ordered.MeridianDensity
end
