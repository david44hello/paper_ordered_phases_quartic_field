-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxMoments
public import Ordered.Proofs.MeridianApproxRegression

/-! Section 22. Finite Gaussian polynomial Wick expansion. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open Matrix
open scoped Nat Matrix.Norms.L2Operator

section Transform
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-- An ordinary polynomial written as a finite sum of powers of
linear forms. The two columns are the two positive-half tests. -/
structure Powers (I J : Type) where
  degree : ℕ
  n : J → ℕ
  bound : ∀ j, n j ≤ degree
  dir : Matrix I J ℂ
  amp : Matrix J (Fin 2) ℂ
  V : J → ℂ → ℂ
  analytic : ∀ j, AnalyticOnNhd ℂ (V j) (band 1)

def repeatMatrix (J : Type) [DecidableEq J] (m : ℕ) : Matrix (Fin m → J) J ℂ :=
  Matrix.of fun w a => if w = (fun _ => a) then 1 else 0

theorem repeat_power (m : ℕ) (C : Matrix J J ℂ) :
    (repeatMatrix J m)ᴴ * powerKernel C m * repeatMatrix J m = Matrix.of (fun a b => (C a b)^m) := by
  ext a b
  rw [Matrix.mul_apply,Fintype.sum_eq_single (fun _ => b)]
  · rw [Matrix.mul_apply,Fintype.sum_eq_single (fun _ => a)]
    · simp [repeatMatrix,powerKernel]
    · intro v hv
      simp [repeatMatrix,hv]
  · intro v hv
    simp [repeatMatrix,hv]

theorem repeat_sym (m : ℕ) {L : Type} (A : Matrix J L ℂ) : Sym (repeatMatrix J m * A) := by
  intro σ w j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : w ∘ σ = (fun _ => i) ↔ w = fun _ => i := by
    refine ⟨fun h => funext fun k => ?_,fun h => by rw [h]; rfl⟩
    simpa using congrFun h (σ.symm k)
  simp only [repeatMatrix,Matrix.of_apply,e]

namespace Powers
variable (F : Powers I J)

def col (m : ℕ) (z : ℂ) : Matrix J (Fin 2) ℂ :=
  Matrix.of fun a i => F.amp a i * Moments.coefficient (F.n a) m (F.V a z)

def normal (m : ℕ) (z : ℂ) :=
  tensor m F.dir * (repeatMatrix J m * F.col m z)

omit [Fintype I] in
theorem symmetric (m : ℕ) (z : ℂ) : Sym (F.normal m z) :=
  (repeat_sym m _).map _

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem col_holo (m : ℕ) (a : J) (i : Fin 2) :
    AnalyticOnNhd ℂ (fun z => F.col m z a i) (band 1) :=
  analyticOnNhd_const.mul (Moments.coeff_analytic (F.analytic a) _ _)

def wick : WickPair I where
  degree := F.degree
  A z m := F.normal m z
  symm z m := F.symmetric m z
  holo m w j := by
    simp only [normal,Matrix.mul_apply]
    refine Finset.analyticOnNhd_fun_sum _ fun v _ => analyticOnNhd_const.mul ?_
    exact Finset.analyticOnNhd_fun_sum _ fun a _ => analyticOnNhd_const.mul (F.col_holo m a j)

def mixed (C : Matrix I I ℂ) := F.dirᴴ * C * F.dir

theorem reduce (m : ℕ) (z : ℂ) (C : Matrix I I ℂ) (σ : Equiv.Perm (Fin m)) :
    (F.normal m (conj z))ᴴ * ((powerKernel C m).submatrix id (fun v => v ∘ σ) *
        F.normal m z) =
      (F.col m (conj z))ᴴ * Matrix.of (fun a b => (F.mixed C a b)^m) * F.col m z := by
  rw [(F.symmetric m z).reindex, ← repeat_power]
  change (F.normal m (conj z))ᴴ * (tensor m C * F.normal m z) =
    (F.col m (conj z))ᴴ * ((repeatMatrix J m)ᴴ * tensor m (F.mixed C) * repeatMatrix J m) * F.col m z
  rw [mixed,tensor_mul,tensor_mul,tensor_conj]
  simp only [normal,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem wick_expand (C : Matrix I I ℂ) (z : ℂ) (i j : Fin 2) :
    F.wick.form C z i j =
      ∑ a, ∑ b, ∑ m ∈ Finset.range (F.degree+1), (m ! : ℂ) *
        (conj (F.col m (conj z) a i) * F.mixed C a b ^ m * F.col m z b j) := by
  simp only [WickPair.form,wick,F.reduce,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.mul_apply,Matrix.of_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Finset.sum_mul]
  simp only [nsmul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Finset.sum_comm (f := fun a b =>
    ∑ m ∈ Finset.range (F.degree+1), (m ! : ℂ) *
      (conj (F.col m (conj z) a i) * F.mixed C a b ^ m * F.col m z b j))).symm
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

end Powers
end Transform

end Ordered.MeridianApprox
end
