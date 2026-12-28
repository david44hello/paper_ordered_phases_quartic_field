-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxMesh
public import Ordered.Proofs.PressureReflection

/-! Section 22. Linear quadrature inside the symmetric Wick pairing formula. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I J K L : Type} {m : ℕ}

def tensor (m : ℕ) (B : Matrix I J ℂ) : Matrix (Fin m → I) (Fin m → J) ℂ :=
  Matrix.of fun r s => ∏ i, B (r i) (s i)

theorem tensor_mul [Fintype J] (m : ℕ) (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    tensor m (A*B) = tensor m A * tensor m B := by
  ext r s
  simp only [tensor,Matrix.of_apply,Matrix.mul_apply,
    Fintype.prod_sum,Finset.prod_mul_distrib]

theorem tensor_conj (m : ℕ) (A : Matrix I J ℂ) : tensor m Aᴴ = (tensor m A)ᴴ := by
  ext r s
  simp [tensor]

def Sym (A : Matrix (Fin m → I) L ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) v j, A (v ∘ σ) j = A v j

theorem Sym.map [Fintype I] {A : Matrix (Fin m → I) L ℂ}
    (ha : Sym A) (B : Matrix J I ℂ) : Sym (tensor m B * A) := by
  intro σ v j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl I)) _ _ fun w => ?_
  change tensor m B (v ∘ σ) w * A w j =
    tensor m B v (w ∘ σ.symm) * A (w ∘ σ.symm) j
  rw [ha]
  congr 1
  unfold tensor
  simp only [Matrix.of_apply,Function.comp_apply]
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  rw [Equiv.symm_apply_apply]

theorem Sym.reindex [Fintype I] {A : Matrix (Fin m → I) L ℂ}
    (ha : Sym A) (C : Matrix I I ℂ) (σ : Equiv.Perm (Fin m)) :
    (powerKernel C m).submatrix id (fun v => v ∘ σ) * A = powerKernel C m * A := by
  ext v j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl I)) _ _ fun w => ?_
  change powerKernel C m v (w ∘ σ) * A w j = powerKernel C m v (w ∘ σ) * A (w ∘ σ) j
  rw [ha]

/-- Applying finite quadrature to each linear smear commutes exactly
with all cross pairings of Wick-ordered polynomials. -/
theorem wick_map [Fintype I] [Fintype J] (B : Matrix J I ℂ) (C : Matrix J J ℂ)
    {A : Matrix (Fin m → I) L ℂ} (ha : Sym A) :
    wickGram C m (tensor m B * A) = wickGram (Bᴴ * C * B) m A := by
  unfold wickGram
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [(ha.map B).reindex,ha.reindex]
  change (tensor m B * A)ᴴ * (tensor m C * (tensor m B * A)) =
    Aᴴ * (tensor m (Bᴴ * C * B) * A)
  rw [Matrix.conjTranspose_mul,tensor_mul,tensor_mul,tensor_conj]
  simp only [Matrix.mul_assoc]

structure PairPolys (I : Type) where
  degree : ℕ
  coeff : ∀ m, Matrix (Fin m → I) (Fin 2) ℂ
  symmetric : ∀ m, Sym (coeff m)

namespace PairPolys
variable [Fintype I] (p : PairPolys I)

def gram (C : Matrix I I ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ m ∈ Finset.range (p.degree+1), wickGram C m (p.coeff m)

def expand (B : Matrix J I ℂ) : PairPolys J where
  degree := p.degree
  coeff m := tensor m B * p.coeff m
  symmetric m := (p.symmetric m).map B

theorem gram_expand [Fintype J] (B : Matrix J I ℂ) (C : Matrix J J ℂ) :
    (p.expand B).gram C = p.gram (Bᴴ * C * B) := by
  exact Finset.sum_congr rfl fun i _ => wick_map B C (p.symmetric i)

theorem gram_continuous : Continuous p.gram := by
  apply continuous_finsetSum
  intro m _
  apply continuous_finsetSum
  intro σ _
  apply continuous_matrix
  intro i j
  simp only [Matrix.mul_apply,Matrix.submatrix_apply,powerKernel,Matrix.of_apply]
  refine continuous_finsetSum _ fun _ _ => continuous_const.mul ?_
  refine continuous_finsetSum _ fun _ _ => Continuous.mul ?_ continuous_const
  exact continuous_finsetProd _ fun _ _ => continuous_id.matrix_elem _ _

end PairPolys

end Ordered.MeridianApprox
end
