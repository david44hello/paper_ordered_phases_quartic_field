-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PressurePair
public import Mathlib.Analysis.InnerProductSpace.Completion

@[expose] public section
noncomputable section

namespace Ordered.Pressure

open Filter Topology

/-! ## The first-factor character of an arbitrary completed tensor

Taking a partial inner product in the second factor commutes with every
first-factor operator. Thus all slices of a vector of character n belong
to the single-slice sector n. This argument works for an arbitrary family
of bounded rotations and requires no choice of Fourier basis.
-/

open UniformSpace
open scoped TensorProduct InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem closed_sector (ρ : ℝ → H →L[ℂ] H) (n : ℤ) :
    IsClosed (sector ρ n : Set H) := by
  change IsClosed {x : H | ∀ θ : ℝ, ρ θ x = Complex.exp (n * θ * Complex.I) • x}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

variable [CompleteSpace H]

def attach (y : H) : H →L[ℂ] Pair H H :=
  Completion.toComplL ∘L (TensorProduct.mkL ℂ H H).flip y

def slice (y : H) : Pair H H →L[ℂ] H := (attach y).adjoint

theorem slice_inner (x y : H) (z : Pair H H) :
    ⟪x, slice y z⟫_ℂ = ⟪((x ⊗ₜ[ℂ] y : H ⊗[ℂ] H) : Pair H H), z⟫_ℂ := by
  rw [slice, ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem slice_tmul (x w y : H) :
    slice y ((x ⊗ₜ[ℂ] w : H ⊗[ℂ] H) : Pair H H) = ⟪y, w⟫_ℂ • x := by
  apply ext_inner_left ℂ
  intro v
  rw [slice_inner, Completion.inner_coe, TensorProduct.inner_tmul, inner_smul_right, mul_comm]

theorem slice_first (A : H →L[ℂ] H) (y : H) (z : Pair H H) :
    slice y (first A z) = A (slice y z) := by
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih z =>
    induction z using TensorProduct.inductionOn with
    | tmul x w =>
      rw [first, tensor, ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul,
        slice_tmul, slice_tmul, map_smul]
      rfl
    | add x w hx hw => rw [Completion.coe_add, map_add, map_add, map_add, map_add, hx, hw]

theorem slice_ext {z w : Pair H H} (h : ∀ y, slice y z = slice y w) : z = w := by
  apply ext_inner_left ℂ
  intro v
  induction v using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v =>
    induction v using TensorProduct.inductionOn with
    | tmul x y => rw [← slice_inner, ← slice_inner, h]
    | add x y hx hy => rw [Completion.coe_add, inner_add_left, inner_add_left, hx, hy]

/-- A sector norm bound lifts to the actual character subspace for the
first-factor action. The second factor pays only its ordinary norm. -/
theorem tensor_character {ρ : ℝ → H →L[ℂ] H} {n : ℤ} {U V : H →L[ℂ] H} {r : ℝ}
    (hr : 0 ≤ r) (hu : ∀ x ∈ sector ρ n, ‖U x‖ ≤ r * ‖x‖)
    (z : Pair H H) (hz : z ∈ sector (fun θ => first (ρ θ)) n) :
    ‖tensor U V z‖ ≤ r * ‖V‖ * ‖z‖ := by
  let M := sector ρ n
  have : CompleteSpace M := (closed_sector ρ n).completeSpace_coe
  have hproj : first M.starProjection z = z := by
    apply slice_ext
    intro y
    rw [slice_first]
    apply M.starProjection_eq_self_iff.mpr
    intro θ
    rw [← slice_first, hz θ, map_smul]
  have hbound : ‖U ∘L M.starProjection‖ ≤ r := by
    apply ContinuousLinearMap.opNorm_le_bound _ hr
    intro x
    exact (hu _ (M.starProjection_apply_mem x)).trans
      (mul_le_mul_of_nonneg_left (M.norm_starProjection_apply_le x) hr)
  have he : tensor U V z = tensor (U ∘L M.starProjection) V z := by
    calc
      _ = tensor U V (first M.starProjection z) := by rw [hproj]
      _ = (tensor U V * tensor M.starProjection (1 : H →L[ℂ] H)) z := rfl
      _ = _ := by rw [tensor_mul, mul_one]; rfl
  rw [he]
  exact (tensor _ _).le_of_opNorm_le
    ((tensor_bound _ _).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))) _

theorem paired_character {D : Traces} {R a b : ℝ} (hR : 0 < R) (hab : a < b)
    {ρ : ℝ → H →L[ℂ] H} {n : ℤ} {K : H →L[ℂ] H} {Kmesh : ℕ → H →L[ℂ] H}
    (hk : Tendsto Kmesh atTop (𝓝 K))
    (hs : ∀ i, ImaginaryShifts (sector ρ n) n (b - a) R (Kmesh i))
    (hp : SchattenBound K (halfTime R / (b - a)) (D.cost R a b))
    (z : Pair H H) (hz : z ∈ sector (fun θ => first (ρ θ)) n) :
    let W := normalized D R a b K
    ‖tensor W W z‖ ≤ decay n (b - a) R * ‖z‖ := by
  let W := normalized D R a b K
  have hw : ‖W‖ ≤ 1 := normalized_contraction hR hab hp
  have hd : 0 ≤ decay n (b - a) R := (Real.exp_pos _).le
  have hu := normalized_angular hR hab hk hs hp
  exact (tensor_character (V := W) hd hu z hz).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd hw) (norm_nonneg _))

end Ordered.Pressure
