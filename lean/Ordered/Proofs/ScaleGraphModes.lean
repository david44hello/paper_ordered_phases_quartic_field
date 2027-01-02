-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientSecond

/-! Construction of the graph modes by diagonalizing the covariance
in Euclidean coordinates with the square roots of the site volumes. -/
@[expose] public section
noncomputable section
open scoped Classical RealInnerProductSpace
namespace Ordered.ScaleEvolution
open Real

namespace GraphModes

variable {I : Type} [Fintype I] (g : TruePair.Model I)

def covOp : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I where
  toFun x := WithLp.toLp 2 fun i => ∑ j, √(g.w i) * g.C i j * √(g.w j) * x j
  map_add' x y := by
    ext i
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma covOp_apply (x : EuclideanSpace ℝ I) (i : I) :
    covOp g x i = ∑ j, √(g.w i) * g.C i j * √(g.w j) * x j := rfl

lemma inner_coords (x y : EuclideanSpace ℝ I) :
    ⟪x,y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply,mul_comm]

lemma covOp_form (x y : EuclideanSpace ℝ I) :
    ⟪covOp g x,y⟫ =
      ∑ i, ∑ j, (√(g.w i) * y i) * g.C i j * (√(g.w j) * x j) := by
  rw [inner_coords]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covOp_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem covOp_symm : (covOp g).IsSymmetric := by
  intro x y
  rw [covOp_form,real_inner_comm,covOp_form,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [g.symmetric j i]
  ring

theorem covOp_pos
    (hpos : ∀ x : I → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * g.C i j * x j)
    (x : EuclideanSpace ℝ I) (hx : x ≠ 0) :
    0 < ⟪covOp g x,x⟫ := by
  rw [covOp_form]
  apply hpos (fun i => √(g.w i) * x i)
  intro hz
  apply hx
  ext i
  have hi : √(g.w i) * x i = 0 := congrFun hz i
  exact (mul_eq_zero.mp hi).resolve_left (sqrt_pos.mpr (g.volume i)).ne'

/-- Evaluation in the original site coordinates. -/
def probe (i : I) : EuclideanSpace ℝ I :=
  EuclideanSpace.single i (√(g.w i))⁻¹

lemma probe_inner (i : I) (x : EuclideanSpace ℝ I) :
    ⟪probe g i,x⟫ = x i / √(g.w i) := by
  simp [probe,EuclideanSpace.inner_single_left,div_eq_mul_inv,mul_comm]

lemma probe_sum (x y : EuclideanSpace ℝ I) :
    (∑ i, g.w i * ⟪probe g i,x⟫ * ⟪probe g i,y⟫) = ⟪x,y⟫ := by
  rw [inner_coords x y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [probe_inner,probe_inner,mul_assoc,div_mul_div_comm,
    mul_self_sqrt (g.volume i).le,mul_div_cancel₀ _ (g.volume i).ne']

lemma probe_entry (i j : I) :
    ⟪probe g i,covOp g (probe g j)⟫ = g.C i j := by
  rw [probe_inner,covOp_apply,Finset.sum_eq_single j]
  · have he : probe g j j = (√(g.w j))⁻¹ := by
      simp [probe]
    rw [he,mul_assoc (√(g.w i) * g.C i j),
      mul_inv_cancel₀ (sqrt_pos.mpr (g.volume j)).ne',mul_one,
      mul_div_cancel_left₀ _ (sqrt_pos.mpr (g.volume i)).ne']
  · intro k _ hk
    simp [probe,hk]
  · simp

lemma expansion {n : ℕ} (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ I))
    (d : Fin n → ℝ) (hu : ∀ k, covOp g (u k) = d k • u k) (i j : I) :
    (∑ k, d k * ⟪probe g i,u k⟫ * ⟪probe g j,u k⟫) = g.C i j := by
  rw [← probe_entry g i j,
    ← u.sum_inner_mul_inner (probe g i) (covOp g (probe g j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← covOp_symm g (u k) (probe g j),hu,real_inner_smul_left,
    real_inner_comm (probe g j) (u k)]
  ring

/-- The reciprocal covariance eigenvalues give positive masses in
the graph volume convention. -/
theorem exists_modes
    (hpos : ∀ x : I → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * g.C i j * x j) :
    ∃ M : Modes (I → ℝ) I, M.Orthonormal g.w ∧ M.kernel 0 = g.C := by
  have hs := covOp_symm g
  have hn : Module.finrank ℝ (EuclideanSpace ℝ I) = Fintype.card I := by
    rw [finrank_euclideanSpace]
  let u := hs.eigenvectorBasis hn
  let d := hs.eigenvalues hn
  have hu (k : Fin (Fintype.card I)) : covOp g (u k) = d k • u k :=
    hs.apply_eigenvectorBasis hn k
  have hd (k : Fin (Fintype.card I)) : 0 < d k := by
    have hk : ‖u k‖ = 1 := u.norm_eq_one k
    have hne : u k ≠ 0 := norm_pos_iff.mp (by rw [hk]; exact one_pos)
    have hp := covOp_pos g hpos (u k) hne
    rwa [hu,real_inner_smul_left,real_inner_self_eq_norm_sq,hk,one_pow,mul_one] at hp
  let σ := Fintype.equivFin I
  let M : Modes (I → ℝ) I := {
    b k i := ⟪probe g i,u (σ k)⟫
    mass k := (d (σ k))⁻¹
    pos k := inv_pos.mpr (hd (σ k)) }
  refine ⟨M,?_,?_⟩
  · intro k l
    change (∑ i, g.w i * ⟪probe g i,u (σ k)⟫ * ⟪probe g i,u (σ l)⟫) = e k l
    rw [probe_sum,OrthonormalBasis.inner_eq_ite]
    simp only [σ.injective.eq_iff,e,Pi.single_apply]
    by_cases h : k = l
    · subst l
      simp
    · simp [h,Ne.symm h]
  · funext i j
    simp only [Modes.kernel,Modes.r,M,add_zero,inv_inv]
    exact (σ.sum_comp (fun k => d k * ⟪probe g i,u k⟫ * ⟪probe g j,u k⟫)).trans
      (expansion g u d hu i j)

end GraphModes

end Ordered.ScaleEvolution
end
