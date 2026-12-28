-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGraphMatch

/-! Spectral coordinates of a finite graph with a Markov heat semigroup. All
resolvents at mass t ≥ 1 are diagonal in one weighted orthonormal family. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Ordered.Profile.Built.FlowModes
open ScaleEvolution Thermal

variable {I : Type} [Fintype I] {w : I → ℝ} {L : I → I → ℝ} {T : ℝ → I → I → ℝ} {A₀ : ℝ}

theorem eigenvalue_nonneg (hL : GraphLaplacian w L) {f : I → ℝ} {a : ℝ}
    (hf : ∀ x, matAct L f x = a * f x) (hne : f ≠ 0) : 0 ≤ a := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have : Nonempty I := ⟨i⟩
  obtain ⟨x,hx⟩ := Finite.exists_max (fun j => |f j|)
  have hp : 0 < |f x| := (abs_pos.mpr hi).trans_le (hx i)
  rcases abs_cases (f x) with ⟨h,_⟩|⟨h,_⟩
  · have hm := hL.nonneg_at_max f (x₀ := x)
      (fun y => (le_abs_self _).trans ((hx y).trans_eq h))
    rw [hf] at hm
    rw [h] at hp
    exact nonneg_of_mul_nonneg_left hm hp
  · have hm := hL.nonneg_at_max (fun y => -f y) (x₀ := x)
      (fun y => (neg_le_abs _).trans ((hx y).trans_eq h))
    have he : matAct L (fun y => -f y) x = a * -f x := by
      rw [mul_neg,← hf]
      simp [matAct,Finset.sum_neg_distrib]
    rw [he] at hm
    rw [h] at hp
    exact nonneg_of_mul_nonneg_left hm hp

def scaledL (w : I → ℝ) (L : I → I → ℝ) : Matrix I I ℝ :=
  fun i j => Real.sqrt (w i) * L i j / Real.sqrt (w j)

theorem scaledL_symm (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) :
    (scaledL w L).IsHermitian := by
  ext i j
  have hi := Real.sqrt_pos.mpr (hw i)
  have hj := Real.sqrt_pos.mpr (hw j)
  have h := hL.symm i j
  rw [← Real.mul_self_sqrt (hw i).le,← Real.mul_self_sqrt (hw j).le] at h
  simp only [Matrix.conjTranspose_apply,scaledL,star_trivial]
  rw [div_eq_div_iff hi.ne' hj.ne']
  linarith

/-- All facts about the graph which the path uses. -/
structure Frame (w : I → ℝ) (L : I → I → ℝ) (T : ℝ → I → I → ℝ) where
  M : Modes (I → ℝ) I
  ortho : M.Orthonormal w
  kernel : ∀ s ≥ 0, ∀ i j, M.kernel s i j = freeResolvent T (1+s) i j
  complete : ∀ i j, (∑ k, M.b k i * M.b k j) = if i = j then (w i)⁻¹ else 0
  eigen : ∀ k i, matAct L (M.b k) i = (M.mass k - 1) * M.b k i

theorem exists_frame (h : MarkovHeatSemigroup w L T A₀) : Nonempty (Frame w L T) := by
  have hw := h.hω
  let hA := scaledL_symm hw h.hL
  let u := hA.eigenvectorBasis
  let d := hA.eigenvalues
  have hs (i) := Real.sqrt_pos.mpr (hw i)
  let b : I → I → ℝ := fun k i => u k i / Real.sqrt (w i)
  have hb (k i) : matAct L (b k) i = d k * b k i := by
    have he := congrFun (hA.mulVec_eigenvectorBasis k) i
    have he' : (∑ j, Real.sqrt (w i) * L i j / Real.sqrt (w j) * u k j) = d k * u k i := he
    have hl : (∑ j, Real.sqrt (w i) * L i j / Real.sqrt (w j) * u k j) =
        Real.sqrt (w i) * matAct L (b k) i := by
      unfold matAct b
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hl] at he'
    unfold b
    rw [← mul_div_assoc,eq_div_iff (hs i).ne',mul_comm]
    exact he'
  have ho (k l) : (∑ i, w i * b k i * b l i) = e k l := by
    have hh := OrthonormalBasis.inner_eq_ite u k l
    rw [PiLp.inner_apply] at hh
    have : (∑ i, w i * b k i * b l i) = ∑ i, inner ℝ (u k i) (u l i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold b
      have h2 := Real.mul_self_sqrt (hw i).le
      have h3 := (hs i).ne'
      simp only [RCLike.inner_apply,conj_trivial]
      field_simp
      rw [sq,h2]
      ring
    rw [this,hh]
    simp [e,Pi.single_apply,eq_comm]
  have hc (i j) : (∑ k, b k i * b k j) = if i = j then (w i)⁻¹ else 0 := by
    have hh := u.sum_inner_mul_inner (EuclideanSpace.single i (1:ℝ)) (EuclideanSpace.single j 1)
    simp only [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
      conj_trivial,one_mul,map_one] at hh
    have : (∑ k, b k i * b k j) =
        (∑ k, u k i * u k j) / (Real.sqrt (w i) * Real.sqrt (w j)) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by unfold b; rw [div_mul_div_comm]
    rw [this,hh]
    by_cases hij : i = j
    · subst j
      simp [Real.mul_self_sqrt (hw i).le]
    · simp [hij,Ne.symm hij]
  have hne (k) : b k ≠ 0 := by
    intro hz
    have := ho k k
    simp [hz,e] at this
  have hd (k) : 0 ≤ d k := eigenvalue_nonneg h.hL (hb k) (hne k)
  let M : Modes (I → ℝ) I := ⟨b,fun k => 1 + d k,fun k => by linarith [hd k]⟩
  refine ⟨⟨M,ho,fun s hs' i j => ?_,hc,fun k i => by rw [hb]; simp [M,b]⟩⟩
  have hv : 0 < 1+s := by linarith
  have hinv := freeResolvent_left_inv h hv (fun y => M.kernel s y j) i
  have hker (y) : matAct L (fun z => M.kernel s z j) y + (1+s) * M.kernel s y j =
      if y = j then (w y)⁻¹ else 0 := by
    rw [← hc y j]
    unfold matAct Modes.kernel
    have : (∑ z, L y z * ∑ k, M.r s k * M.b k z * M.b k j) =
        ∑ k, M.r s k * matAct L (b k) y * b k j := by
      simp_rw [matAct,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => by
        change _ = _ * _ * M.b k j; change _ = _ * (_ * M.b k z) * _; ring
    rw [this,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hb]
    have hp : (1 + d k + s) ≠ 0 := by have := hd k; positivity
    change (1 + d k + s)⁻¹ * _ * _ + (1+s) * ((1 + d k + s)⁻¹ * b k y * b k j) = _
    field_simp
    ring
  simp_rw [hker] at hinv
  rw [← hinv,Finset.sum_eq_single j]
  · simp only [ite_true]
    rw [mul_right_comm,mul_inv_cancel₀ (hw j).ne',one_mul]
  · intro y _ hy
    simp [hy]
  · simp

variable (F : Frame w L T)

theorem Frame.square (F : Frame w L T) {s : ℝ} (hs : 0 ≤ s) (i j : I) :
    (∑ l, w l * freeResolvent T (1+s) i l * freeResolvent T (1+s) l j) =
      ∑ k, F.M.r s k ^ 2 * F.M.b k i * F.M.b k j := by
  have h := Modes.kernel_comp F.ortho s s i j
  simp_rw [← F.kernel s hs]
  rw [show (∑ k, F.M.r s k ^ 2 * F.M.b k i * F.M.b k j) =
    ∑ k, (F.M.r s k * F.M.r s k) * F.M.b k i * F.M.b k j from
      Finset.sum_congr rfl fun _ _ => by ring,← h]
  rfl

end Ordered.Profile.Built.FlowModes
end
