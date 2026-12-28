-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionRoot

/-! The graph-volume differential and L^p norms used in §12. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block
open scoped Classical ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

namespace Modes
variable {M : Modes (I → ℝ) I} {w : I → ℝ}

def siteGrad (M : Modes (I → ℝ) I) (f : Params (I → ℝ) I → ℝ) (s : ℝ) (x : I → ℝ) :=
  M.synth (M.grad f (x,M.amp s))

/-- The derivative is represented by the claimed gradient for the
weighted inner product. No site volume factor is absorbed into the gradient. -/
theorem differential (ho : M.Orthonormal w) {f : Params (I → ℝ) I → ℝ} (hf : Test f)
    (s : ℝ) (x y : I → ℝ) :
    D y (M.atScale f s) x = smear w (M.siteGrad f s x) y := by
  obtain ⟨z,rfl⟩ := synth_surjective ho y
  rw [M.smear_synth]
  let V := M.grad f (x,M.amp s)
  have h (i) : smear w (M.siteGrad f s x) (M.b i) = V i := by
    rw [← M.project ho V i]
    refine Finset.sum_congr rfl fun j _ => ?_
    change w j * M.synth V j * M.b i j = _
    ring
  simp_rw [h]
  change fderiv ℝ (M.atScale f s) x (∑ i, z i • M.b i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  change D (M.b i) (M.atScale f s) x * z i = _
  rw [M.spatial hf]
  rfl

theorem smoothing {g : TruePair.Model I} (ho : M.Orthonormal g.w) (s : ℝ) (z : Noise I) :
    M.push s (M.resolve s z) =
      TruePair.Block.act g (TruePair.comp g.w (M.kernel s) (M.kernel s)) (M.synth z) := by
  funext i
  let r := fun k => M.r s k * M.r s k * M.b k i
  have he : TruePair.comp g.w (M.kernel s) (M.kernel s) i = M.synth r := by
    funext j
    change _ = (∑ k, r k • M.b k) j
    rw [kernel_comp ho,Finset.sum_apply]
    rfl
  unfold TruePair.Block.act
  rw [he,M.smear_synth]
  unfold push
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : smear g.w (M.synth r) (M.b k) = r k := by
    rw [← M.project ho r k]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hk, Pi.smul_apply, smul_eq_mul]
  change (M.r s k * (M.r s k * z k)) * M.b k i = _
  unfold r
  ring

end Modes

namespace Volume

/-- Unnormalized L^p norm for the site volumes w. -/
def lp (w : I → ℝ) (p : ℝ) (x : I → ℝ) := (∑ i, w i * |x i| ^ p) ^ p⁻¹

variable {w : I → ℝ} {p r d : ℝ}

lemma nonneg (hw : ∀ i, 0 < w i) (p : ℝ) (x : I → ℝ) : 0 ≤ lp w p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le
    (Real.rpow_nonneg (abs_nonneg _) _)) _

lemma power (hw : ∀ i, 0 < w i) (hp : 0 < p) (x : I → ℝ) :
    (lp w p x)^p = ∑ i, w i * |x i|^p :=
  Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le
    (Real.rpow_nonneg (abs_nonneg _) _)) hp.ne'

lemma embedding (hw : ∀ i, 0 < w i) (hv : ∑ i, w i ≤ d)
    (hp : 1 ≤ p) (hr : p ≤ r) (x : I → ℝ) :
    lp w p x ≤ (d+1) * lp w r x := by
  have hd := (Finset.sum_nonneg (s := Finset.univ) fun i _ => (hw i).le).trans hv
  have hp0 := zero_lt_one.trans_le hp
  have hr0 := hp0.trans_le hr
  let A := lp w r x
  have hA : 0 ≤ A := nonneg hw _ _
  have he : A^r = ∑ i, w i * |x i|^r := power hw hr0 x
  rw [lp,Real.rpow_inv_le_iff_of_pos
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Real.rpow_nonneg (abs_nonneg _) _))
    (mul_nonneg (by positivity) hA) hp0]
  rcases hA.eq_or_lt with hz|hz
  · have hzero (i) : |x i| = 0 := by
      by_contra hne
      have hj := Finset.single_le_sum (s := Finset.univ)
        (f := fun i => w i * |x i|^r)
        (fun i _ => mul_nonneg (hw i).le (Real.rpow_nonneg (abs_nonneg _) _)) (Finset.mem_univ i)
      rw [← he,← hz,Real.zero_rpow hr0.ne'] at hj
      exact (mul_pos (hw i) (Real.rpow_pos_of_pos
        (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _)).not_ge hj
    change _ ≤ ((d+1)*A)^p
    simp [hzero, ← hz,Real.zero_rpow hp0.ne']
  have hpt (i) : |x i| ^ p ≤ A^p + |x i|^r * A^(p-r) := by
    rcases le_total |x i| A with h|h
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow (abs_nonneg _) h hp0.le) (by positivity)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have hx := hz.trans_le h
    have ht := Real.rpow_le_rpow_of_nonpos hz h (sub_nonpos.mpr hr)
    exact le_trans (le_of_eq (by rw [← Real.rpow_add hx]; ring_nf :
      |x i| ^ p = |x i| ^ r * |x i| ^ (p-r))) (mul_le_mul_of_nonneg_left ht (by positivity))
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hpt i) (hw i).le
  simp only [mul_add,← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul] at hs
  rw [← he,← Real.rpow_add hz, show r+(p-r)=p by ring] at hs
  refine hs.trans ?_
  rw [Real.mul_rpow (by positivity) hA, ← add_one_mul]
  exact mul_le_mul_of_nonneg_right ((add_le_add_left hv 1).trans
    (Real.self_le_rpow_of_one_le (by linarith) hp)) (by positivity)

def vec (w : I → ℝ) (x : I → ℝ) : PiLp (128/7) (fun _ : I => ℝ) :=
  WithLp.toLp _ fun i => w i ^ ((128/7:ℝ)⁻¹) * x i

local instance : Fact (1 ≤ (128/7:ℝ≥0∞)) :=
  ⟨(ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).mpr (by norm_num)⟩

lemma vec_norm (hw : ∀ i, 0 < w i) (x : I → ℝ) :
    ‖vec w x‖ = lp w (128/7) x := by
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (128/7:ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_div,ENNReal.toReal_ofNat,one_div,lp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖w i ^ ((128/7:ℝ)⁻¹) * x i‖ ^ (128/7:ℝ) = _
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hw i).le _),
    Real.mul_rpow (Real.rpow_nonneg (hw i).le _) (norm_nonneg _),
    Real.rpow_inv_rpow (hw i).le (by norm_num), Real.norm_eq_abs]

lemma triangle (hw : ∀ i, 0 < w i) (x y : I → ℝ) :
    lp w (128/7) (x+y) ≤ lp w (128/7) x + lp w (128/7) y := by
  have he : vec w (x+y) = vec w x + vec w y := by ext; simp [vec,mul_add]
  rw [← vec_norm hw, ← vec_norm hw, ← vec_norm hw,he]
  exact norm_add_le _ _

lemma l2 {M : Modes (I → ℝ) I} (ho : M.Orthonormal w) (hw : ∀ i, 0 < w i)
    (z : Noise I) : lp w 2 (M.synth z) = ‖z‖ := by
  have hsq := power hw (p := 2) (by norm_num) (M.synth z)
  have he := M.smear_synth w (M.synth z) z
  have he' (i) : smear w (M.synth z) (M.b i) = z i := by
    rw [← M.project ho z i]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he'] at he
  have h : lp w 2 (M.synth z) ^ (2:ℕ) = ‖z‖ ^ 2 := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat,hsq,← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simpa [smear,pow_two,Real.inner_apply,mul_assoc] using he
  exact (sq_eq_sq₀ (nonneg hw _ _) (norm_nonneg _)).mp h

end Volume

end Ordered.ScaleEvolution
end
