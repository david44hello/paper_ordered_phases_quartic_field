-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonMono
public import Ordered.Proofs.SkeletonBase

/-!
# Restriction to a principal submatrix and Dirichlet pinning

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

namespace Delete

open LatticeGibbs.Quartic
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Extend inside spins by independent exterior spins. In particular
the parameter on every remaining diagonal is unchanged. -/
def block (κ : Type) (J : ι → ι → ℝ) : ι ⊕ κ → ι ⊕ κ → ℝ
  | .inl i, .inl j => J i j
  | _, _ => 0

def left (m : ι ⊕ κ → ℝ) (i : ι) := m (.inl i)
def right (m : ι ⊕ κ → ℝ) (i : κ) := m (.inr i)

theorem block_factor (J : ι → ι → ℝ) (m l X : ι ⊕ κ → ℝ) :
    LatticeGibbs.Quartic.weight (block κ J) 0 m l X =
    LatticeGibbs.Quartic.weight J 0 (left m) (left l) (left X) *
      LatticeGibbs.Quartic.weight 0 0 (right m) (right l) (right X) := by
  unfold LatticeGibbs.Quartic.weight logWeight
  rw [← Real.exp_add]
  congr 1
  simp only [Fintype.sum_sum_type,block,left,right,Pi.zero_apply,zero_mul,
    Finset.sum_const_zero,add_zero,mul_zero]
  ring

theorem block_integral (J : ι → ι → ℝ) (m l : ι ⊕ κ → ℝ) (f : (ι → ℝ) → ℝ) :
    (∫ X, LatticeGibbs.Quartic.weight (block κ J) 0 m l X * f (left X)) =
    (∫ x, LatticeGibbs.Quartic.weight J 0 (left m) (left l) x * f x) *
      partitionFn 0 0 (right m) (right l) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)).symm
  have hp : MeasurePreserving e volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ => ℝ)
  rw [← hp.integral_comp' (fun X => LatticeGibbs.Quartic.weight (block κ J) 0 m l X * f (left X)),
    Measure.volume_eq_prod]
  unfold partitionFn
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [block_factor, show left (e z) = z.1 from rfl, show right (e z) = z.2 from rfl]
  ring

theorem block_pair (J : ι → ι → ℝ) (m l : ι ⊕ κ → ℝ) (hl : ∀ i, 0 < l i)
    (i j : ι) :
    pairMean (block κ J) 0 m l (.inl i) (.inl j) = pairMean J 0 (left m) (left l) i j := by
  have hz : partitionFn (block κ J) 0 m l =
      partitionFn J 0 (left m) (left l) * partitionFn 0 0 (right m) (right l) := by
    simpa only [partitionFn,mul_one] using block_integral J m l (fun _ => 1)
  have hn := partitionFn_pos 0 0 (right m) (right l) (fun i => hl (.inr i))
  unfold pairMean gibbsMean
  rw [hz]
  have h := block_integral J m l (fun x => x i*x j)
  unfold left at h
  erw [h]
  exact mul_div_mul_right _ _ hn.ne'

theorem reindex (J : κ → κ → ℝ) (m l : κ → ℝ) (e : ι ≃ κ) (i j : ι) :
    pairMean J 0 m l (e i) (e j) =
      pairMean (fun a b => J (e a) (e b)) 0 (m ∘ e) (l ∘ e) i j := by
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hp : MeasurePreserving T volume volume := volume_measurePreserving_piCongrLeft _ e
  have ht (X : ι → ℝ) (a : ι) : T X (e a) = X a :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e X a
  have hw (X) : LatticeGibbs.Quartic.weight J 0 m l (T X) =
      LatticeGibbs.Quartic.weight (fun a b => J (e a) (e b)) 0 (m ∘ e) (l ∘ e) X := by
    unfold LatticeGibbs.Quartic.weight logWeight
    rw [← Equiv.sum_comp e (fun a => (0:κ → ℝ) a * T X a - m a/2 * (T X a)^2 -
      l a * (T X a)^4), ← Equiv.sum_comp e (fun a => ∑ b, J a b*T X a*T X b)]
    simp only [ht,Pi.zero_apply,Function.comp_apply]
    have he (a : ι) : (∑ b, J (e a) b * X a * T X b) = ∑ b, J (e a) (e b) * X a * X b := by
      rw [← Equiv.sum_comp e (fun b => J (e a) b * X a * T X b)]
      simp only [ht]
    simp only [he]
  unfold pairMean gibbsMean partitionFn
  rw [← hp.integral_comp' (fun X => LatticeGibbs.Quartic.weight J 0 m l X *
      (X (e i) * X (e j))),← hp.integral_comp' (LatticeGibbs.Quartic.weight J 0 m l)]
  simp only [hw,ht]

theorem restrict (J : κ → κ → ℝ) (m l : κ → ℝ) (e : ι ↪ κ)
    (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i) (i j : ι) :
    pairMean (fun a b => J (e a) (e b)) 0 (m ∘ e) (l ∘ e) i j ≤
      pairMean J 0 m l (e i) (e j) := by
  classical
  let η := ↥(Set.range e)ᶜ
  let d : ι ⊕ η ≃ κ :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl η)).trans
      (Equiv.Set.sumCompl (Set.range e))
  have he (a : ι) : d (.inl a) = e a := rfl
  let K := fun a b => J (e a) (e b)
  have hk : ∀ a b, 0 ≤ block η K a b := by
    rintro (a|a) (b|b) <;> first | exact hj _ _ | exact le_rfl
  have hc : ∀ a b, block η K a b ≤ J (d a) (d b) := by
    rintro (a|a) (b|b) <;> first | exact le_rfl | exact hj _ _
  have hd : ∀ a, 0 < (l ∘ d) a := fun a => hl _
  have h := Monotonicity.pair (l ∘ d) hc hk (le_refl (m ∘ d)) hd (.inl i) (.inl j)
  rw [block_pair K _ _ hd,← reindex J m l d,he,he] at h
  exact h

end Delete

/-- Restrict a kinetic matrix to the labels of a subgraph. The diagonal
in the smaller graph is the full diagonal, including edges to pinned
sites. -/
theorem pinning {ι κ : Type} [Fintype ι] [Fintype κ]
    {w : κ → ℝ} {L : κ → κ → ℝ} (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    {l : κ → ℝ} (hl : ∀ i, 0 < l i) (r : κ → ℝ) (e : ι ↪ κ) (a b : ι) :
    pair (w ∘ e) (fun i j => L (e i) (e j)) (r ∘ e) (l ∘ e) a b ≤
      pair w L r l (e a) (e b) := by
  classical
  have he : edges (w ∘ e) (fun i j => L (e i) (e j)) =
      (fun i j => edges w L (e i) (e j)) := by
    funext i j
    simp [edges]
  have h := Delete.restrict (edges w L) (mass w L r) (coupling w l) e
    (edges_nonneg w L hw hL.off_diag_nonpos) (fun i => mul_pos (hw i) (hl i)) a b
  unfold pair mean Z
  rw [counting_weight,counting_weight,he]
  exact h

end Ordered.Skeleton
