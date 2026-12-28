-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonSecond
public import Ordered.Proofs.SkeletonPath
public import Ordered.Proofs.SkeletonStrip

/-!
# Explicit model inputs to the existing high mass comparison

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {L : ι → ι → ℝ}
    {p : ℝ → ι → ι → ℝ} {A v c K : ℝ} {lam : ι → ℝ}

/-- The factor four comes from differentiating the onsite quartic.
Three coupling factors are bounded by K. -/
def cost (K : ℝ) := 3456 * K^3

theorem cost_nonneg (hK : 0 ≤ K) : 0 ≤ cost K := by unfold cost; positivity

theorem enlarge {r k : ι → ℝ} {G : ι → ι → ℝ} {d : ℝ}
    (hw : ∀ i, 0 < w i) (h : SkeletonPairEquation w L r k c G) (hd : c ≤ d) :
    SkeletonPairEquation w L r k d G := by
  obtain ⟨R,hR,hb,he⟩ := h.rem_exists
  refine ⟨h.symm,h.nonneg,R,hR,fun i j => (hb i j).trans ?_,he⟩
  refine mul_le_mul_of_nonneg_right hd (Finset.sum_nonneg fun z _ => ?_)
  rw [F_expand]
  exact mul_nonneg (mul_nonneg (hw _).le (Finset.sum_nonneg fun u _ =>
    mul_nonneg (hw _).le (mul_nonneg (add_nonneg
      (mul_nonneg (sq_nonneg _) (h.nonneg ..)) (mul_nonneg (h.nonneg ..) (sq_nonneg _)))
        (sq_nonneg _)))) (h.nonneg ..)

/-- A single strictly positive quartic prescription. -/
theorem pair_equation (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (hl : ∀ i, 0 < lam i) (hu : ∀ i, lam i ≤ K) (hc : cost K ≤ c) (r : ι → ℝ) :
    SkeletonPairEquation w L r lam c (pair w L r lam) := by
  have hj := from_counting (lemma42 ι) hw hL.symm hL.off_diag_nonpos hl r
  exact enlarge hw (skeleton hw hL (regular_quartic hw hl L r)
    (fun i => ⟨(hl i).le,hu i⟩) (by norm_num : (0:ℝ) ≤ 864) hj.1 hj.2)
    (by simpa only [cost,show 4*(864:ℝ) = 3456 by norm_num] using hc)

/-- All three model-dependent premises at the end of hm_pair_bootstrap,
with no correlation assumptions. Even when d is nonzero, the entire
segment, starting from the actual free Gaussian integral, is covered. -/
theorem inputs (hp : MarkovHeatSemigroup w L p A)
    (hv : 0 < v) (hl : ∀ i, 0 < lam i) (hu : ∀ i, lam i ≤ K) (hK : 0 ≤ K)
    (d : ι → ℝ) (hc : cost K ≤ c) :
    let G := family w L (freeResolvent p v) v lam d
    (∀ x y, G 0 x y = freeResolvent p v x y) ∧
    (∀ x y, ContinuousOn (fun t => G t x y) (Icc 0 1)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, SkeletonPairEquation w L
      (refBareMass w (freeResolvent p v) v (fun i => t*lam i) (fun i => t*d i))
      (fun i => t*lam i) c (G t)) := by
  have h := inputs_of_lemma42 hp hv hl hu hK d (by norm_num : (0:ℝ) ≤ 864) (lemma42 ι)
  exact ⟨h.1,h.2.1,fun t ht => enlarge hp.hω (h.2.2 t ht)
    (by simpa only [cost,show 4*(864:ℝ) = 3456 by norm_num] using hc)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem segment_bounds (hl : ∀ i, 0 < lam i) (hu : ∀ i, lam i ≤ K)
    {B : ℝ} {d : ι → ℝ} (hd : ∀ i, |d i| ≤ B) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : ι) :
    (0 ≤ t*lam i ∧ t*lam i ≤ K) ∧ |t*d i| ≤ B := by
  refine ⟨⟨mul_nonneg ht.1 (hl i).le,(mul_le_of_le_one_left (hl i).le ht.2).trans (hu i)⟩,?_⟩
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hd i)

namespace Product

variable {N : ℕ} [NeZero N] {ε ct cx : ℝ}
    {q : ℝ → ZMod N → ZMod N → ℝ} {δ : ZMod N → ZMod N → ℝ}

/-- The reference family in GraphData, for either period and any
strictly positive reference mass. -/
def reference (N : ℕ) [NeZero N] (ε : ℝ) (w lam : ι → ℝ) (L : ι → ι → ℝ)
    (q : ℝ → ZMod N → ZMod N → ℝ) (p : ℝ → ι → ι → ℝ) (v t : ℝ) :=
  pair (prodWeight N ε w) (prodLapMat N ε L)
    (refBareMass (prodWeight N ε w) (freeResolvent (prodHeat q p) v) v
      (fun z => t*lam z.2) (fun _ => 0)) (fun z => t*lam z.2)

theorem data (ht : PeriodicTimeHeat ε q δ ct) (hx : SpatialGraphHeat w L p cx)
    (hv : 0 < v) (hl : ∀ i, 0 < lam i) (hu : ∀ i, lam i ≤ K) (hK : 0 ≤ K)
    (hc : cost K ≤ c) :
    let Γ := reference N ε w lam L q p v
    (∀ x y, Γ 0 x y = freeResolvent (prodHeat q p) v x y) ∧
    (∀ x y, ContinuousOn (fun t => Γ t x y) (Icc 0 1)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, SkeletonPairEquation (prodWeight N ε w) (prodLapMat N ε L)
      (refBareMass (prodWeight N ε w) (freeResolvent (prodHeat q p) v) v
        (fun z => t * lam z.2) (fun _ => 0))
      (fun z => t * lam z.2) c (Γ t)) := by
  have he := inputs (prodHeat_is_MarkovHeatSemigroup ht hx) hv
    (lam := fun z => lam z.2) (fun z => hl z.2) (fun z => hu z.2) hK (fun _ => 0) hc
  unfold family path scale at he
  simpa only [reference,mul_zero] using! he

theorem one (N : ℕ) [NeZero N] (ε : ℝ) (w lam : ι → ℝ) (L : ι → ι → ℝ)
    (q : ℝ → ZMod N → ZMod N → ℝ) (p : ℝ → ι → ι → ℝ) (v : ℝ) :
    reference N ε w lam L q p v 1 = pair (prodWeight N ε w) (prodLapMat N ε L)
      (prodRefBareMass N ε w lam q p v) (fun z => lam z.2) := by
  simp only [reference,one_mul]
  rfl

end Product

namespace Strip

variable {M : ℕ} {ε : ℝ}

/-- The first-skeleton field hGstrip_skel1 of ThermalDiscrete for the
actual Gibbs pair of the Dirichlet strip. The mass can be arbitrary. -/
theorem subsolution (hM : 2 ≤ M) (he : 0 < ε) (hw : ∀ i, 0 < w i)
    (hL : GraphLaplacian w L) (hl : ∀ i, 0 < lam i) (r : ι → ℝ) (y x : Site M ι) :
    stripOp hM L r lam (G M ε w L r lam) ε w
      (stripExtZero hM (fun u => G M ε w L r lam u y)) x ≤
      if x = y then (ε*w y.2)⁻¹ else 0 := by
  have hv (z : Site M ι) : 0 < vol M ε w z := mul_pos he (hw z.2)
  have hq (z : Site M ι) : 0 < lift M lam z := hl z.2
  exact strip_skel1 hM he hw hL hl
    (from_counting (lemma42 _) hv (symm hL) (offdiag hL) hq (lift M r)).1 y x

end Strip
end Ordered.Skeleton
