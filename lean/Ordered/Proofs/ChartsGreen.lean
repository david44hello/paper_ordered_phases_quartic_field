-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsMass
public import Mathlib.Algebra.Order.Star.Real

/-!
# The graph resolvents used for matching
Invert the weighted Laplacian
plus one and compute the resolvent identity with the transformed potential.
-/

@[expose] public section
noncomputable section

namespace Ordered.Charts

namespace Mesh

variable {ι : Type*} {G : Mesh ι}

structure Valid (G : Mesh ι) : Prop where
  pos : ∀ i, 0 < G.w i
  symm : G.Symmetric
  nonneg : ∀ i j, 0 ≤ G.c i j

theorem Valid.change (h : G.Valid) {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    (G.change f).Valid :=
  ⟨G.change_pos f h.pos hf, G.change_symm f h.symm,
    fun i j => mul_nonneg (Real.sqrt_nonneg _) (h.nonneg i j)⟩

variable (G) [Fintype ι]

def op : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := x i + G.lap x i
  map_add' x y := by
    funext i
    simp only [lap, Pi.add_apply, add_sub_add_comm (x i), mul_add, Finset.sum_add_distrib, add_div]
    ring
  map_smul' a x := by
    funext i
    simp only [lap, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub,
      mul_left_comm (G.c i _) a, ← Finset.mul_sum, mul_div_assoc, mul_add]

def pair (x y : ι → ℝ) := ∑ i, G.w i * x i * y i

def form (x y : ι → ℝ) := ∑ i, ∑ j, G.c i j * (x i - x j) * (y i - y j) / 2

variable {G}

theorem Valid.integration_by_parts (h : G.Valid) (x y : ι → ℝ) :
    G.pair x (G.op y) = G.pair x y + G.form x y := by
  let a (i j : ι) := x i * (G.c i j * (y i - y j))
  have step : G.pair x (G.op y) = G.pair x y + ∑ i, ∑ j, a i j := by
    unfold pair
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change G.w i * x i * (y i + G.lap y i) = _
    simp only [lap, a, ← Finset.mul_sum]
    have hi := h.pos i
    field_simp
  have swap : (∑ i, ∑ j, a i j) = ∑ i, ∑ j, a j i := Finset.sum_comm
  rw [step]
  congr 1
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  conv_lhs => rhs; rw [swap]
  rw [← Finset.sum_add_distrib]
  unfold form
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [a, h.symm i j]
  ring

theorem Valid.selfAdjoint (h : G.Valid) (x y : ι → ℝ) :
    G.pair x (G.op y) = G.pair y (G.op x) := by
  rw [h.integration_by_parts, h.integration_by_parts]
  unfold pair form
  congr 1
  · apply Finset.sum_congr rfl
    intros
    ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intros
    ring

theorem Valid.injective (h : G.Valid) : Function.Injective G.op := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have energy := h.integration_by_parts x x
  rw [hx, show G.pair x 0 = 0 by simp [pair]] at energy
  have hp : 0 ≤ G.form x x := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    rw [mul_assoc, ← sq]
    exact div_nonneg (mul_nonneg (h.nonneg i j) (sq_nonneg _)) (by norm_num)
  funext i
  by_contra hn
  have hi : 0 < G.w i * x i * x i := by
    rw [mul_assoc, ← sq]
    exact mul_pos (h.pos i) (sq_pos_of_ne_zero hn)
  have hle : G.w i * x i * x i ≤ G.pair x x :=
    Finset.single_le_sum (f := fun j => G.w j * x j * x j)
      (fun j _ => by rw [mul_assoc, ← sq]; exact mul_nonneg (h.pos j).le (sq_nonneg _))
      (Finset.mem_univ _)
  linarith

def Valid.iso (h : G.Valid) := LinearEquiv.ofInjectiveEndo G.op h.injective

theorem Valid.solve (h : G.Valid) (x : ι → ℝ) : G.op (h.iso.symm x) = x :=
  h.iso.apply_symm_apply x

open Classical in
def delta (G : Mesh ι) (j i : ι) : ℝ := if i = j then (G.w i)⁻¹ else 0

theorem Valid.delta_pair (h : G.Valid) (x : ι → ℝ) (j : ι) :
    G.pair x (G.delta j) = x j := by
  classical
  simp [pair, delta, mul_ite]
  field_simp [(h.pos j).ne']

/-- The kernel is relative to the site volumes. -/
def Valid.C (h : G.Valid) (i j : ι) := h.iso.symm (G.delta j) i

theorem Valid.C_symm (h : G.Valid) (i j : ι) : h.C j i = h.C i j := by
  have he := h.selfAdjoint (h.iso.symm (G.delta i)) (h.iso.symm (G.delta j))
  rw [h.solve, h.solve, h.delta_pair, h.delta_pair] at he
  exact he

theorem Valid.represent (h : G.Valid) (x : ι → ℝ) (i : ι) :
    h.iso.symm x i = ∑ j, G.w j * h.C i j * x j := by
  have he := h.selfAdjoint (h.iso.symm x) (h.iso.symm (G.delta i))
  rw [h.solve, h.solve, h.delta_pair] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  rw [← h.C_symm i j]
  rfl

def Valid.KT (h : G.Valid) (f : ι → ℝ) (i j : ι) :=
  h.C i j / Real.sqrt (f i * f j)

/-- A column of K_T solves the new equation with V_N in place of 1. -/
theorem Valid.KT_solve (h : G.Valid) {f : ι → ℝ} (hf : ∀ i, 0 < f i) (i j : ι) :
    (G.change f).lap (fun r => h.KT f r j) i + G.pot f i * h.KT f i j =
      (G.change f).delta j i := by
  have hl : liftField f (fun r => h.KT f r j) =
      (Real.sqrt (f j))⁻¹ • h.iso.symm (G.delta j) := by
    funext r
    simp only [liftField, KT, C, Real.sqrt_mul (hf r).le, Pi.smul_apply, smul_eq_mul]
    have hr := Real.sqrt_pos.mpr (hf r)
    have hj := Real.sqrt_pos.mpr (hf j)
    field_simp
  rw [G.conjugate f hf]
  change G.op (liftField f (fun r => h.KT f r j)) i / _ = _
  rw [hl, map_smul, h.solve]
  simp only [Pi.smul_apply, smul_eq_mul, delta, Mesh.change]
  split
  · subst j
    have hi := hf i
    have hw := h.pos i
    have hs := Real.sqrt_pos.mpr hi
    field_simp
    rw [Real.sq_sqrt hi.le]
  · simp

/-- The diagonal follows by setting j=i, with no singular diagonal product. -/
theorem Valid.resolvent_identity (h : G.Valid) {f : ι → ℝ} (hf : ∀ i, 0 < f i) (i j : ι) :
    (h.change hf).C i j - h.KT f i j =
      ∑ r, (G.change f).w r * (h.change hf).C i r * ((G.pot f r - 1) * h.KT f r j) := by
  let u (r : ι) := h.KT f r j
  let g := h.change hf
  have he : (G.change f).op (g.iso.symm ((G.change f).delta j) - u) =
      fun r => (G.pot f r - 1) * h.KT f r j := by
    rw [map_sub, g.solve]
    funext r
    change (G.change f).delta j r - (h.KT f r j + (G.change f).lap u r) = _
    rw [← h.KT_solve hf r j]
    unfold u
    ring
  rw [← g.represent, ← he]
  exact (congrFun (g.iso.symm_apply_apply (g.iso.symm ((G.change f).delta j) - u)) i).symm

end Mesh

namespace Physical

variable {ι : Type*} [Fintype ι] (P : Physical) {G : Mesh ι}

/-- No freedom in the finite reference kernel. The Wick action against
the new mass-one Gaussian has exactly the desired transformed density,
after adding the quadratic form and dropping its value at the origin. -/
theorem transformed_Wick (h : G.Valid) {f : ι → ℝ} (hf : ∀ i, 0 < f i)
    (a : ι → ℝ) (F : Line ι) (x : ι → ℝ) :
    let H := G.change f
    let C := (h.change hf).C
    let I := H.interaction C (P.quartic f a) (P.ringRem G f a F C) (h.change hf).C_symm
    G.action (fun i => P.lam * a i) (P.lineMass G a F) (Mesh.liftField f x) =
      H.action 0 1 x + I x - I 0 := by
  dsimp only
  rw [P.ring_action G f a F (h.change hf).C hf, Mesh.scale_action _ _ _ _ (h.change hf).C_symm]

/-- For a periodization of the line Green function the two contributions to
C − K on the diagonal are given by one product row and the omitted images. -/
theorem diagonal_split (h : G.Valid) {f : ι → ℝ} (hf : ∀ i, 0 < f i)
    {F : Line ι} (hF : F.periodic = h.C) (i : ι) :
    (h.change hf).C i i - F.F i i 0 / f i =
      (∑ r, (G.change f).w r * (h.change hf).C i r * ((G.pot f r - 1) * h.KT f r i)) +
      (F.periodic i i - F.F i i 0) / f i := by
  rw [← h.resolvent_identity hf i i, Mesh.Valid.KT, ← sq, Real.sqrt_sq (hf i).le, hF]
  ring

end Physical

end Ordered.Charts
