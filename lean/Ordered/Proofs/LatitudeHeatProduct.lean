-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatDisplacement
public import Ordered.Proofs.LatitudeHeatCircle

/-!
# The actual product Laplacian and product heat flow
Establish separation
of variables for the normalized graph matrices and densities.
-/

@[expose] public section
noncomputable section

open Real Ordered.Thermal

namespace Ordered.Charts

namespace Mesh

variable {ι : Type*} [Fintype ι] {G : Mesh ι} {N : ℕ} [NeZero N] {ε : ℝ}

/-- A solution is determined by its initial data by pairing with the
backward equation on point sources. -/
theorem Valid.flow_unique (h : G.Valid) (u : ℝ → ι → ℝ)
    (hu : ∀ s i, HasDerivAt (fun r => u r i) (-G.lap (u s) i) s)
    (t : ℝ) (i : ι) : u t i = G.flow t (u 0) i := by
  have he := h.pair_constant u (fun s => G.flow (t-s) (G.delta i)) hu (by
    intro s r
    simpa [Function.comp_def] using!
      (G.flow_deriv (G.delta i) (t-s) r).comp s ((hasDerivAt_id' s).const_sub t)) t 0
  rw [sub_self, G.flow_zero, h.delta_pair, sub_zero, G.pair_comm] at he
  exact he.trans (h.kernel_action t (u 0) i)

def periodic (G : Mesh ι) (N : ℕ) [NeZero N] (ε : ℝ) :=
  G.product (Equiv.addRight (1 : ZMod N)) ε

omit [Fintype ι] in
theorem Valid.periodic (h : G.Valid) (N : ℕ) [NeZero N] (hε : 0 < ε) :
    (G.periodic N ε).Valid :=
  G.product_valid _ _ h hε

theorem lap_scale (G : Mesh ι) (c : ℝ) (x : ι → ℝ) (i : ι) :
    G.lap (fun j => c * x j) i = c * G.lap x i := by
  simp only [lap, ← mul_sub, mul_left_comm (G.c i _) c, ← Finset.mul_sum, mul_div_assoc]

theorem Valid.periodic_lap (h : G.Valid) (hε : 0 < ε)
    (f : ZMod N × ι → ℝ) (t : ZMod N) (i : ι) :
    (G.periodic N ε).lap f (t,i) =
    G.lap (fun j => f (t,j)) i + (CircleHeat.mesh N ε).lap (fun s => f (s,i)) t := by
  classical
  let a (j : ι) := G.c i j * (f (t,i) - f (t,j))
  let b (s : ZMod N) := (CircleHeat.mesh N ε).c t s * (f (t,i) - f (s,i))
  have hsplit (s : ZMod N) (j : ι) :
      (G.periodic N ε).c (t,i) (s,j) * (f (t,i) - f (s,j)) =
      (if t = s then ε * a j else 0) + (if i = j then G.w i * b s else 0) := by
    simp only [Mesh.periodic, Mesh.product, Equiv.coe_addRight, a, b, CircleHeat.mesh,
      show t = s+1 ↔ s+1 = t from eq_comm]
    by_cases he : t = s <;> by_cases hj : i = j
    · subst s; subst j; simp
    · subst s; simp [hj]; ring
    · subst j
      by_cases h1 : t+1 = s <;> by_cases h2 : s+1 = t <;>
        simp only [ite_true, ite_eq_right he, h1, h2, ite_false] <;> ring
    · simp [he,hj]
  have he : ∑ y, (G.periodic N ε).c (t,i) y * (f (t,i) - f y) =
      ε * (∑ j, a j) + G.w i * (∑ s, b s) := by
    rw [Fintype.sum_prod_type]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp [Finset.mul_sum]
  rw [lap, he]
  change _ / (ε * G.w i) = (∑ j, a j) / G.w i + (∑ s, b s) / ε
  have hi := h.pos i
  field_simp

theorem Valid.thermal_matrix [DecidableEq ι] (h : G.Valid) (N : ℕ) [NeZero N] (hε : 0 < ε) :
    (G.periodic N ε).matrix = prodLapMat N ε G.matrix := by
  have he : ∀ (f : ZMod N × ι → ℝ) t i,
      matAct (G.periodic N ε).matrix f (t,i) =
      matAct (prodLapMat N ε G.matrix) f (t,i) := by
    intro f t i
    rw [matrix_action, h.periodic_lap hε, ← G.matrix_action, ← Mesh.matrix_action,
      CircleHeat.matrix]
    unfold matAct
    rw [Fintype.sum_prod_type]
    simp only [prodLapMat, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp
  funext x y
  simpa [matAct, mul_ite] using he (fun j => if j = y then 1 else 0) x.1 x.2

theorem Valid.kernel_product (h : G.Valid) (N : ℕ) [NeZero N] (hε : 0 < ε) :
    (G.periodic N ε).kernel = prodHeat (CircleHeat.mesh N ε).kernel G.kernel := by
  classical
  let P := G.periodic N ε
  let T := CircleHeat.mesh N ε
  funext s x y
  let u (r : ℝ) (z : ZMod N × ι) := T.kernel r x.1 z.1 * G.kernel r x.2 z.2
  have h0 : u 0 = P.delta x := by
    funext z
    simp only [u, kernel_zero, delta, T, P, Mesh.periodic, Mesh.product, CircleHeat.mesh]
    by_cases ht : x.1 = z.1 <;> by_cases hi : x.2 = z.2
    · have e : x = z := Prod.ext ht hi
      subst z
      simp [mul_inv_rev, mul_comm]
    all_goals
      have hne : z ≠ x := by intro he; subst z; simp_all
      simp [*]
  have hd : ∀ r z, HasDerivAt (fun a => u a z) (-P.lap (u r) z) r := by
    rintro r ⟨v,i⟩
    have he : P.lap (u r) (v,i) =
        T.kernel r x.1 v * G.lap (G.kernel r x.2) i +
        G.kernel r x.2 i * T.lap (T.kernel r x.1) v := by
      rw [show P = G.periodic N ε by rfl, h.periodic_lap hε]
      congr 1
      · exact G.lap_scale _ _ _
      · have hh : (fun w => u r (w,i)) = fun w => G.kernel r x.2 i * T.kernel r x.1 w := by
          funext w; exact mul_comm ..
        rw [hh]
        exact T.lap_scale _ _ _
    rw [he]
    have h1 : HasDerivAt (fun a => T.kernel a x.1 v) (-T.lap (T.kernel r x.1) v) r :=
      T.flow_deriv _ _ _
    have h2 : HasDerivAt (fun a => G.kernel a x.2 i) (-G.lap (G.kernel r x.2) i) r :=
      G.flow_deriv _ _ _
    convert h1.mul h2 using 1
    ring
  have hsol := (h.periodic N hε).flow_unique u hd s y
  rw [h0] at hsol
  exact hsol.symm

end Mesh

end Ordered.Charts
