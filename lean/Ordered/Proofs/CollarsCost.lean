-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsSpin
public import Ordered.Proofs.CollarsDrift
public import Mathlib.Tactic.ENatToNat

/-!
# The collar cost on a finite product graph

Sections 20, 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

open Ordered.Scale

namespace Grid

variable {ι : Type} [Fintype ι] (G : Grid ι) (k b : ι → ℝ)

/-- Four diagrams depending on the quartic coefficient at K=C. -/
def fourth := pair G.w fun i j => (k i - k j)^2 * G.C i j^4
def triangleError := triple G.w fun i j l =>
  (G.graph k (fun _ => 0)).lambdaChange i j l * triangle G.C i j l
def row422 := triple G.w fun i j l =>
  k i * b j * b l * G.C i j^2 * G.C i l^2
def row442 := triple G.w fun i j l =>
  b i * k j * k l * G.C j l^3 * (G.C i j - G.C i l)^2

def quadraticOnly :=
  pair G.w (fun i j => -(b i * b j * G.C i j^2)) +
  triple G.w (fun i j l => 4/3 * b i * b j * b l * G.C i j * G.C j l * G.C l i)

/-- The 222 diagram and the quadratic-only part of the second coefficient
are independent of k. The cubic singularity is multiplied by a squared
increment before any estimate is made. -/
theorem zero_scale :
    (G.graph k b).finitePart = G.quadraticOnly b + 6*G.fourth k -
      288*G.triangleError k + 12*G.row422 k b - 48*G.row442 k b := by
  have hP : (G.graph k b).P = 0 := by
    simp [Graph.P,single,Graph.first,Graph.D,Graph.Q,graph]
  have hpair : pair G.w (G.graph k b).finitePair =
      6*G.fourth k + pair G.w (fun i j => -(b i * b j * G.C i j^2)) := by
    rw [fourth, ← Scale.pair_mul, ← Scale.pair_add]
    apply pair_congr
    intro i j
    simp [Graph.finitePair,Graph.beta,Graph.D,Graph.Q,graph]
    ring
  have htri : triple G.w (G.graph k b).finiteTriple =
      triple G.w (fun i j l => 4/3 * b i * b j * b l * G.C i j * G.C j l * G.C l i) +
        12*G.row422 k b + (-48)*G.row442 k b + (-288)*G.triangleError k := by
    unfold row422 row442 triangleError
    simp only [← triple_mul, ← triple_add]
    apply triple_congr
    intro i j l
    simp [Graph.finiteTriple, Graph.beta, Graph.D, Graph.Q, Graph.triangleChange,
      Graph.lambdaChange, graph]
    ring
  unfold Graph.finitePart
  change (G.graph k b).P + pair G.w _ + triple G.w _ = _
  rw [hP,hpair,htri,quadraticOnly]
  ring

def mass (k : ι → ℝ) := single G.w (fun i => |k i|)

/-- A square row at the vertex where the quartic changed. -/
def squareRow (i : ι) := ∑ j, G.w j * G.C i j^2

theorem bound422 {B Q : ℝ} (hb : ∀ i, |b i| ≤ B) (hq : ∀ i, G.squareRow i ≤ Q)
    (k' : ι → ℝ) : |G.row422 k b - G.row422 k' b| ≤ G.mass (k-k') * (B^2 * Q^2) := by
  unfold row422 triple mass single
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have hrow : 0 ≤ G.squareRow i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (G.weight j) (sq_nonneg _)
  refine le_trans (b := G.w i * |k i - k' i| * (B^2 * G.squareRow i ^ 2)) ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hrow (hq i) _) (sq_nonneg _)) (mul_nonneg (G.weight i) (abs_nonneg _)))
  rw [← Finset.sum_sub_distrib, squareRow, sq (∑ j, _), Finset.sum_mul,
    Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  have hbb := mul_le_mul (hb j) (hb l) (abs_nonneg _) ((abs_nonneg _).trans (hb j))
  rw [← mul_sub, show k i * b j * b l * G.C i j^2 * G.C i l^2 -
      k' i * b j * b l * G.C i j^2 * G.C i l^2 =
    (k i - k' i) * b j * b l * G.C i j^2 * G.C i l^2 by ring]
  simp only [abs_mul, abs_of_nonneg (G.weight _), abs_of_nonneg (sq_nonneg (_ : ℝ))]
  have hw := mul_nonneg (mul_nonneg (mul_nonneg (G.weight i) (G.weight j)) (G.weight l))
    (mul_nonneg (abs_nonneg (k i - k' i)) (mul_nonneg (sq_nonneg (G.C i j)) (sq_nonneg (G.C i l))))
  linarith only [mul_le_mul_of_nonneg_left hbb hw]

end Grid
namespace Grid

variable {ι : Type} [Fintype ι] (G : Grid ι) (k b : ι → ℝ)

/-- Localized covariance increment in the 442 estimate. Weighting by
the actual change makes the support condition explicit. -/
def increment (d : ι → ℝ) := triple G.w fun i j l =>
  |d j| * |G.C j l^3| * (G.C i j - G.C i l)^2

theorem bound442 {B : ℝ} (hb : ∀ i, |b i| ≤ B) (k' : ι → ℝ)
    (hk : ∀ i, |k i| ≤ B) (hk' : ∀ i, |k' i| ≤ B) :
    |G.row442 k b - G.row442 k' b| ≤ 2*B^2 * G.increment (k-k') := by
  let f := fun i j l => |k j - k' j| * |G.C j l^3| * (G.C i j - G.C i l)^2
  have he : 2*B^2 * G.increment (k-k') =
      triple G.w (fun i j l => B^2 * (f i j l + f i l j)) := by
    rw [triple_mul,triple_add,triple_swap G.w f]
    change 2*B^2 * triple G.w f = _
    ring
  rw [he]
  unfold row442 triple
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg
    (mul_nonneg (G.weight i) (G.weight j)) (G.weight l))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
    (mul_nonneg (G.weight i) (G.weight j)) (G.weight l))
  have h₁ : |k j * k l - k' j * k' l| ≤ B * (|k j - k' j| + |k l - k' l|) := by
    rw [show k j * k l - k' j * k' l =
      k l * (k j - k' j) + k' j * (k l - k' l) by ring, mul_add B]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hk l) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hk' j) (abs_nonneg _))
  have h₂ := mul_le_mul (hb i) h₁ (abs_nonneg _) ((abs_nonneg _).trans (hb i))
  dsimp only [f]
  rw [G.sym j l, show (G.C i l - G.C i j)^2 = (G.C i j - G.C i l)^2 by ring,
    ← sub_mul, ← sub_mul,
    show b i * k j * k l - b i * k' j * k' l = b i * (k j*k l - k' j*k' l) by ring]
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (_ : ℝ))]
  linarith only [mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (abs_nonneg (G.C j l^3)) (sq_nonneg (G.C i j - G.C i l)))]

end Grid

namespace Grid

variable {ι : Type} [Fintype ι] (G : Grid ι) (K : Rows ι) (k b : ι → ℝ)

/-- Integrated time variation against the cube. The diagonal contributes zero. -/
def variation := pair G.w fun i j => |k i-k j| * |G.C i j^3|

theorem correction_mass {B : ℝ} (hk : ∀ i, |k i| ≤ B) :
    G.mass (G.correction k) ≤ 48 * B * G.variation k := by
  unfold mass single variation pair
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only
  rw [correction_eq, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 48 by norm_num)]
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left (hk i) (by norm_num : (0:ℝ) ≤ 48))
    (Finset.abs_sum_le_sum_abs (fun j => G.w j * ((k i-k j) * G.C i j^3)) Finset.univ)
      (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hk i)))
  refine (mul_le_mul_of_nonneg_left hb (G.weight i)).trans_eq ?_
  simp only [abs_mul,abs_of_nonneg (G.weight _),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- One envelope for the changes of the four local rows. The fourth
difference is always combined with the singular diagonal term. -/
def images (i : ι) :=
  |G.delta K i| + (G.delta K i)^2 + |K.j i - G.rows.j i| +
    |G.rows.h i - K.h i - 4 * G.delta K i * K.j i| + |K.tri i - G.rows.tri i|

theorem scalar_le {B : ℝ} (hk : ∀ i, |k i| ≤ B) (hb : ∀ i, |b i| ≤ B) (i : ι) :
    |G.rowScalar K k b i| ≤ (4 * B + 12 * B^2 + 288 * B^3) * G.images K i := by
  have hB := (abs_nonneg _).trans (hk i)
  have hδ := abs_nonneg (G.delta K i)
  have hs := sq_nonneg (G.delta K i)
  have hj := abs_nonneg (K.j i - G.rows.j i)
  have hh := abs_nonneg (G.rows.h i - K.h i - 4 * G.delta K i * K.j i)
  have ht := abs_nonneg (K.tri i - G.rows.tri i)
  have ha : |G.delta K i| ≤ G.images K i := by unfold images; linarith
  have hc : (G.delta K i)^2 ≤ G.images K i := by unfold images; linarith
  have hd : |G.rows.h i - K.h i - 4 * G.delta K i * K.j i| ≤ G.images K i := by
    unfold images; linarith
  have he : |K.tri i - G.rows.tri i| ≤ G.images K i := by unfold images; linarith
  unfold rowScalar scalar
  refine (abs_add_le _ _).trans ?_
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  apply le_trans (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl)
  simp only [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (G.delta K i)),abs_pow,
    abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<12),
    abs_of_pos (by norm_num : (0:ℝ)<288)]
  linarith only [mul_le_mul (hk i) hc hs hB, mul_le_mul (hb i) ha hδ hB,
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hk i) 2) hd hh (sq_nonneg B),
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hk i) 3) he ht (pow_nonneg hB 3)]

/-- The remaining free-kernel estimates are stated as finite sums.
A is the spatial area, c is independent of the grid. The adjusted
residual includes the diagonal and local cube shifts. -/
structure Heat (l d : ι → ℝ) (A c : ℝ) : Prop where
  area : 0 ≤ A
  nonneg : 0 ≤ c
  k_bound : ∀ i, |k i| ≤ c
  l_bound : ∀ i, |l i| ≤ c
  b_bound : ∀ i, |b i| ≤ c
  d_bound : ∀ i, |d i| ≤ c
  common : ∀ i, |G.residual K l d i| ≤ c
  square : ∀ i, G.squareRow i ≤ c
  strips : ∃ ρ : ι → ℝ, (∀ i, 0 ≤ ρ i) ∧ (∀ i, ρ i < 1 → k i = l i ∧ b i = d i) ∧
    single G.w ρ ≤ c*A ∧ single G.w (fun i => ρ i * G.images K i) ≤ c*A
  adj_k : ∀ i, |G.adjusted K k b i| ≤ c
  adj_l : ∀ i, |G.adjusted K l d i| ≤ c
  variation_k : G.variation k ≤ c*A
  variation_l : G.variation l ≤ c*A
  fourth_k : |G.fourth k| ≤ c*A
  fourth_l : |G.fourth l| ≤ c*A
  triangle_k : |G.triangleError k| ≤ c*A
  triangle_l : |G.triangleError l| ≤ c*A
  increment : G.increment (k-l) ≤ c*A

end Grid

namespace Grid

variable {ι : Type} [Fintype ι] {G : Grid ι} {K : Rows ι} {k b l d : ι → ℝ} {A c : ℝ}

theorem strip_bound {ρ f g v : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hfg : ∀ i, ρ i < 1 → f i = g i) (hf : ∀ i, |f i| ≤ c*v i) (hg : ∀ i, |g i| ≤ c*v i)
    (hc : 0 ≤ c) (hs : single G.w (fun i => ρ i * v i) ≤ A) :
    G.mass (f-g) ≤ 2*c*A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
  unfold mass single
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  have hp := (abs_nonneg _).trans (hf i)
  rw [show 2*c*(G.w i * (ρ i * v i)) = G.w i * (2 * (c*v i) * ρ i) by ring]
  apply mul_le_mul_of_nonneg_left _ (G.weight i)
  rcases lt_or_ge (ρ i) 1 with hi | hi
  · rw [hfg i hi,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (hρ i)
  · refine (abs_sub _ _).trans ?_
    linarith [hf i,hg i,mul_le_mul_of_nonneg_left hi hp]

namespace Heat

variable (H : G.Heat K k b l d A c)
include H

theorem localized {f g : ι → ℝ} (hf : ∀ i, |f i| ≤ c) (hg : ∀ i, |g i| ≤ c)
    (he : ∀ i, k i = l i → b i = d i → f i = g i) :
    G.mass (f-g) ≤ 2*c*(c*A) := by
  obtain ⟨ρ,hp,hs,hm,_⟩ := H.strips
  apply strip_bound (v := fun _ => 1) hp
    (fun i hi => he i (hs i hi).1 (hs i hi).2) _ _ H.nonneg
  · simpa only [mul_one] using hm
  · simpa only [mul_one] using hf
  · simpa only [mul_one] using hg

theorem rows_cost :
    |single G.w (G.rowScalar K k b) - single G.w (G.rowScalar K l d)| ≤
      2 * (4*c + 12*c^2 + 288*c^3) * (c*A) := by
  obtain ⟨ρ,hp,hs,_,hm⟩ := H.strips
  have hc := H.nonneg
  refine le_trans (b := G.mass (G.rowScalar K k b - G.rowScalar K l d)) ?_
    (strip_bound hp ?_ (G.scalar_le K k b H.k_bound H.b_bound)
      (G.scalar_le K l d H.l_bound H.d_bound) (by positivity) hm)
  · unfold single mass single
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub, Pi.sub_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => by rw [abs_mul,abs_of_nonneg (G.weight i)]
  · intro i hi
    unfold rowScalar
    rw [(hs i hi).1,(hs i hi).2]

theorem residual_cost :
    G.mass (G.residual K k b - G.residual K l d) ≤ (2*c*c + 96*c*c)*A := by
  have hc := H.nonneg
  have ha := H.localized H.adj_k H.adj_l (by
    intro i hi hj; unfold adjusted; rw [hi,hj])
  have hk := (G.correction_mass k H.k_bound).trans
    (mul_le_mul_of_nonneg_left H.variation_k (by positivity))
  have hl := (G.correction_mass l H.l_bound).trans
    (mul_le_mul_of_nonneg_left H.variation_l (by positivity))
  refine le_trans (b := G.mass (G.adjusted K k b - G.adjusted K l d) +
      (G.mass (G.correction k) + G.mass (G.correction l))) ?_ (by linarith)
  unfold mass single
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply, residual, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (G.weight i)
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)

def diagrams (c : ℝ) := 12*c + 576*c + 12*(2*c*c)*(c^2*c^2) + 48*(2*c^2)*c

theorem finite_cost :
    |(G.graph k (G.residual K l d)).finitePart - (G.graph l (G.residual K l d)).finitePart| ≤
      diagrams c * A := by
  have hc := H.nonneg
  have hm := H.localized H.k_bound H.l_bound (fun _ he _ => he)
  have h₁ := (G.bound422 k _ H.common H.square l).trans
    (mul_le_mul_of_nonneg_right hm (by positivity))
  have h₂ := (G.bound442 k _ H.common l H.k_bound H.l_bound).trans
    (mul_le_mul_of_nonneg_left H.increment (by positivity))
  rw [zero_scale, zero_scale, abs_le]
  unfold diagrams
  constructor <;> linarith [(abs_le.mp H.fourth_k).1, (abs_le.mp H.fourth_k).2,
    (abs_le.mp H.fourth_l).1, (abs_le.mp H.fourth_l).2, (abs_le.mp H.triangle_k).1,
    (abs_le.mp H.triangle_k).2, (abs_le.mp H.triangle_l).1, (abs_le.mp H.triangle_l).2,
    (abs_le.mp h₁).1, (abs_le.mp h₁).2, (abs_le.mp h₂).1, (abs_le.mp h₂).2]

end Heat

def interpolate (k l : ι → ℝ) (u : ℝ) (i : ι) := (1-u)*l i + u*k i

/-- The scale inputs are used only at the fixed compact residual of the
second endpoint. Derivatives of the two-vertex correction are not needed. -/
def Path (G : Grid ι) (k l b : ι → ℝ) (A c : ℝ) : Prop :=
  let F := fun u => G.F (interpolate k l u) b
  let V := fun u => (G.graph (interpolate k l u) b).V₀
  ContinuousOn (fun u => F u + V u) (Icc 0 1) ∧
    ∃ M : ℝ, 0 ≤ M ∧ M ≤ c*A ∧ ∀ u ∈ Ioo (0 : ℝ) 1,
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
        (P : ScalePath E c), P.Identities F V M u

theorem path_cost (hp : G.Path k l b A c) (hc : 0 ≤ c) :
    |(G.F k b + (G.graph k b).V₀) - (G.F l b + (G.graph l b).V₀)| ≤
      c * (driftConst c * 8) * A := by
  obtain ⟨hcont,M,hM,hm,h⟩ := hp
  have hi := first_integrated hM hcont h
  rw [show interpolate k l 1 = k by ext i; simp [interpolate],
      show interpolate k l 0 = l by ext i; simp [interpolate]] at hi
  rw [mul_right_comm c]
  exact hi.trans (mul_le_mul_of_nonneg_right hm (by
    unfold driftConst flowConst errorConst; positivity))

/-- Explicit area coefficient, independent of ring count, period and mesh. -/
def cost (c : ℝ) := c * (driftConst c * 8) + Heat.diagrams c +
  c * (2*c*c + 96*c*c) + 2 * (4*c + 12*c^2 + 288*c^3)*c

/-- (cr:collar) under the free row, spin and stochastic scale inputs.
Z must be positive at the final endpoint. Only two spin bounds are needed. -/
theorem collar (H : G.Heat K k b l d A c)
    (P : G.Spins k (G.residual K k b) c) (Q : G.Spins k (G.residual K l d) c)
    (hz : 0 < G.Z l (G.residual K l d)) (hp : G.Path k l (G.residual K l d) A c) :
    |G.localPressure K k b - G.localPressure K l d| ≤ cost c * A := by
  have hs := (P.change Q).trans (mul_le_mul_of_nonneg_left H.residual_cost H.nonneg)
  have hf := path_cost hp H.nonneg
  have ht := H.finite_cost
  have hu := H.rows_cost
  rw [local_eq G K k b P.positive, local_eq G K l d hz, abs_le]
  have he (a : ι → ℝ) : G.compact a (G.residual K l d) =
      G.F a (G.residual K l d) + (G.graph a (G.residual K l d)).V₀ -
        (G.graph a (G.residual K l d)).finitePart :=
    (G.graph a (G.residual K l d)).subtracted_identity _
  unfold cost
  constructor <;> linarith only [he k, he l, (abs_le.mp hs).1, (abs_le.mp hs).2,
    (abs_le.mp hf).1, (abs_le.mp hf).2, (abs_le.mp ht).1, (abs_le.mp ht).2,
    (abs_le.mp hu).1,(abs_le.mp hu).2]

end Grid

end Ordered.Collars
