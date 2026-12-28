-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleWick
public import Mathlib.Tactic.ENatToNat

/-!
# Change of variables and matching the mass in §17
The two finite parts at unit
dilation are arbitrary. The functions B and J use the dilation laws of (fp:main).
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Ordered.Charts

/-- The two unit finite parts belong to the same fixed cylinder. -/
structure Physical where
  R : ℝ
  lam : ℝ
  mu : ℝ
  B₁ : ℝ
  J₁ : ℝ
  hR : 1 ≤ R
  hlam : 0 < lam

namespace Physical

variable (P : Physical)

theorem radius_pos : 0 < P.R := zero_lt_one.trans_le P.hR

def B (a : ℝ) := P.B₁ + (1 - a) / (4 * Real.pi)
def J (a : ℝ) := P.J₁ - Real.log a / (16 * Real.pi ^ 2)

def dR (a : ℝ) := 1 / (4 * P.R ^ 2) - 1 + a ^ 2 * (1 + P.mu) -
  12 * P.lam * a * P.B a + 96 * P.lam ^ 2 * a ^ 2 * P.J a

def dInf (c : ℝ) := -1 + c ^ 2 * (1 + P.mu) -
  3 * P.lam / Real.pi * c * (1 - c) - 6 * P.lam ^ 2 / Real.pi ^ 2 * c ^ 2 * Real.log c

def V (p : ℝ) := (1 - 1 / (4 * P.R ^ 2)) / p ^ 2

def k (a f : ℝ) := P.lam * a / f

@[simp] theorem dInf_one : P.dInf 1 = P.mu := by simp [dInf]

theorem k_physical {p : ℝ} (hp : 0 < p) : P.k p p = P.lam := by
  unfold k
  exact mul_div_cancel_right₀ _ hp.ne'

theorem finite_parts {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    P.V p - 1 + P.dR a / p ^ 2 + 12 * P.k a p * (P.B p / p) -
      96 * (P.k a p) ^ 2 * P.J p = P.dInf (a / p) := by
  unfold V dR dInf B J k
  rw [Real.log_div ha.ne' hp.ne']
  have hR := P.radius_pos
  have hπ := Real.pi_pos
  field_simp
  ring

/-- Diagonal and cube differences are evaluated before taking the cutoff away.
The third input is the already subtracted bracket, including both vertices. -/
def ringE (a f v diag bracket : ℝ) :=
  v - 1 + P.dR a / f ^ 2 + 12 * P.k a f * diag + 96 * bracket

def cubicE (a p diag bracket : ℝ) :=
  P.dInf (a / p) + 12 * P.k a p * diag + 96 * bracket

/-- Use common exclusions. Passing from C − K to C − E subtracts B/p,
whereas passing from the line to the cubic bracket adds k²J. -/
theorem match_finite_parts {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (diag bracket : ℝ) :
    P.ringE a p (P.V p) diag bracket =
    P.cubicE a p (diag - P.B p / p) (bracket + (P.k a p) ^ 2 * P.J p) := by
  unfold ringE cubicE
  rw [← P.finite_parts ha hp]
  ring

/-- The Euclidean field rescaling of an individual Green function. -/
def green (u : ℝ) := Real.exp (-u) / (4 * Real.pi * u)
def dilated (p q D : ℝ) := Real.exp (-(p * Real.sqrt q * D)) / (4 * Real.pi * D)

theorem green_rescale (p q D : ℝ) :
    green (p * Real.sqrt q * D) = dilated p q D / (p * Real.sqrt q) := by
  unfold green dilated
  rw [div_div]
  ring

theorem volume_cube {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (D : ℝ) :
    (p * q) ^ 3 * green (p * Real.sqrt q * D) ^ 3 =
      (Real.sqrt q) ^ 3 * dilated p q D ^ 3 := by
  rw [green_rescale]
  have hs := Real.sqrt_pos.mpr hq
  field_simp
  ring_nf
  rw [show Real.sqrt q ^ 6 = q ^ 3 by rw [show 6 = 2 * 3 by rfl, pow_mul, Real.sq_sqrt hq.le]]
  ring

end Physical

variable {ι : Type*}

/-- Site weights and conductances. The finite transformation also works
without symmetry. Positivity is needed to identify the operator. -/
structure Mesh (ι : Type*) where
  w : ι → ℝ
  c : ι → ι → ℝ

namespace Mesh

variable (G : Mesh ι) (f : ι → ℝ)

def change : Mesh ι where
  w i := f i ^ 3 * G.w i
  c i j := Real.sqrt (f i * f j) * G.c i j

def Symmetric := ∀ i j, G.c j i = G.c i j

theorem change_symm (hs : G.Symmetric) : (G.change f).Symmetric := by
  intro i j
  simp only [change, hs i j, mul_comm (f j) (f i)]

theorem change_pos (hw : ∀ i, 0 < G.w i) (hf : ∀ i, 0 < f i) (i : ι) :
    0 < (G.change f).w i :=
  mul_pos (pow_pos (hf i) 3) (hw i)

variable [Fintype ι]

def lap (x : ι → ℝ) (i : ι) := (∑ j, G.c i j * (x i - x j)) / G.w i
def pot (i : ι) := (Real.sqrt (f i) + G.lap (fun j => Real.sqrt (f j)) i) /
  (f i ^ 2 * Real.sqrt (f i))

def liftField (x : ι → ℝ) (i : ι) := Real.sqrt (f i) * x i

/-- Off-diagonal fluxes give the weighted graph. The remainder is the
diagonal potential obtained by testing the old operator on √f. -/
theorem conjugate (hf : ∀ i, 0 < f i) (x : ι → ℝ) (i : ι) :
    (G.change f).lap x i + G.pot f i * x i =
      (liftField f x i + G.lap (liftField f x) i) / (f i ^ 2 * Real.sqrt (f i)) := by
  have row :
      (∑ j, (G.change f).c i j * (x i - x j)) =
      Real.sqrt (f i) * ((∑ j, G.c i j * (liftField f x i - liftField f x j)) -
        (∑ j, G.c i j * (Real.sqrt (f i) - Real.sqrt (f j))) * x i) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [change, Real.sqrt_mul (hf i).le, liftField]
    ring
  unfold pot lap
  rw [row]
  have hi := hf i
  have hs := Real.sqrt_pos.mpr hi
  change _ / (f i ^ 3 * G.w i) + _ = _
  simp only [liftField, div_eq_mul_inv, mul_inv_rev]
  field_simp
  linear_combination (∑ j, G.c i j * (Real.sqrt (f i) * x i - Real.sqrt (f j) * x j) -
    (∑ j, G.c i j * (Real.sqrt (f i) - Real.sqrt (f j))) * x i) * (G.w i)⁻¹ *
    Real.sq_sqrt hi.le

def action (k m x : ι → ℝ) := ∑ i, G.w i *
  (x i * (G.lap x i + m i * x i) / 2 + k i * x i ^ 4)

theorem action_change (hf : ∀ i, 0 < f i) (q m x : ι → ℝ) :
    G.action q m (liftField f x) =
      (G.change f).action (fun i => q i / f i)
        (fun i => G.pot f i + (m i - 1) / f i ^ 2) x := by
  apply Finset.sum_congr rfl
  intro i _
  rw [add_mul, ← add_assoc ((G.change f).lap x i), G.conjugate f hf]
  have hi := hf i
  have hs := Real.sqrt_pos.mpr hi
  change G.w i * _ = f i ^ 3 * G.w i * _
  unfold liftField
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hi.le]
  ring_nf
  rw [show (Real.sqrt (f i)) ^ 3 = f i * Real.sqrt (f i) by
        rw [pow_succ, Real.sq_sqrt hi.le],
      show (Real.sqrt (f i)) ^ 5 = f i ^ 2 * Real.sqrt (f i) by
        rw [pow_succ, show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hi.le]]
  ring

/-- The test in the cylinder volume is f^(5/2) times the physical test. -/
theorem smear (hf : ∀ i, 0 < f i) (ψ x : ι → ℝ) :
    (∑ i, (G.change f).w i * ψ i * x i) =
    ∑ i, G.w i * (f i ^ 2 * Real.sqrt (f i) * ψ i) * liftField f x i := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [change, liftField]
  linear_combination -G.w i * f i ^ 2 * ψ i * x i * Real.sq_sqrt (hf i).le

end Mesh

/-- Image index 0 is the nearest lift. The infinite line subtraction uses
all images, cubed separately. -/
structure Line (ι : Type*) where
  F : ι → ι → ℤ → ℝ

def Line.periodic (F : Line ι) (i j : ι) := ∑' n : ℤ, F.F i j n
def Line.cube [Fintype ι] (F : Line ι) (G : Mesh ι) (i : ι) :=
  ∑ j, G.w j * ∑' n : ℤ, (F.F i j n) ^ 3

abbrev Lattice := Fin 3 → ℤ

structure Cubic where
  h : ℝ
  E : Lattice → ℝ
  hpos : 0 < h

def Cubic.cube (H : Cubic) := ∑' z : Lattice, H.h ^ 3 * H.E z ^ 3

namespace Mesh

variable [Fintype ι] (G : Mesh ι) (C : ι → ι → ℝ) (k e : ι → ℝ)

/-- The second vertex carries its own quartic. -/
def row (i : ι) := ∑ j, G.w j * k j * C i j ^ 3
def bare (i : ι) := 1 - 12 * k i * C i i + 96 * k i * G.row C k i + e i

/-- Use the scale graph at s=0. The field polynomials U and W only use C. -/
def scale (hs : ∀ i j, C j i = C i j) : Scale.Graph ι :=
  ⟨G.w, k, fun i => e i / 2, C, C, hs, hs⟩

def interaction (hs : ∀ i j, C j i = C i j) (x : ι → ℝ) :=
  (G.scale C k e hs).U (fun i _ => x i) () + (G.scale C k e hs).W (fun i _ => x i) ()

theorem interaction_row (hs : ∀ i j, C j i = C i j) (x : ι → ℝ) :
    G.interaction C k e hs x = ∑ i, G.w i *
      (k i * Scale.wick (C i i) (x i) true +
        (e i / 2 + 48 * k i * G.row C k i) * Scale.wick (C i i) (x i) false) := by
  simp only [interaction, Scale.Graph.U, Scale.Graph.W, Scale.single, Scale.pair, scale,
    Scale.Graph.site, Scale.Graph.wCoeff, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_mul (e i / 2), ← add_assoc, mul_add (G.w i) (_ + _)]
  congr 1
  simp only [row, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The constant dropped in the normalized action is the interaction at zero. -/
theorem scale_action (hs : ∀ i j, C j i = C i j) (x : ι → ℝ) :
    G.action k (G.bare C k e) x =
      G.action 0 1 x + G.interaction C k e hs x - G.interaction C k e hs 0 := by
  rw [interaction_row, interaction_row]
  simp only [action, Pi.zero_apply, Pi.one_apply, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [bare, Scale.wick, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem row_sub (k' : ι → ℝ) (i : ι) :
    G.row C (k' - k) i = G.row C k' i - G.row C k i := by
  simp only [row, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- Use the base remainder off A, with the correction demanded by W.
The same formula works for any reference value supplied by a cell average. -/
def glue (A : Set ι) (k' e' : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if i ∈ A then e' i else e i - 96 * k i * G.row C (k' - k) i

theorem exterior {A : Set ι} (k' e' : ι → ℝ) {i : ι} (hi : i ∉ A) (hk : k' i = k i) :
    G.bare C k' (G.glue C k e A k' e') i = G.bare C k e i := by
  simp only [bare, glue, ite_eq_right hi, row_sub, hk]
  ring

end Mesh

namespace Physical

variable [Fintype ι] (P : Physical) (G : Mesh ι) (f a : ι → ℝ)
  (F : Line ι) (C : ι → ι → ℝ)

def quartic (i : ι) := P.k (a i) (f i)

def lineMass (i : ι) :=
  1 + P.dR (a i) - 12 * P.lam * a i * F.F i i 0 +
    96 * P.lam ^ 2 * a i ^ 2 * F.cube G i

def ringRem (i : ι) :=
  P.ringE (a i) (f i) (G.pot f i) (C i i - F.F i i 0 / f i)
    ((P.quartic f a i) ^ 2 * F.cube G i -
      P.quartic f a i * (G.change f).row C (P.quartic f a) i)

theorem ring_mass (i : ι) :
    (G.change f).bare C (P.quartic f a) (P.ringRem G f a F C) i =
      G.pot f i + (P.lineMass G a F i - 1) / f i ^ 2 := by
  simp only [Mesh.bare, ringRem, ringE, lineMass, quartic, k, div_eq_mul_inv]
  ring

theorem ring_action (hf : ∀ i, 0 < f i) (x : ι → ℝ) :
    G.action (fun i => P.lam * a i) (P.lineMass G a F) (Mesh.liftField f x) =
      (G.change f).action (P.quartic f a)
        ((G.change f).bare C (P.quartic f a) (P.ringRem G f a F C)) x := by
  rw [G.action_change f hf, funext (P.ring_mass G f a F C)]
  rfl

variable (H : Cubic)

def cubicRem (i : ι) :=
  P.cubicE (a i) (f i) (C i i - H.E 0)
    ((P.quartic f a i) ^ 2 * H.cube - P.quartic f a i * G.row C (P.quartic f a) i)

def cubicMass (c : ℝ) := 1 + P.dInf c - 12 * (P.lam * c) * H.E 0 +
  96 * (P.lam * c) ^ 2 * H.cube

theorem cubic_mass (i : ι) :
    G.bare C (P.quartic f a) (P.cubicRem G f a C H) i =
      P.cubicMass H (a i / f i) := by
  simp only [Mesh.bare, cubicRem, cubicE, cubicMass, quartic, k]
  ring

theorem glued_mass (A : Set ι) [DecidablePred (· ∈ A)] (base e : ι → ℝ)
    (he : ∀ i ∉ A, a i = base i) (i : ι) :
    G.bare C (P.quartic f a)
      (G.glue C (P.quartic f base) e A (P.quartic f a) (P.cubicRem G f a C H)) i =
      A.piecewise (fun j => P.cubicMass H (a j / f j)) (G.bare C (P.quartic f base) e) i := by
  classical
  by_cases hi : i ∈ A
  · rw [Set.piecewise_eq_of_mem _ _ _ hi, ← P.cubic_mass G f a C H]
    simp only [Mesh.bare, Mesh.glue, ite_eq_left hi]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hi]
    exact G.exterior C _ e _ _ hi (by simp only [quartic, he i hi])

theorem physical_mass {p : ℝ} (hp : 0 < p) :
    P.cubicMass H (p / p) = 1 + P.mu - 12 * P.lam * H.E 0 + 96 * P.lam ^ 2 * H.cube := by
  simp [cubicMass, div_self hp.ne']

end Physical

end Ordered.Charts
