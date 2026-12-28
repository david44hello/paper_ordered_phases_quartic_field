-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsGreen
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# The first chart family
The centered latitude
cells of §6, the periodic time grid, and the transformed graph of §16.
-/

@[expose] public section
noncomputable section

open Filter Topology Real

namespace Ordered.Charts

namespace Latitude

variable {n m : ℕ}

def width (R : ℝ) (n : ℕ) := π * R / n
def angle (n : ℕ) (i : ℕ) := (i : ℝ) * π / n
def radius (R : ℝ) (i : Fin n) := R * sin ((angle n i.val + angle n (i.val+1)) / 2)
def weight (R : ℝ) (i : Fin n) := R ^ 2 * (cos (angle n i.val) - cos (angle n (i.val+1)))

theorem weight_integral {R : ℝ} (hR : 0 < R) (i : Fin n) :
    (∫ s in (i.val : ℝ) * width R n..((i.val:ℝ) + 1) * width R n, R * sin (s / R)) =
      weight R i := by
  have deriv : ∀ x : ℝ, HasDerivAt (fun s => -(R ^ 2) * cos (s / R)) (R * sin (x / R)) x := by
    intro x
    convert ((((hasDerivAt_id' x).div_const R).cos).const_mul (-(R ^ 2))) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv x)
    ((by fun_prop : Continuous (fun s : ℝ => R * sin (s / R))).intervalIntegrable _ _)]
  simp only [width, weight, angle, Nat.cast_add, Nat.cast_one]
  rw [show (i.val : ℝ) * (π * R / n) / R = i.val * π / n by field_simp,
      show ((i.val : ℝ) + 1) * (π * R / n) / R = (i.val + 1) * π / n by field_simp]
  ring

theorem angles (i : Fin n) :
    0 ≤ angle n i.val ∧ angle n i.val < angle n (i.val+1) ∧ angle n (i.val+1) ≤ π := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have hi : ((i.val + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast i.isLt
  unfold angle
  refine ⟨by positivity, (div_lt_div_iff_of_pos_right hn).mpr ?_, (div_le_iff₀ hn).mpr ?_⟩
  · exact mul_lt_mul_of_pos_right (by norm_cast; omega) pi_pos
  · rw [mul_comm π]
    exact mul_le_mul_of_nonneg_right hi pi_pos.le

theorem weight_pos {R : ℝ} (hR : 0 < R) (i : Fin n) : 0 < weight R i := by
  obtain ⟨h₁,h₂,h₃⟩ := angles i
  exact mul_pos (sq_pos_of_pos hR)
    (sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi h₁ h₃ h₂))

theorem total (R : ℝ) (hn : 0 < n) : ∑ i : Fin n, weight R i = 2 * R ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [weight, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => cos (angle n j) - cos (angle n (j+1))) n]
  rw [Finset.sum_range_sub' (fun j => cos (angle n j))]
  have he : angle n n = π := by unfold angle; field_simp
  rw [he, show angle n 0 = 0 by simp [angle], cos_zero, cos_pi]
  ring

def longitude (m : ℕ) := 2 * π / m
abbrev Sites (n m : ℕ) := Fin n × ZMod m

open Classical in
/-- Meridian edge conductance before the longitude volume factor. -/
def meridian (R : ℝ) (i j : Fin n) :=
  if i.val + 1 = j.val then R * sin (angle n j.val) / width R n else 0

open Classical in
/-- Forward edges, followed by symmetrization. This also counts the two
directions with their multiplicity on very small cycles. -/
def forward (R : ℝ) (x y : Sites n m) :=
  (if x.2 = y.2 then longitude m * meridian R x.1 y.1 else 0) +
  if x.1 = y.1 ∧ x.2 + 1 = y.2 then
    weight R x.1 / (longitude m * radius R x.1 ^ 2) else 0

def sphere (R : ℝ) (n m : ℕ) : Mesh (Sites n m) where
  w x := longitude m * weight R x.1
  c x y := forward R x y + forward R y x

theorem sphere_valid {R : ℝ} (hR : 0 < R) (n m : ℕ) [NeZero m] :
    (sphere R n m).Valid := by
  have hm : 0 < longitude m := div_pos (by positivity) (Nat.cast_pos.mpr (NeZero.pos m))
  have hmer : ∀ i j : Fin n, 0 ≤ meridian R i j := by
    intro i j
    unfold meridian
    split
    · obtain ⟨h₁, h₂, h₃⟩ := angles j
      exact div_nonneg (mul_nonneg hR.le (sin_nonneg_of_nonneg_of_le_pi h₁ (h₂.le.trans h₃)))
        (by unfold width; positivity)
    · exact le_rfl
  have hf : ∀ x y : Sites n m, 0 ≤ forward R x y := by
    intro x y
    apply add_nonneg
    · split; exact mul_nonneg hm.le (hmer ..); exact le_rfl
    · split; exact div_nonneg (weight_pos hR _).le (mul_nonneg hm.le (sq_nonneg _)); exact le_rfl
  exact ⟨fun x => mul_pos hm (weight_pos hR x.1), fun x y => add_comm _ _,
    fun x y => add_nonneg (hf x y) (hf y x)⟩

theorem sphere_volume (R : ℝ) (hn : 0 < n) (m : ℕ) [NeZero m] :
    (∑ x, (sphere R n m).w x) = 4 * π * R ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [sphere, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ← Finset.mul_sum, total R hn, longitude]
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  field_simp
  ring

end Latitude

namespace Mesh

variable {ι τ : Type*} (G : Mesh ι) (σ : Equiv.Perm τ) (ε : ℝ)

open Classical in
def product : Mesh (τ × ι) where
  w x := ε * G.w x.2
  c x y :=
    (if x.1 = y.1 then ε * G.c x.2 y.2 else 0) +
    (if x.2 = y.2 then
      (if σ x.1 = y.1 then G.w x.2 / ε else 0) +
      (if x.1 = σ y.1 then G.w x.2 / ε else 0) else 0)

theorem product_valid (h : G.Valid) (hε : 0 < ε) : (G.product σ ε).Valid := by
  refine ⟨fun i => mul_pos hε (h.pos i.2), ?_, ?_⟩
  · intro i j
    simp only [product, h.symm i.2 j.2]
    by_cases he : i.2 = j.2
    · simp only [he, ite_true]
      grind
    · simp only [ite_eq_right he, ite_eq_right (Ne.symm he)]
      grind
  · intro i j
    have hc := h.nonneg i.2 j.2
    have hw := h.pos i.2
    simp only [product]
    split_ifs <;> positivity

variable [Fintype ι] [Fintype τ]

theorem time_lap (h : G.Valid) (u : τ → ℝ) (t : τ) (i : ι) :
    (G.product σ ε).lap (fun x => u x.1) (t,i) =
    (2 * u t - u (σ t) - u (σ.symm t)) / ε ^ 2 := by
  classical
  have he : ∀ a : τ, ∀ j : ι,
      (G.product σ ε).c (t,i) (a,j) * (u t - u a) =
      (if i = j then
        (if a = σ t then G.w i / ε * (u t - u a) else 0) +
        (if a = σ.symm t then G.w i / ε * (u t - u a) else 0) else 0) := by
    intro a j
    have hs : t = σ a ↔ a = σ.symm t := by rw [eq_comm, Equiv.eq_symm_apply]
    simp only [product, add_mul, ite_mul, zero_mul, hs, show σ t = a ↔ a = σ t from eq_comm]
    by_cases ht : t = a <;> simp [ht]
  rw [lap, Fintype.sum_prod_type]
  simp only [he]
  simp [product, Finset.sum_add_distrib]
  have hw := h.pos i
  by_cases hε : ε = 0
  · simp [hε]
  · field_simp
    ring

def timePotential (u : τ → ℝ) (t : τ) :=
  (sqrt (u t) + (2 * sqrt (u t) - sqrt (u (σ t)) - sqrt (u (σ.symm t))) / ε ^ 2) /
    (u t ^ 2 * sqrt (u t))

theorem product_pot (h : G.Valid) (u : τ → ℝ) (t : τ) (i : ι) :
    (G.product σ ε).pot (fun x => u x.1) (t,i) = timePotential σ ε u t := by
  unfold pot timePotential
  rw [time_lap G σ ε h (fun t => sqrt (u t))]

end Mesh

namespace Physical

def period (P : Physical) := 2 * (P.R * log 5)
theorem period_pos (P : Physical) : 0 < P.period :=
  mul_pos (by norm_num) (mul_pos P.radius_pos (log_pos (by norm_num)))

def profile (P : Physical) (t : ℝ) := exp (min t (P.period - t) / P.R)

def ring (P : Physical) (n m N : ℕ) :=
  (Latitude.sphere P.R n m).product (Equiv.addRight (1 : ZMod N)) (P.period / N)

theorem ring_valid (P : Physical) (n m N : ℕ) [NeZero m] [NeZero N] :
    (P.ring n m N).Valid :=
  Mesh.product_valid _ _ _ (Latitude.sphere_valid P.radius_pos n m)
    (div_pos P.period_pos (Nat.cast_pos.mpr (NeZero.pos N)))

end Physical

end Ordered.Charts
