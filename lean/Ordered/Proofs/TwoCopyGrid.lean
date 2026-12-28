-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Order.Interval.Finset.Box
public import QuarticField.Model
public import Ordered.Proofs.TwoCopyLattice

/-! The finite-grid geometry behind the projection and shift in (T1).
We use half-open lifts and check the permutation of sites at the seam. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical Topology ENNReal
namespace Ordered.TwoCopy

open Parity

/-- Spatial average on the half-open cube of side R with corner z.
The lift to the lattice makes this a periodic average also across a seam. -/
def average (m s n : ℕ) (z : Space) (φ : Torus m s → ℝ) :=
  mesh m ^ 3 / width n ^ 3 * ∑ x ∈ sites m n z, φ (project m s x)

/-- The separated mark I of Zhao §5.1, written on the block grid.
The two terms translate in opposite directions after reindexing.
The block pairing uses volume R³. -/
def separatedMark (m n j : ℕ) (z : Config (Torus m (index n j))) :=
  let A := average m (index n j) n
  let u := fun i => U i z
  let v := fun i => V i z
  width n ^ 3 / 2 * ∑ t ∈ full j,
    let x := corner n j t
    let y := x + separated n
    A x u * A y v + A y u * A x v

namespace Grid

variable {m n s j : ℕ} {t u : Cell} {x y : Site}

/-- Number of lattice spacings along one edge of a block. -/
def steps (m n : ℕ) := (2:ℕ)^n * 2^(m+1)

theorem width_div_mesh (m n : ℕ) : width n / mesh m = steps m n := by
  simp [width, mesh, steps, inv_pow, div_eq_mul_inv]

theorem mesh_mul_steps (m n : ℕ) : mesh m * steps m n = width n := by
  rw [← width_div_mesh, mul_div_cancel₀ _ (mesh_pos m).ne']

theorem mem_sites {z : Space} :
    x ∈ sites m n z ↔ ∀ i, z i ≤ point m x i ∧ point m x i < z i + width n := by
  rw [sites, Set.Finite.mem_toFinset]
  rfl

theorem card_sites (m n : ℕ) (z : Space) :
    (sites m n z).card = steps m n ^ 3 := by
  have hs : sites m n z = Fintype.piFinset (fun i : Fin 3 =>
      Finset.Ico ⌈z i / mesh m⌉ ⌈(z i + width n) / mesh m⌉) := by
    ext x
    simp only [mem_sites, Fintype.mem_piFinset, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil,
      div_le_iff₀' (mesh_pos _), lt_div_iff₀' (mesh_pos _), point]
  rw [hs, Fintype.card_piFinset]
  simp [Int.card_Ico, add_div, width_div_mesh, Int.ceil_add_natCast]

theorem block_volume (m n : ℕ) (z : Space) :
    mesh m ^ 3 * (sites m n z).card = width n ^ 3 := by
  rw [card_sites, Nat.cast_pow, ← mul_pow, mesh_mul_steps]

def coord (t : Cell) : Fin 3 → ℕ := ![t.1, t.2.1, t.2.2]

theorem mem_full : t ∈ full j ↔ ∀ i, coord t i < 2 * count j := by
  simp [full, cells, coord, Fin.forall_fin_succ]

theorem lift_range (ht : t ∈ full j) (hx : x ∈ sites m n (corner n j t)) (i : Fin 3) :
    -length n j / 4 ≤ point m x i ∧ point m x i < -length n j / 4 + length n j := by
  have hr := width_pos n
  have h := (mem_sites.mp hx) i
  have hc : (coord t i : ℝ) + 1 ≤ 2 * (count j : ℝ) := by
    exact_mod_cast (mem_full.mp ht i)
  change -length n j / 4 + width n * (coord t i : ℝ) ≤ point m x i ∧
    point m x i < -length n j / 4 + width n * (coord t i : ℝ) + width n at h
  constructor
  · linarith [show 0 ≤ width n * (coord t i : ℝ) by positivity]
  · linarith [length_eq n j, mul_le_mul_of_nonneg_left hc hr.le]

theorem mesh_period (m s : ℕ) : mesh m * (period m s : ℝ) = side s := by
  unfold mesh period
  push_cast
  rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]

theorem unique_lift (ht : t ∈ full j) (hu : u ∈ full j)
    (hx : x ∈ sites m n (corner n j t)) (hy : y ∈ sites m n (corner n j u))
    (h : project m (index n j) x = project m (index n j) y) : x = y := by
  funext i
  let s := index n j
  have hd : (period m s : ℤ) ∣ x i - y i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h.symm i)
  obtain ⟨k, hk⟩ := hd
  have hd' : (x i : ℝ) - y i = (period m s : ℝ) * k := by exact_mod_cast hk
  have hl : point m x i - point m y i = length n j * k := by
    change mesh m * (x i : ℝ) - mesh m * (y i : ℝ) = (side s : ℝ) * k
    rw [← mul_sub, hd', ← mul_assoc, mesh_period]
  have ha := lift_range ht hx i
  have hb := lift_range hu hy i
  have hp : 0 < length n j := by unfold length side; positivity
  have hlt : (k : ℝ) < 1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith
  have hgt : (-1:ℝ) < k := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith
  have ha' : k < 1 := by exact_mod_cast hlt
  have hb' : -1 < k := by exact_mod_cast hgt
  rw [show k = 0 by omega, mul_zero] at hk
  omega

theorem unique_cell (hx : x ∈ sites m n (corner n j t))
    (hy : x ∈ sites m n (corner n j u)) : t = u := by
  have hle {a b : Cell} (ha : x ∈ sites m n (corner n j a))
      (hb : x ∈ sites m n (corner n j b)) (i : Fin 3) : coord a i ≤ coord b i := by
    by_contra! h
    have hc : (coord b i : ℝ) + 1 ≤ coord a i := by exact_mod_cast h
    have hh := ((mem_sites.mp ha i).1).trans_lt (mem_sites.mp hb i).2
    change -length n j / 4 + width n * (coord a i : ℝ) <
      -length n j / 4 + width n * (coord b i : ℝ) + width n at hh
    linarith [mul_le_mul_of_nonneg_left hc (width_pos n).le]
  have hi (i) := le_antisymm (hle hx hy i) (hle hy hx i)
  exact Prod.ext (hi 0) (Prod.ext (hi 1) (hi 2))

def lifts (m n j : ℕ) : Finset (Σ _ : Cell, Site) :=
  (full j).sigma (fun t => sites m n (corner n j t))

def reduce (m n j : ℕ) (a : Σ _ : Cell, Site) := project m (index n j) a.2

theorem reduce_inj (m n j : ℕ) : Set.InjOn (reduce m n j) (lifts m n j) := by
  rintro ⟨t, x⟩ hx ⟨u, y⟩ hy h
  simp only [Finset.mem_coe, lifts, Finset.mem_sigma] at hx hy
  have hxy := unique_lift hx.1 hy.1 hx.2 hy.2 h
  subst y
  have htu := unique_cell hx.2 hy.2
  subst u
  rfl

theorem reduce_all (m n j : ℕ) : (lifts m n j).image (reduce m n j) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_iff.mpr (reduce_inj _ _ _), lifts, Finset.card_sigma]
  simp only [card_sites, Finset.sum_const, smul_eq_mul, full, cells, Finset.card_product,
    Finset.card_range, Torus, Fintype.card_fun, Fintype.card_fin, ZMod.card, period, side_eq,
    count, steps, pow_add]
  ring

/-- Half-open cells partition the torus, with no missing or repeated sites. -/
theorem sum_torus (φ : Torus m (index n j) → ℝ) :
    ∑ i, φ i = ∑ t ∈ full j, ∑ x ∈ sites m n (corner n j t), φ (project m (index n j) x) := by
  rw [← reduce_all m n j, Finset.sum_image (reduce_inj _ _ _), lifts, Finset.sum_sigma]
  rfl

abbrev Spins (m n j : ℕ) := Torus m (index n j) → ℝ

/-- Orthogonal block averaging on the periodic grid. -/
def B (φ : Spins m n j) : Spins m n j := fun i =>
  ∑ t ∈ full j, if ∃ x ∈ sites m n (corner n j t), project m (index n j) x = i
    then average m (index n j) n (corner n j t) φ else 0

theorem B_on_cell (φ : Spins m n j) (ht : t ∈ full j)
    (hx : x ∈ sites m n (corner n j t)) :
    B φ (project m (index n j) x) = average m (index n j) n (corner n j t) φ := by
  unfold B
  rw [Finset.sum_eq_single_of_mem t ht, ite_eq_left (by exact ⟨x, hx, rfl⟩)]
  intro u hu hne
  exact ite_eq_right (by
    rintro ⟨y, hy, he⟩
    have hyx := unique_lift hu ht hy hx he
    subst y
    exact hne (unique_cell hy hx))

theorem point_add (m : ℕ) (x y : Site) : point m (x + y) = point m x + point m y := by
  ext i
  simp [point, mul_add]

theorem project_add (m s : ℕ) (x y : Site) :
    project m s (x + y) = project m s x + project m s y := by
  ext i
  simp [project]

def displacement (m n : ℕ) : Site := Pi.single 0 (3 * steps m n)

theorem point_displacement (m n : ℕ) : point m (displacement m n) = separated n := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp [point, displacement, separated, ← show width n = 2^n by rfl]
    rw [mul_left_comm, mesh_mul_steps]
  · simp [point, displacement, separated, hi]

def wrap (m n j : ℕ) : Site := Pi.single 0 (period m (index n j))

theorem project_wrap (m n j : ℕ) : project m (index n j) (wrap m n j) = 0 := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp [project, wrap]
  · simp [project, wrap, hi]

theorem point_wrap (m n j : ℕ) : point m (wrap m n j) = Pi.single 0 (length n j) := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp [point, wrap, length, mesh_period]
  · simp [point, wrap, hi]

theorem shifted_corner (m n : ℕ) (ht : t ∈ full j) (hj : 3 ≤ 2 * count j) :
    ∃ u ∈ full j, ∃ r : Site, project m (index n j) r = 0 ∧
      corner n j t + separated n = corner n j u + point m r := by
  simp only [full, cells, Finset.mem_product, Finset.mem_range] at ht ⊢
  by_cases h : t.1 + 3 < 2 * count j
  · refine ⟨(t.1+3, t.2), ⟨h, ht.2⟩, 0, ?_, ?_⟩
    · ext i
      simp [project]
    · ext i
      fin_cases i <;> simp [corner, separated, point, width]
      ring
  · refine ⟨(t.1+3-2*count j, t.2), ⟨by dsimp; omega, ht.2⟩, wrap m n j, project_wrap _ _ _, ?_⟩
    rw [point_wrap]
    ext i
    fin_cases i <;> simp [corner, separated, length_eq, Nat.cast_sub (le_of_not_gt h), width]
    ring

theorem mem_shift {z : Space} (r : Site) :
    x + r ∈ sites m n (z + point m r) ↔ x ∈ sites m n z := by
  simp only [mem_sites, point_add, Pi.add_apply]
  refine forall_congr' fun i => ?_
  constructor <;> intro h <;> constructor <;> linarith

theorem average_shift (φ : Torus m s → ℝ) (z : Space) {r : Site}
    (hr : project m s r = 0) :
    average m s n (z + point m r) φ = average m s n z φ := by
  unfold average
  congr 1
  symm
  refine Finset.sum_bij (fun x _ => x + r) (fun _ hx => (mem_shift r).mpr hx)
    (fun _ _ _ _ h => add_right_cancel h) ?_ ?_
  · intro y hy
    exact ⟨y - r, (mem_shift r).mp (by simpa), sub_add_cancel _ _⟩
  · intro x _
    rw [project_add, hr, add_zero]

def tau (φ : Spins m n j) : Spins m n j :=
  fun i => φ (i + project m (index n j) (displacement m n))

def backward (φ : Spins m n j) : Spins m n j :=
  fun i => φ (i - project m (index n j) (displacement m n))

theorem tau_on_cell (φ : Spins m n j) (hj : 3 ≤ 2 * count j) (ht : t ∈ full j)
    (hx : x ∈ sites m n (corner n j t)) :
    tau (B φ) (project m (index n j) x) =
      average m (index n j) n (corner n j t + separated n) φ := by
  obtain ⟨u, hu, r, hr, hcorner⟩ := shifted_corner m n ht hj
  have hshift := (mem_shift (displacement m n)).mpr hx
  rw [point_displacement, hcorner] at hshift
  have hmem : x + displacement m n - r ∈ sites m n (corner n j u) :=
    (mem_shift r).mp (by simpa)
  rw [hcorner, average_shift φ _ hr, ← B_on_cell φ hu hmem]
  unfold tau
  have hproj := project_add m (index n j) (x + displacement m n - r) r
  rw [sub_add_cancel, hr, add_zero, project_add] at hproj
  rw [hproj]

def pairing (φ ψ : Spins m n j) := mesh m ^ 3 * ∑ i, φ i * ψ i

theorem adjoint_B (φ ψ : Spins m n j) : pairing φ (B ψ) = pairing (B φ) ψ := by
  unfold pairing
  rw [sum_torus (m := m) (n := n) (j := j), sum_torus (m := m) (n := n) (j := j)
    (fun i => B φ i * ψ i)]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hleft := Finset.sum_congr (s₁ := sites m n (corner n j t)) rfl fun x hx =>
    congrArg (φ (project m (index n j) x) * ·) (B_on_cell ψ ht hx)
  have hright := Finset.sum_congr (s₁ := sites m n (corner n j t)) rfl fun x hx =>
    congrArg (· * ψ (project m (index n j) x)) (B_on_cell φ ht hx)
  rw [hleft, hright, ← Finset.sum_mul, ← Finset.mul_sum]
  unfold average
  ring

theorem adjoint_tau (φ ψ : Spins m n j) : pairing φ (backward ψ) = pairing ψ (tau φ) := by
  unfold pairing
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.addRight (project m (index n j) (displacement m n)))
  intro i
  simp [backward, tau, mul_comm]

/-- Pairing after averaging both arguments and shifting the second.
This is where the number of sites in a block cancels the site volume. -/
theorem shift_pairing (φ ψ : Spins m n j) (hj : 3 ≤ 2 * count j) :
    pairing (B φ) (tau (B ψ)) =
      width n ^ 3 * ∑ t ∈ full j, average m (index n j) n (corner n j t) φ *
        average m (index n j) n (corner n j t + separated n) ψ := by
  unfold pairing
  rw [sum_torus (m := m) (n := n) (j := j), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h := Finset.sum_congr (s₁ := sites m n (corner n j t)) rfl fun x hx =>
    congrArg₂ (· * ·) (B_on_cell φ ht hx) (tau_on_cell ψ hj ht hx)
  rw [h, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, block_volume]

/-- K = B (τ + τ*) B / 2 with the two orthogonal projections displayed. -/
def K (ψ : Spins m n j) : Spins m n j :=
  fun i => (B (tau (B ψ)) i + B (backward (B ψ)) i) / 2

def I (m n j : ℕ) (z : Config (Torus m (index n j))) :=
  pairing (m := m) (n := n) (j := j) (fun i => U i z) (K (fun i => V i z))

theorem I_eq (hj : 3 ≤ 2 * count j) (z : Config (Torus m (index n j))) :
    I m n j z = separatedMark m n j z := by
  let φ : Spins m n j := fun i => U i z
  let ψ : Spins m n j := fun i => V i z
  have h : I m n j z = (pairing φ (B (tau (B ψ))) + pairing φ (B (backward (B ψ)))) / 2 := by
    change pairing φ (K ψ) = _
    unfold pairing K
    simp_rw [← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
    ring
  rw [h, adjoint_B, adjoint_B φ, adjoint_tau, shift_pairing _ _ hj, shift_pairing _ _ hj]
  change _ = width n ^ 3 / 2 * ∑ t ∈ full j,
    (average m (index n j) n (corner n j t) φ *
      average m (index n j) n (corner n j t + separated n) ψ +
    average m (index n j) n (corner n j t + separated n) φ *
      average m (index n j) n (corner n j t) ψ)
  rw [Finset.sum_add_distrib]
  simp_rw [mul_comm (average m (index n j) n _ ψ) (average m (index n j) n _ φ)]
  ring

/-- The averaging operator is a projection as well as self-adjoint. -/
theorem idempotent_B (φ : Spins m n j) : B (B φ) = B φ := by
  funext i
  have hi : i ∈ (lifts m n j).image (reduce m n j) := by rw [reduce_all]; exact Finset.mem_univ _
  obtain ⟨⟨t, x⟩, hx, rfl⟩ := Finset.mem_image.mp hi
  simp only [lifts, Finset.mem_sigma] at hx
  change B (B φ) (project m (index n j) x) = B φ (project m (index n j) x)
  rw [B_on_cell _ hx.1 hx.2, B_on_cell _ hx.1 hx.2]
  have h := Finset.sum_congr (s₁ := sites m n (corner n j t)) rfl fun y hy =>
    B_on_cell φ hx.1 hy
  let A := average m (index n j) n (corner n j t) φ
  change mesh m ^ 3 / width n ^ 3 * (∑ y ∈ sites m n (corner n j t),
    B φ (project m (index n j) y)) = A
  rw [h, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, div_mul_eq_mul_div, block_volume,
    div_self (pow_ne_zero _ (width_pos n).ne'), one_mul]

end Grid

end Ordered.TwoCopy
end
