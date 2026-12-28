-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Statements
public import Ordered.Proofs.Parity
public import Ordered.Proofs.Ordering
public import Ordered.Proofs.TwoCopyTransfer
public import Ordered.Proofs.ComparisonCylinders

/-! Section 3. The block average is lifted to the covering lattice and
periodized by summing the weights over each residue class. In this form
the right mark can be translated across the seam without special cases. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical Topology ENNReal
namespace Ordered.TwoCopy

/-- Physical side R, half the number d of blocks per direction, and
the index of the torus of side L = 2 R d. -/
def width (n : ℕ) : ℝ := 2^n
def count (j : ℕ) : ℕ := 2^j
def index (n j : ℕ) : ℕ := 2^(n+j) - 1
def length (n j : ℕ) : ℝ := side (index n j)

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem side_eq (n j : ℕ) : side (index n j) = 2^(n+j+1) := by
  rw [side, index, Nat.sub_add_cancel (by exact Nat.one_le_two_pow), pow_succ, mul_comm]

theorem length_eq (n j : ℕ) : length n j = 2 * width n * count j := by
  rw [length, side_eq, width, count]
  push_cast
  rw [pow_succ, pow_add]
  ring

/-- Support and normalization of a block test already including R⁻³. -/
structure Shape (n : ℕ) (f : Test) : Prop where
  inside : ∀ x ∈ tsupport f, ∀ i, 0 < x i ∧ x i < width n
  bounds : ∀ x, 0 ≤ f x ∧ f x ≤ (width n ^ 3)⁻¹

abbrev Cell := ℕ × ℕ × ℕ

def cells (a b : ℕ) : Finset Cell :=
  Finset.range a ×ˢ Finset.range b ×ˢ Finset.range b

/-- Oriented pairs in the full volume and in the inner half, indexed
by the first block. -/
def full (j : ℕ) := cells (2*count j) (2*count j)
def inner (j : ℕ) := cells (count j - 3) (count j)

theorem inner_subset (j : ℕ) : inner j ⊆ full j := by
  intro t ht
  simp only [inner, full, cells, Finset.mem_product, Finset.mem_range] at ht ⊢
  omega

theorem card_inner (j : ℕ) : (inner j).card = (count j - 3) * count j ^ 2 := by
  simp only [inner, cells, Finset.card_product, Finset.card_range, sq]

/-- Start the period at the lower corner of D_L. -/
def corner (n j : ℕ) (t : Cell) : Space := fun i =>
  -length n j / 4 + width n * (![t.1, t.2.1, t.2.2] i : ℕ)

def cube (n : ℕ) (z : Space) : Set Space :=
  {x | ∀ i, z i ≤ x i ∧ x i < z i + width n}

theorem finite_sites (m n : ℕ) (z : Space) :
    {x : Site | point m x ∈ cube n z}.Finite := by
  let a : Site := fun i => ⌊z i / mesh m⌋
  let b : Site := fun i => ⌈(z i + width n) / mesh m⌉
  refine (finite_Icc a b).subset fun x hx => ⟨fun i => ?_, fun i => ?_⟩
  · have h : z i / mesh m ≤ (x i : ℝ) :=
      (div_le_iff₀' (mesh_pos _)).mpr (hx i).1
    exact_mod_cast (Int.floor_le _).trans h
  · have h : (x i : ℝ) ≤ (z i + width n) / mesh m :=
      (le_div_iff₀' (mesh_pos _)).mpr (hx i).2.le
    exact_mod_cast h.trans (Int.le_ceil _)

def sites (m n : ℕ) (z : Space) : Finset Site := (finite_sites m n z).toFinset

def project (m s : ℕ) (x : Site) : Torus m s := fun i => (x i : ZMod (period m s))

/-- Coefficient of a torus spin in a weighted local smear. -/
def weights (m s n : ℕ) (g : Space → ℝ) (z : Space) (i : Torus m s) : ℝ :=
  ∑ x ∈ sites m n z, if project m s x = i then mesh m ^ 3 * g (point m x + -z) else 0

def flat (n : ℕ) : Space → ℝ := fun _ => (width n ^ 3)⁻¹

variable {m s n j : ℕ} {f : Test}

lemma Shape.weights_le (hf : Shape n f) (m s : ℕ) (z : Space) (i : Torus m s) :
    0 ≤ weights m s n f z i ∧ weights m s n f z i ≤ weights m s n (flat n) z i := by
  unfold weights
  have ha := mesh_pos m
  constructor
  · refine Finset.sum_nonneg (fun x _ => ?_)
    split
    · exact mul_nonneg (by positivity) (hf.bounds _).1
    · exact le_rfl
  · refine Finset.sum_le_sum (fun x _ => ?_)
    split
    · exact mul_le_mul_of_nonneg_left (hf.bounds _).2 (by positivity)
    · exact le_rfl

lemma Shape.weights_eq (hf : Shape n f) (z : Space) (φ : Torus m s → ℝ) :
    ∑ i, weights m s n f z i * φ i = torusField m s φ (translateTest z f) := by
  unfold weights torusField
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, tsum_eq_sum (s := sites m n z), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [mul_assoc]
    rfl
  · intro x hx
    have h0 : f (point m x + -z) = 0 := by
      by_contra h
      have ht := hf.inside _ (subset_tsupport f (show point m x + -z ∈ Function.support f from h))
      apply hx
      rw [sites, Set.Finite.mem_toFinset]
      intro i
      specialize ht i
      simp only [Pi.add_apply, Pi.neg_apply] at ht
      constructor <;> linarith
    change f (point m x + -z) * _ = 0
    rw [h0, zero_mul]

section Algebra

open Parity
variable {Λ : Type} [Fintype Λ]

/-- The two directions of the block translation, before dividing by two. -/
def sym (a b : Λ → ℝ) (i : Λ × Λ) := a i.1 * b i.2 + b i.1 * a i.2

def mark (A : Λ × Λ → ℝ) (z : Config Λ) :=
  ∑ i, A i * (U i.1 z * V i.2 z)

theorem mark_sym (a b : Λ → ℝ) (z : Config Λ) :
    mark (sym a b) z =
      (∑ i, a i * z.1 i) * (∑ i, b i * z.1 i) -
      (∑ i, a i * z.2 i) * (∑ i, b i * z.2 i) := by
  have hs : (∑ i : Λ × Λ, b i.1 * a i.2 * (U i.1 z * V i.2 z)) =
      ∑ i : Λ × Λ, b i.2 * a i.1 * (U i.2 z * V i.1 z) :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  simp only [mark, sym, add_mul, Finset.sum_add_distrib]
  rw [hs, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [U_eq, V_eq, div_mul_div_comm, Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  ring

/-- Integrability of a power of a marked sum follows from the mixed
monomial result as well. This rules out the zero convention for an
undefined integral on the lattice. -/
theorem mark_integrable (J : Λ → Λ → ℝ) (r lam : Λ → ℝ)
    (hj : ∀ i l, 0 ≤ J i l) (hl : ∀ i, 0 < lam i) (A : Λ × Λ → ℝ) (k : ℕ) :
    Integrable (fun z => mark A z ^ k) (twoCopies J r lam) := by
  simp_rw [mark, Fintype.sum_pow, Finset.prod_mul_distrib]
  exact integrable_finsetSum _ fun g _ =>
    (mixed_UV J r lam hj hl (fun i => (g i).1) (fun i => (g i).2)).1.const_mul _

end Algebra

open Parity

/-- The kernel includes both mesh volume elements. The factor R³/2
multiplies two normalized block weights. For flat weights this gives
a⁶/(2R³) per oriented pair of sites in the two marked blocks. -/
def kernel (m s n j : ℕ) (I : Finset Cell) (g : Space → ℝ)
    (i : Torus m s × Torus m s) : ℝ :=
  width n ^ 3 / 2 * ∑ t ∈ I, sym
    (weights m s n g (corner n j t))
    (weights m s n g (corner n j t + separated n)) i

theorem Shape.kernel_le (hf : Shape n f) {I : Finset Cell} (hi : I ⊆ full j)
    (i : Torus m s × Torus m s) :
    0 ≤ kernel m s n j I f i ∧
    kernel m s n j I f i ≤ kernel m s n j (full j) (flat n) i := by
  let A := fun (g : Space → ℝ) t => sym
    (weights m s n g (corner n j t))
    (weights m s n g (corner n j t + separated n)) i
  have ht (t) : 0 ≤ A f t ∧ A f t ≤ A (flat n) t := by
    have h₁ := hf.weights_le m s (corner n j t) i.1
    have h₂ := hf.weights_le m s (corner n j t) i.2
    have h₃ := hf.weights_le m s (corner n j t + separated n) i.1
    have h₄ := hf.weights_le m s (corner n j t + separated n) i.2
    exact ⟨add_nonneg (mul_nonneg h₁.1 h₄.1) (mul_nonneg h₃.1 h₂.1),
      add_le_add (mul_le_mul h₁.2 h₄.2 h₄.1 (h₁.1.trans h₁.2))
        (mul_le_mul h₃.2 h₂.2 h₂.1 (h₃.1.trans h₃.2))⟩
  have hR := width_pos n
  have hc : 0 ≤ width n ^ 3 / 2 := by positivity
  exact ⟨mul_nonneg hc (Finset.sum_nonneg fun t _ => (ht t).1),
    mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum (s := I) fun t _ => (ht t).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hi fun t _ _ => (ht t).1.trans (ht t).2)) hc⟩

/-- One summand in a single field and its scaled sum. -/
def term (n j : ℕ) (f : Test) (t : Cell) (X : Field) :=
  X (translateTest (corner n j t) f) *
    X (translateTest (corner n j t + separated n) f)

def total (n j : ℕ) (I : Finset Cell) (f : Test) (X : Field) :=
  width n ^ 3 / 2 * ∑ t ∈ I, term n j f t X

theorem statistic_total (n j : ℕ) (I : Finset Cell) (f : Test) :
    Statistic (total n j I f) := by
  constructor
  · unfold total term
    fun_prop
  · intro X Y hx hy h
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun t _ =>
      (Comparison.tendsto_smear hx hy h _).mul (Comparison.tendsto_smear hx hy h _))

/-- T2 on each lattice configuration, including every normalization. -/
theorem Shape.t2 (hf : Shape n f) (j : ℕ) (I : Finset Cell)
    (z : Config (Torus m s)) :
    mark (kernel m s n j I f) z = total n j I f (torusField m s z.1) -
      total n j I f (torusField m s z.2) := by
  unfold mark kernel total
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (mark_sym _ _ z).trans (by simp only [hf.weights_eq, term])

variable {p : Parameters}

theorem periodic_eq (h0 : p.field = 0) (m s : ℕ) :
    (periodic p m s).toMeasure.prod (periodic p m s).toMeasure =
    twoCopies (interaction m (adj (R := ZMod (period m s))))
      (fun _ => diagonal p m) (fun _ => p.coupling * mesh m ^ 3) := by
  unfold periodic law
  simp only [h0, mul_zero, add_zero]
  rfl

theorem periodic_mark (h0 : p.field = 0) (k : ℕ)
    {A B : Torus m s × Torus m s → ℝ} (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, A i ≤ B i) :
    let μ := (periodic p m s).toMeasure.prod (periodic p m s).toMeasure
    Integrable (fun z => mark A z ^ k) μ ∧
      (∫ z, mark A z ^ k ∂μ) ≤ ∫ z, mark B z ^ k ∂μ := by
  dsimp only
  rw [periodic_eq h0]
  have hj : ∀ i l : Torus m s, 0 ≤ interaction m adj i l := by
    intro i l
    unfold interaction
    split
    · exact (mesh_pos m).le
    · exact le_rfl
  have hl : ∀ _ : Torus m s, 0 < p.coupling * mesh m ^ 3 :=
    fun _ => mul_pos p.positive (pow_pos (mesh_pos m) _)
  exact ⟨mark_integrable _ _ _ hj hl A k, localization _ _ _ hj hl k A B ha hb⟩

/-- The T1 moment on the *whole* torus with flat averages and independent
periodic fields. In particular it has no dependence on the test profile. -/
def fullMoment (p : Parameters) (m n j k : ℕ) :=
  let s := index n j
  ∫ z, mark (kernel m s n j (full j) (flat n)) z ^ k
    ∂(periodic p m s).toMeasure.prod (periodic p m s).toMeasure

theorem Shape.localized (hf : Shape n f) (h0 : p.field = 0)
    {I : Finset Cell} (hi : I ⊆ full j) {k : ℕ} (he : Even k) (m : ℕ) :
    let S := torusState p m (index n j)
    moment S S (total n j I f) k ≤ ENNReal.ofReal (fullMoment p m n j k) := by
  let s := index n j
  have h := hf.kernel_le (m := m) (s := s) hi
  obtain ⟨hint, hle⟩ := periodic_mark h0 k (fun i => (h i).1) (fun i => (h i).2)
  have hmeas := (statistic_total n j I f).meas
  have ht := measurable_torusField m s
  dsimp only [moment, torusState]
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_prod_map _ _ ht ht,
    lintegral_map (by fun_prop) (ht.prodMap ht)]
  simp only [Prod.map_fst, Prod.map_snd, ← hf.t2]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => he.pow_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

end Ordered.TwoCopy
end
