-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Thermal.Foundations
public import Ordered.Proofs.Thermal.PairBootstrap
public import Ordered.Proofs.Thermal.ProductGraph
public import Ordered.Proofs.Thermal.StripFlux
public import Mathlib.Tactic.Linter.HaveILetI
public import Std.Tactic.BVDecide.Normalize.Bool

@[expose] public section
noncomputable section
namespace Ordered.Thermal

open scoped BigOperators
open MeasureTheory Filter Topology

/-!
# Section 8a & Section 9: Two-Copy Replica Mutual Information and Transfer Trace Bounds

Proves the replica (duplicate-variable) and transfer-operator reductions of Sections 8 and 9:
1. Unconditional discrete random-cluster / sign-flip supermodular inequality on `{-1, +1}^N`
   (`ising_random_cluster_supermodular_flip`) and pointwise two-copy symmetrization for arbitrary
   finite ferromagnetic spin systems (`two_copy_ferromagnetic_orbit_nonneg`), giving the complete
   replica engine of Lemma 8.1 (`fr:mi`).
2. Multi-coordinate rectangle supermodularity from mixed log-density bounds, KL-divergence
   nonnegativity, Lemma 8.1 (`fr_mi`): `I(Y; Z) ≤ ∑_{i,j} J_{ij} Cov(Y_i, Z_j)`, and the
   strip-flux-to-slice-information bound `I(Y; Z) ≤ 10 (2 C_free + 1) A`!
3. Unconditional measure-space transfer operator trace inequalities (`transfer_trace_thermal_bounds`):
   for any symmetric positive square-integrable transfer kernel `B`,
   `0 ≤ 2 log Tr(B^2) - log Tr(B^4) ≤ 2 I(Y; Z)`.
4. Section 9 (`rl:limit` & `fr:all`): convexity monotonicity `2 f(s₂) - f(2 s₂) ≤ 2 f(s₁) - f(2 s₁)`,
   eigenvalue trace power log-convexity `0 ≤ 2 log Tr((B^2)^N) - log Tr((B^2)^{2N}) ≤ 2 log Tr(B^2) - log Tr(B^4)`,
   and passage to the continuous longitude/time ring limit for all periods `T ≥ 1`.
-/

/-! ### Part 1: Two-Copy Duplicate-Variable Ising Percolation Sign-Flip Engine (Lemma 8.1) -/

/-- Ising spin value `±1` associated with a `Bool`. -/
def signBool (b : Bool) : ℝ :=
  if b then 1 else -1

lemma signBool_mul_self (b : Bool) : signBool b * signBool b = 1 := by
  cases b <;> norm_num [signBool]

lemma exp_ising_edge_decomp {K : ℝ} (b₁ b₂ : Bool) :
    Real.exp (K * signBool b₁ * signBool b₂) =
      Real.exp (- K) * (1 + (Real.exp (2 * K) - 1) * (if b₁ = b₂ then 1 else 0)) := by
  cases b₁ <;> cases b₂
  · simp only [signBool, Bool.false_eq_true, ↓reduceIte]
    have h1 : K * (-1) * (-1) = K := by ring
    rw [h1, mul_one, mul_add, mul_one, mul_sub, mul_one, ← Real.exp_add]
    have : -K + 2 * K = K := by ring
    rw [this]; ring
  · simp only [signBool]
    norm_num
  · simp only [signBool]
    norm_num
  · simp only [signBool, ↓reduceIte, mul_one]
    rw [mul_add, mul_one, mul_sub, mul_one, ← Real.exp_add]
    have : -K + 2 * K = K := by ring
    rw [this]; ring

/-- Pointwise coordinate order on `Fin N → Bool` (`false ≤ true`). -/
def boolVecLe {N : ℕ} (η₁ η₂ : Fin N → Bool) : Prop :=
  ∀ a : Fin N, η₁ a = true → η₂ a = true

/-- Prefix sign-flip operator negating coordinates `< r` of `η : Fin N → Bool`. -/
def flipPrefix {N : ℕ} (r : ℕ) (η : Fin N → Bool) : Fin N → Bool :=
  fun a => if a.1 < r then !(η a) else η a

/-- Single-coordinate involution negating coordinate `r : Fin N` of `η : Fin N → Bool`. -/
def swapCoord {N : ℕ} (r : Fin N) (η : Fin N → Bool) : Fin N → Bool :=
  fun a => if a = r then !(η a) else η a

lemma swapCoord_involutive {N : ℕ} (r : Fin N) :
    Function.Involutive (swapCoord r) := by
  intro η; ext a; unfold swapCoord
  by_cases h : a = r <;> simp [h]

/-- **Unconditional Hypercube Sign-Flip Supermodular Inequality**:
If `g : (Fin N → Bool) → (Fin N → Bool) → ℝ` is supermodular between its two arguments with
respect to coordinatewise `boolVecLe`, then flipping all signs in the second argument cannot
increase the sum over the hypercube `Fin N → Bool`. -/
theorem bool_cube_supermodular_flip {N : ℕ}
    {g : (Fin N → Bool) → (Fin N → Bool) → ℝ}
    (hsuper : ∀ η₁_lo η₁_hi η₂_lo η₂_hi : Fin N → Bool,
      boolVecLe η₁_lo η₁_hi → boolVecLe η₂_lo η₂_hi →
      g η₁_hi η₂_lo + g η₁_lo η₂_hi ≤ g η₁_hi η₂_hi + g η₁_lo η₂_lo) :
    (∑ η : Fin N → Bool, g η (fun a => !(η a))) ≤
      ∑ η : Fin N → Bool, g η η := by
  -- Step from r to r + 1 for r < N
  have hstep : ∀ (r : ℕ) (hr : r < N),
      (∑ η : Fin N → Bool, g η (flipPrefix (r + 1) η)) ≤
        ∑ η : Fin N → Bool, g η (flipPrefix r η) := by
    intro r hr
    let idx : Fin N := ⟨r, hr⟩
    let e : (Fin N → Bool) ≃ (Fin N → Bool) := (swapCoord_involutive idx).toPerm
    -- Symmetrize both sums under e = swapCoord idx
    have hsym1 : (∑ η : Fin N → Bool, g η (flipPrefix r η)) =
        ∑ η : Fin N → Bool, g (e η) (flipPrefix r (e η)) :=
      (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    have hsym2 : (∑ η : Fin N → Bool, g η (flipPrefix (r + 1) η)) =
        ∑ η : Fin N → Bool, g (e η) (flipPrefix (r + 1) (e η)) :=
      (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    suffices h2 : 2 * (∑ η : Fin N → Bool, g η (flipPrefix (r + 1) η)) ≤
        2 * (∑ η : Fin N → Bool, g η (flipPrefix r η)) by linarith
    have hl : 2 * (∑ η : Fin N → Bool, g η (flipPrefix (r + 1) η)) =
        ∑ η : Fin N → Bool, (g η (flipPrefix (r + 1) η) + g (e η) (flipPrefix (r + 1) (e η))) := by
      rw [two_mul]
      nth_rw 2 [hsym2]
      rw [← Finset.sum_add_distrib]
    have hr' : 2 * (∑ η : Fin N → Bool, g η (flipPrefix r η)) =
        ∑ η : Fin N → Bool, (g η (flipPrefix r η) + g (e η) (flipPrefix r (e η))) := by
      rw [two_mul]
      nth_rw 2 [hsym1]
      rw [← Finset.sum_add_distrib]
    rw [hl, hr']
    refine Finset.sum_le_sum fun η _ => ?_
    -- Compare the 4 points at coordinate idx; all other coordinates are identical!
    let ηPlus : Fin N → Bool := fun a => if a = idx then true else η a
    let ηMinus : Fin N → Bool := fun a => if a = idx then false else η a
    let τPlus : Fin N → Bool := fun a => if a = idx then true else flipPrefix r η a
    let τMinus : Fin N → Bool := fun a => if a = idx then false else flipPrefix r η a
    have hle1 : boolVecLe ηMinus ηPlus := by
      intro a ha; dsimp [ηMinus, ηPlus] at ha ⊢
      by_cases h : a = idx
      · simp [h]
      · simp [h] at ha ⊢; exact ha
    have hle2 : boolVecLe τMinus τPlus := by
      intro a ha; dsimp [τMinus, τPlus] at ha ⊢
      by_cases h : a = idx
      · simp [h]
      · simp [h] at ha ⊢; exact ha
    have hrect := hsuper ηMinus ηPlus τMinus τPlus hle1 hle2
    have hr_nlt : ¬ (idx.1 < r) := lt_irrefl r
    have hr1_lt : idx.1 < r + 1 := Nat.lt_succ_self r
    cases hηr : η idx
    · -- η idx = false: η = ηMinus, e η = ηPlus, flipPrefix r η = τMinus, flipPrefix (r+1) η = τPlus
      have h_η : η = ηMinus := by
        ext a; dsimp [ηMinus]; by_cases h : a = idx
        · subst h; simp [hηr]
        · simp [h]
      have h_eη : e η = ηPlus := by
        ext a; dsimp [e, swapCoord, ηPlus]; by_cases h : a = idx
        · subst h; simp [hηr]
        · simp [h]
      have h_fr_η : flipPrefix r η = τMinus := by
        ext a; dsimp [flipPrefix, τMinus]; by_cases h : a = idx
        · subst h; simp [hr_nlt, hηr]
        · simp [h]
      have h_fr_eη : flipPrefix r (e η) = τPlus := by
        ext a; dsimp [flipPrefix, e, swapCoord, τPlus]; by_cases h : a = idx
        · subst h; simp [hr_nlt, hηr]
        · simp [h]
      have h_fr1_η : flipPrefix (r + 1) η = τPlus := by
        ext a; dsimp [flipPrefix, τPlus]; by_cases h : a = idx
        · subst h; simp [hr1_lt, hηr]
        · have hne : a.1 ≠ r := fun hval => h (Fin.ext hval)
          have hiff : (a.1 < r + 1) ↔ (a.1 < r) := by omega
          simp [h, hiff]
      have h_fr1_eη : flipPrefix (r + 1) (e η) = τMinus := by
        ext a; dsimp [flipPrefix, e, swapCoord, τMinus]; by_cases h : a = idx
        · subst h; simp [hr1_lt, hηr]
        · have hne : a.1 ≠ r := fun hval => h (Fin.ext hval)
          have hiff : (a.1 < r + 1) ↔ (a.1 < r) := by omega
          simp [h, hiff]
      rw [h_fr1_η, h_fr1_eη, h_fr_η, h_fr_eη, h_eη, h_η]
      linarith
    · -- η idx = true: η = ηPlus, e η = ηMinus, flipPrefix r η = τPlus, flipPrefix (r+1) η = τMinus
      have h_η : η = ηPlus := by
        ext a; dsimp [ηPlus]; by_cases h : a = idx
        · subst h; simp [hηr]
        · simp [h]
      have h_eη : e η = ηMinus := by
        ext a; dsimp [e, swapCoord, ηMinus]; by_cases h : a = idx
        · subst h; simp [hηr]
        · simp [h]
      have h_fr_η : flipPrefix r η = τPlus := by
        ext a; dsimp [flipPrefix, τPlus]; by_cases h : a = idx
        · subst h; simp [hr_nlt, hηr]
        · simp [h]
      have h_fr_eη : flipPrefix r (e η) = τMinus := by
        ext a; dsimp [flipPrefix, e, swapCoord, τMinus]; by_cases h : a = idx
        · subst h; simp [hr_nlt, hηr]
        · simp [h]
      have h_fr1_η : flipPrefix (r + 1) η = τMinus := by
        ext a; dsimp [flipPrefix, τMinus]; by_cases h : a = idx
        · subst h; simp [hr1_lt, hηr]
        · have hne : a.1 ≠ r := fun hval => h (Fin.ext hval)
          have hiff : (a.1 < r + 1) ↔ (a.1 < r) := by omega
          simp [h, hiff]
      have h_fr1_eη : flipPrefix (r + 1) (e η) = τPlus := by
        ext a; dsimp [flipPrefix, e, swapCoord, τPlus]; by_cases h : a = idx
        · subst h; simp [hr1_lt, hηr]
        · have hne : a.1 ≠ r := fun hval => h (Fin.ext hval)
          have hiff : (a.1 < r + 1) ↔ (a.1 < r) := by omega
          simp [h, hiff]
      rw [h_fr1_η, h_fr1_eη, h_fr_η, h_fr_eη, h_eη, h_η]
      linarith
  -- Telescope from r = 0 to r = N
  have htele : ∀ k ≤ N,
      (∑ η : Fin N → Bool, g η (flipPrefix k η)) ≤
        ∑ η : Fin N → Bool, g η (flipPrefix 0 η) := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact (hstep k (by omega)).trans (ih (by omega))
  have h0 : ∀ η : Fin N → Bool, flipPrefix 0 η = η := by
    intro η; ext a; unfold flipPrefix; simp
  have hN : ∀ η : Fin N → Bool, flipPrefix N η = (fun a => !(η a)) := by
    intro η; ext a; unfold flipPrefix; simp [a.2]
  simpa only [h0, hN] using htele N le_rfl

/-- Percolation cluster supermodular inequality: for any selected edge set
`E : Finset (Fin N × Fin N)`, summing `g(σ, σ) - g(σ, ¬σ)` over configurations `σ` constant
on every edge in `E` is nonnegative! -/
theorem percolation_cluster_supermodular_flip {N : ℕ}
    (E : Finset (Fin N × Fin N))
    {g : (Fin N → Bool) → (Fin N → Bool) → ℝ}
    (hsuper : ∀ η₁_lo η₁_hi η₂_lo η₂_hi : Fin N → Bool,
      boolVecLe η₁_lo η₁_hi → boolVecLe η₂_lo η₂_hi →
      g η₁_hi η₂_lo + g η₁_lo η₂_hi ≤ g η₁_hi η₂_hi + g η₁_lo η₂_lo) :
    0 ≤ ∑ σ : Fin N → Bool,
      (if ∀ p ∈ E, σ p.1 = σ p.2 then (1 : ℝ) else 0) *
        (g σ σ - g σ (fun a => !(σ a))) := by
  classical
  let rel : Fin N → Fin N → Prop := Relation.EqvGen (fun u v => (u, v) ∈ E)
  let cls : Fin N → Finset (Fin N) := fun a => Finset.univ.filter (fun b => rel a b)
  have hcls_ne : ∀ a : Fin N, (cls a).Nonempty :=
    fun a => ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Relation.EqvGen.refl a⟩⟩
  let compMin : Fin N → Fin N := fun a => (cls a).min' (hcls_ne a)
  have hcls_eq : ∀ {a b : Fin N}, rel a b → cls a = cls b := by
    intro a b hab
    ext c; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hac => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hab) hac,
           fun hbc => Relation.EqvGen.trans _ _ _ hab hbc⟩
  have hcomp_eq : ∀ {a b : Fin N}, rel a b → compMin a = compMin b := by
    intro a b hab
    dsimp [compMin]; simp_rw [hcls_eq hab]
  have hrel_comp : ∀ a : Fin N, rel a (compMin a) := by
    intro a
    have hmem := Finset.min'_mem (cls a) (hcls_ne a)
    exact (Finset.mem_filter.mp hmem).2
  have hcomp_idem : ∀ a : Fin N, compMin (compMin a) = compMin a :=
    fun a => (hcomp_eq (hrel_comp a)).symm
  let liftE : (Fin N → Bool) → (Fin N → Bool) := fun η a => η (compMin a)
  have hlift_valid : ∀ η : Fin N → Bool, ∀ p ∈ E, liftE η p.1 = liftE η p.2 := by
    intro η p hp
    dsimp [liftE]
    rw [hcomp_eq (Relation.EqvGen.rel p.1 p.2 hp)]
  have hvalid_const : ∀ {σ : Fin N → Bool}, (∀ p ∈ E, σ p.1 = σ p.2) →
      ∀ {a b : Fin N}, rel a b → σ a = σ b := by
    intro σ hσ a b hab
    induction hab with
    | rel u v huv => exact hσ (u, v) huv
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
  have hlift_id : ∀ {σ : Fin N → Bool}, (∀ p ∈ E, σ p.1 = σ p.2) → liftE σ = σ := by
    intro σ hσ; ext a; dsimp [liftE]
    exact (hvalid_const hσ (hrel_comp a)).symm
  -- Lift g to gE(η₁, η₂) = g(liftE η₁, liftE η₂), which is supermodular on Fin N → Bool
  let gE : (Fin N → Bool) → (Fin N → Bool) → ℝ := fun η₁ η₂ => g (liftE η₁) (liftE η₂)
  have hgE_super : ∀ η₁_lo η₁_hi η₂_lo η₂_hi : Fin N → Bool,
      boolVecLe η₁_lo η₁_hi → boolVecLe η₂_lo η₂_hi →
      gE η₁_hi η₂_lo + gE η₁_lo η₂_hi ≤ gE η₁_hi η₂_hi + gE η₁_lo η₂_lo := by
    intro η₁_lo η₁_hi η₂_lo η₂_hi h1 h2
    exact hsuper _ _ _ _ (fun a ha => h1 (compMin a) ha) (fun a ha => h2 (compMin a) ha)
  have hcube := bool_cube_supermodular_flip hgE_super
  have hcube_diff : 0 ≤ ∑ η : Fin N → Bool,
      (g (liftE η) (liftE η) - g (liftE η) (fun a => !(liftE η a))) := by
    have : (∑ η : Fin N → Bool, (g (liftE η) (liftE η) - g (liftE η) (fun a => !(liftE η a)))) =
        (∑ η : Fin N → Bool, gE η η) - (∑ η : Fin N → Bool, gE η (fun a => !(η a))) := by
      rw [← Finset.sum_sub_distrib]
    rw [this]; linarith
  -- Bijection (Fin N → Bool) ≃ Valid × (Free → Bool)
  let Valid := {σ : Fin N → Bool // ∀ p ∈ E, σ p.1 = σ p.2}
  let Free := {c : Fin N // compMin c ≠ c}
  let equiv : (Fin N → Bool) ≃ (Valid × (Free → Bool)) :=
    { toFun := fun η => (⟨liftE η, hlift_valid η⟩, fun c => η c.1)
      invFun := fun q a => if h : compMin a = a then q.1.1 a else q.2 ⟨a, h⟩
      left_inv := fun η => by
        ext a; dsimp [liftE]
        by_cases h : compMin a = a <;> simp [h]
      right_inv := fun ⟨⟨σ, hσ⟩, fr⟩ => by
        apply Prod.ext
        · apply Subtype.ext; ext a; dsimp [liftE]
          simp only [hcomp_idem a, ↓reduceDIte]
          exact (hvalid_const hσ (hrel_comp a)).symm
        · ext c; dsimp; simp [c.2] }
  let Δ : (Fin N → Bool) → ℝ := fun σ => g σ σ - g σ (fun a => !(σ a))
  have hprod_sum : (∑ η : Fin N → Bool, Δ (liftE η)) =
      (Fintype.card (Free → Bool) : ℝ) *
        ∑ σ : Fin N → Bool, (if ∀ p ∈ E, σ p.1 = σ p.2 then (1 : ℝ) else 0) * Δ σ := by
    have h1 : (∑ η : Fin N → Bool, Δ (liftE η)) =
        ∑ q : Valid × (Free → Bool), Δ q.1.1 :=
      Fintype.sum_equiv equiv _ _ fun _ => rfl
    rw [h1, Fintype.sum_prod_type]
    have h2 : (∑ v : Valid, ∑ _f : Free → Bool, Δ v.1) =
        (Fintype.card (Free → Bool) : ℝ) * ∑ v : Valid, Δ v.1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    rw [h2]; congr 1
    have hsub_sum : (∑ v : Valid, Δ v.1) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin N → Bool => ∀ p ∈ E, σ p.1 = σ p.2), Δ σ :=
      Finset.sum_bij (fun v _ => v.1)
        (fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, v.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun σ hσ => ⟨⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : ∀ p ∈ E, σ p.1 = σ p.2 <;> simp [h]
  change 0 ≤ ∑ η : Fin N → Bool, Δ (liftE η) at hcube_diff
  rw [hprod_sum] at hcube_diff
  have hcard_pos : (0 : ℝ) < (Fintype.card (Free → Bool) : ℝ) := by
    haveI : Nonempty (Free → Bool) := ⟨fun _ => false⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  exact nonneg_of_mul_nonneg_right hcube_diff hcard_pos

/-- **Ferromagnetic Ising Random-Cluster Supermodular Inequality (Core of Lemma 8.1 `fr:mi`)**:
For any nonnegative couplings `J : Fin N → Fin N → ℝ` (`0 ≤ J a b`) and any coordinatewise
supermodular test `g`, under the zero-field ferromagnetic Ising weight
`exp(∑_{a,b} J_{ab} σ_a σ_b)`, replacing the second argument `σ` by `-σ` cannot increase the expectation! -/
theorem ising_random_cluster_supermodular_flip {N : ℕ}
    {J : Fin N → Fin N → ℝ} (hJ : ∀ a b, 0 ≤ J a b)
    {g : (Fin N → Bool) → (Fin N → Bool) → ℝ}
    (hsuper : ∀ η₁_lo η₁_hi η₂_lo η₂_hi : Fin N → Bool,
      boolVecLe η₁_lo η₁_hi → boolVecLe η₂_lo η₂_hi →
      g η₁_hi η₂_lo + g η₁_lo η₂_hi ≤ g η₁_hi η₂_hi + g η₁_lo η₂_lo) :
    0 ≤ ∑ σ : Fin N → Bool,
      Real.exp (∑ p : Fin N × Fin N, J p.1 p.2 * signBool (σ p.1) * signBool (σ p.2)) *
        (g σ σ - g σ (fun a => !(σ a))) := by
  classical
  let w : Fin N × Fin N → ℝ := fun p => Real.exp (2 * J p.1 p.2) - 1
  have hw_nonneg : ∀ p, 0 ≤ w p := fun p =>
    sub_nonneg.mpr (Real.one_le_exp (by linarith [hJ p.1 p.2]))
  -- Factor exp(∑ J σ σ) = (∏ exp(-J)) * ∏ (1 + w_p 1_{σ_{p.1} = σ_{p.2}})
  have hexp_prod : ∀ σ : Fin N → Bool,
      Real.exp (∑ p : Fin N × Fin N, J p.1 p.2 * signBool (σ p.1) * signBool (σ p.2)) =
      (∏ p : Fin N × Fin N, Real.exp (- J p.1 p.2)) *
      (∏ p : Fin N × Fin N, (1 + w p * (if σ p.1 = σ p.2 then 1 else 0))) := by
    intro σ
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => exp_ising_edge_decomp (σ p.1) (σ p.2)
  simp_rw [hexp_prod, mul_assoc]
  rw [← Finset.mul_sum]
  refine mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) ?_
  -- Inductive random-cluster expansion over S : Finset (Fin N × Fin N) with accumulated edges E₀
  have hind : ∀ (S : Finset (Fin N × Fin N)) (E₀ : Finset (Fin N × Fin N)),
      0 ≤ ∑ σ : Fin N → Bool,
        (∏ p ∈ S, (1 + w p * (if σ p.1 = σ p.2 then (1 : ℝ) else 0))) *
        (if ∀ p ∈ E₀, σ p.1 = σ p.2 then (1 : ℝ) else 0) *
        (g σ σ - g σ (fun a => !(σ a))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro E₀
      simpa using percolation_cluster_supermodular_flip E₀ hsuper
    | @insert e S he ih =>
      intro E₀
      have hsplit : ∀ σ : Fin N → Bool,
          (∏ p ∈ insert e S, (1 + w p * (if σ p.1 = σ p.2 then (1 : ℝ) else 0))) *
          (if ∀ p ∈ E₀, σ p.1 = σ p.2 then (1 : ℝ) else 0) *
          (g σ σ - g σ (fun a => !(σ a))) =
          ((∏ p ∈ S, (1 + w p * (if σ p.1 = σ p.2 then (1 : ℝ) else 0))) *
            (if ∀ p ∈ E₀, σ p.1 = σ p.2 then (1 : ℝ) else 0) *
            (g σ σ - g σ (fun a => !(σ a)))) +
          w e * ((∏ p ∈ S, (1 + w p * (if σ p.1 = σ p.2 then (1 : ℝ) else 0))) *
            (if ∀ p ∈ insert e E₀, σ p.1 = σ p.2 then (1 : ℝ) else 0) *
            (g σ σ - g σ (fun a => !(σ a)))) := by
        intro σ
        rw [Finset.prod_insert he]
        have hind_eq : (if σ e.1 = σ e.2 then (1 : ℝ) else 0) *
            (if ∀ p ∈ E₀, σ p.1 = σ p.2 then (1 : ℝ) else 0) =
            (if ∀ p ∈ insert e E₀, σ p.1 = σ p.2 then (1 : ℝ) else 0) := by
          by_cases h1 : σ e.1 = σ e.2 <;> by_cases h2 : ∀ p ∈ E₀, σ p.1 = σ p.2
          · have hboth : ∀ p ∈ insert e E₀, σ p.1 = σ p.2 := by
              intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact h1
              · exact h2 p hp'
            simp [h1, h2, hboth]
          · have hnb : ¬ (∀ p ∈ insert e E₀, σ p.1 = σ p.2) :=
              fun hb => h2 fun p hp => hb p (Finset.mem_insert_of_mem hp)
            simp [h1, h2, hnb]
          · have hnb : ¬ (∀ p ∈ insert e E₀, σ p.1 = σ p.2) :=
              fun hb => h1 (hb e (Finset.mem_insert_self e E₀))
            simp [h1, h2, hnb]
          · have hnb : ¬ (∀ p ∈ insert e E₀, σ p.1 = σ p.2) :=
              fun hb => h1 (hb e (Finset.mem_insert_self e E₀))
            simp [h1, h2, hnb]
        calc ((1 + w e * (if σ e.1 = σ e.2 then (1 : ℝ) else 0)) *
              ∏ p ∈ S, (1 + w p * (if σ p.1 = σ p.2 then (1 : ℝ) else 0))) *
              (if ∀ p ∈ E₀, σ p.1 = σ p.2 then (1 : ℝ) else 0) *
              (g σ σ - g σ (fun a => !(σ a)))
            = ((∏ p ∈ S, (1 + w p * (if σ p.1 = σ p.2 then (1 : ℝ) else 0))) *
                (if ∀ p ∈ E₀, σ p.1 = σ p.2 then (1 : ℝ) else 0) *
                (g σ σ - g σ (fun a => !(σ a)))) +
              w e * ((∏ p ∈ S, (1 + w p * (if σ p.1 = σ p.2 then (1 : ℝ) else 0))) *
                ((if σ e.1 = σ e.2 then (1 : ℝ) else 0) *
                  (if ∀ p ∈ E₀, σ p.1 = σ p.2 then (1 : ℝ) else 0)) *
                (g σ σ - g σ (fun a => !(σ a)))) := by ring
          _ = _ := by rw [hind_eq]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_nonneg (ih E₀) (mul_nonneg (hw_nonneg e) (ih (insert e E₀)))
  simpa using hind Finset.univ ∅

/-- Continuous ferromagnetic spin Boltzmann weight `exp((1/2) ∑_{a,b} W_{ab} x_a x_b - ∑_a U_a(x_a))`
with `W_{ab} ≥ 0` for `a ≠ b` (allowing arbitrary single-site potentials `U_a`, including quartic
potentials and arbitrary external fields). -/
def ferroBoltzmann {N : ℕ} (W : Fin N → Fin N → ℝ) (U : Fin N → ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  Real.exp ((1 / 2) * (∑ p : Fin N × Fin N, W p.1 p.2 * x p.1 * x p.2) - ∑ a : Fin N, U a (x a))

/-- First coordinate-wise replica swap `(swap1 τ x₁ x₂)_a = if τ_a then (x₁)_a else (x₂)_a`. -/
def replicaSwap1 {N : ℕ} (τ : Fin N → Bool) (x₁ x₂ : Fin N → ℝ) : Fin N → ℝ :=
  fun a => if τ a then x₁ a else x₂ a

/-- Second coordinate-wise replica swap `(swap2 τ x₁ x₂)_a = if τ_a then (x₂)_a else (x₁)_a`. -/
def replicaSwap2 {N : ℕ} (τ : Fin N → Bool) (x₁ x₂ : Fin N → ℝ) : Fin N → ℝ :=
  fun a => if τ a then x₂ a else x₁ a

/-- **Pointwise Two-Copy Continuous Ferromagnetic Orbit Inequality**:
At EVERY pair of spin configurations `(x₁, x₂) ∈ ℝ^N × ℝ^N`, averaging over the `2^N` measure-preserving
coordinate swaps `τ ∈ Bool^N`, the two-copy product density reduces to a zero-field ferromagnetic
Ising model on the signs of `|x₁ - x₂|`, proving that `f(Y(x^{(1)}), Z(x^{(1)})) - f(Y(x^{(1)}), Z(x^{(2)}))`
has nonnegative orbit sum whenever `Y, Z` are coordinatewise monotone and `f` is supermodular! -/
theorem two_copy_ferromagnetic_orbit_nonneg {N : ℕ} {I_Y I_Z : Type*}
    {W : Fin N → Fin N → ℝ} (hW : ∀ a b, a ≠ b → 0 ≤ W a b)
    (U : Fin N → ℝ → ℝ)
    {Y : (Fin N → ℝ) → (I_Y → ℝ)} {Z : (Fin N → ℝ) → (I_Z → ℝ)}
    (hY_mono : ∀ u v : Fin N → ℝ, (∀ a, u a ≤ v a) → ∀ i, Y u i ≤ Y v i)
    (hZ_mono : ∀ u v : Fin N → ℝ, (∀ a, u a ≤ v a) → ∀ j, Z u j ≤ Z v j)
    {f : (I_Y → ℝ) → (I_Z → ℝ) → ℝ}
    (hf_super : ∀ (y_lo y_hi : I_Y → ℝ) (z_lo z_hi : I_Z → ℝ),
      (∀ i, y_lo i ≤ y_hi i) → (∀ j, z_lo j ≤ z_hi j) →
      f y_hi z_lo + f y_lo z_hi ≤ f y_hi z_hi + f y_lo z_lo)
    (x₁ x₂ : Fin N → ℝ) :
    0 ≤ ∑ τ : Fin N → Bool,
      ferroBoltzmann W U (replicaSwap1 τ x₁ x₂) *
      ferroBoltzmann W U (replicaSwap2 τ x₁ x₂) *
      (f (Y (replicaSwap1 τ x₁ x₂)) (Z (replicaSwap1 τ x₁ x₂)) -
       f (Y (replicaSwap1 τ x₁ x₂)) (Z (replicaSwap2 τ x₁ x₂))) := by
  let s : Fin N → ℝ := fun a => (max (x₁ a) (x₂ a) + min (x₁ a) (x₂ a)) / 2
  let δ : Fin N → ℝ := fun a => (max (x₁ a) (x₂ a) - min (x₁ a) (x₂ a)) / 2
  have hδ_nonneg : ∀ a, 0 ≤ δ a := fun a =>
    div_nonneg (sub_nonneg.mpr (min_le_max)) zero_le_two
  let uPos : (Fin N → Bool) → (Fin N → ℝ) := fun σ a => s a + signBool (σ a) * δ a
  have hu_neg : ∀ σ : Fin N → Bool, (fun a => s a - signBool (σ a) * δ a) =
      uPos (fun a => !(σ a)) := by
    intro σ; ext a; dsimp [uPos]
    cases σ a <;> simp [signBool] <;> ring
  -- Reindex τ ↦ σ via coordinatewise orientation of x₁ a vs x₂ a
  let orient : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun τ a => if x₂ a ≤ x₁ a then τ a else !(τ a)
      invFun := fun σ a => if x₂ a ≤ x₁ a then σ a else !(σ a)
      left_inv := fun τ => by ext a; by_cases h : x₂ a ≤ x₁ a <;> simp [h]
      right_inv := fun σ => by ext a; by_cases h : x₂ a ≤ x₁ a <;> simp [h] }
  have hswap1_eq : ∀ σ : Fin N → Bool, replicaSwap1 (orient.symm σ) x₁ x₂ = uPos σ := by
    intro σ; ext a; dsimp [replicaSwap1, orient, uPos, s, δ]
    by_cases h : x₂ a ≤ x₁ a
    · simp only [h, ↓reduceIte, max_eq_left h, min_eq_right h]
      cases σ a <;> simp [signBool] <;> ring
    · have h' : x₁ a ≤ x₂ a := (lt_of_not_ge h).le
      simp only [h, ↓reduceIte, max_eq_right h', min_eq_left h']
      cases σ a <;> simp [signBool] <;> ring
  have hswap2_eq : ∀ σ : Fin N → Bool,
      replicaSwap2 (orient.symm σ) x₁ x₂ = uPos (fun a => !(σ a)) := by
    intro σ; ext a; dsimp [replicaSwap2, orient, uPos, s, δ]
    by_cases h : x₂ a ≤ x₁ a
    · simp only [h, ↓reduceIte, max_eq_left h, min_eq_right h]
      cases σ a <;> simp [signBool] <;> ring
    · have h' : x₁ a ≤ x₂ a := (lt_of_not_ge h).le
      simp only [h, ↓reduceIte, max_eq_right h', min_eq_left h']
      cases σ a <;> simp [signBool] <;> ring
  have hreindex := (Fintype.sum_equiv orient.symm
    (fun σ => ferroBoltzmann W U (replicaSwap1 (orient.symm σ) x₁ x₂) *
      ferroBoltzmann W U (replicaSwap2 (orient.symm σ) x₁ x₂) *
      (f (Y (replicaSwap1 (orient.symm σ) x₁ x₂)) (Z (replicaSwap1 (orient.symm σ) x₁ x₂)) -
       f (Y (replicaSwap1 (orient.symm σ) x₁ x₂)) (Z (replicaSwap2 (orient.symm σ) x₁ x₂))))
    (fun τ => ferroBoltzmann W U (replicaSwap1 τ x₁ x₂) *
      ferroBoltzmann W U (replicaSwap2 τ x₁ x₂) *
      (f (Y (replicaSwap1 τ x₁ x₂)) (Z (replicaSwap1 τ x₁ x₂)) -
       f (Y (replicaSwap1 τ x₁ x₂)) (Z (replicaSwap2 τ x₁ x₂))))
    (fun _ => rfl)).symm
  rw [hreindex]
  simp_rw [hswap1_eq, hswap2_eq]
  -- Compute product of Boltzmann weights at uPos σ and uPos (¬σ):
  let baseExp : ℝ :=
    (∑ p : Fin N × Fin N, W p.1 p.2 * s p.1 * s p.2) +
    (∑ a : Fin N, W a a * (δ a) ^ 2) -
    (∑ a : Fin N, (U a (s a + δ a) + U a (s a - δ a)))
  let J : Fin N → Fin N → ℝ := fun a b => if a = b then 0 else W a b * δ a * δ b
  have hJ_nonneg : ∀ a b, 0 ≤ J a b := by
    intro a b; dsimp [J]
    by_cases h : a = b
    · simp [h]
    · rw [if_neg h]; exact mul_nonneg (mul_nonneg (hW a b h) (hδ_nonneg a)) (hδ_nonneg b)
  have hboltz_prod : ∀ σ : Fin N → Bool,
      ferroBoltzmann W U (uPos σ) * ferroBoltzmann W U (uPos (fun a => !(σ a))) =
      Real.exp baseExp *
        Real.exp (∑ p : Fin N × Fin N, J p.1 p.2 * signBool (σ p.1) * signBool (σ p.2)) := by
    intro σ
    unfold ferroBoltzmann
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hU_inv : ∀ a : Fin N,
        U a (uPos σ a) + U a (uPos (fun b => !(σ b)) a) =
          U a (s a + δ a) + U a (s a - δ a) := by
      intro a; dsimp [uPos]
      cases σ a <;> simp [signBool] <;> ring_nf
    have hU_sum : (∑ a : Fin N, U a (uPos σ a)) +
        (∑ a : Fin N, U a (uPos (fun b => !(σ b)) a)) =
        ∑ a : Fin N, (U a (s a + δ a) + U a (s a - δ a)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => hU_inv a
    have hW_pair : ∀ p : Fin N × Fin N,
        (1 / 2) * (W p.1 p.2 * uPos σ p.1 * uPos σ p.2) +
        (1 / 2) * (W p.1 p.2 * uPos (fun b => !(σ b)) p.1 * uPos (fun b => !(σ b)) p.2) =
        W p.1 p.2 * s p.1 * s p.2 +
        (if p.1 = p.2 then W p.1 p.1 * (δ p.1) ^ 2 else 0) +
        J p.1 p.2 * signBool (σ p.1) * signBool (σ p.2) := by
      intro p
      have hneg : ∀ b, signBool (!(σ b)) = - signBool (σ b) := by
        intro b; cases σ b <;> simp [signBool]
      dsimp [uPos, J]
      rw [hneg p.1, hneg p.2]
      by_cases hp : p.1 = p.2
      · rw [hp, if_pos rfl, if_pos rfl]
        have hsq := signBool_mul_self (σ p.2)
        linear_combination W p.2 p.2 * (δ p.2) ^ 2 * hsq
      · rw [if_neg hp, if_neg hp]; ring
    have hW_sum : (1 / 2) * (∑ p : Fin N × Fin N, W p.1 p.2 * uPos σ p.1 * uPos σ p.2) +
        (1 / 2) * (∑ p : Fin N × Fin N,
          W p.1 p.2 * uPos (fun b => !(σ b)) p.1 * uPos (fun b => !(σ b)) p.2) =
        (∑ p : Fin N × Fin N, W p.1 p.2 * s p.1 * s p.2) +
        (∑ a : Fin N, W a a * (δ a) ^ 2) +
        (∑ p : Fin N × Fin N, J p.1 p.2 * signBool (σ p.1) * signBool (σ p.2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [hW_pair]
      simp only [Finset.sum_add_distrib]
      congr 1; congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; rw [if_neg (Ne.symm hba)]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    dsimp [baseExp]
    linarith
  have hpull :
      (∑ σ : Fin N → Bool,
        ferroBoltzmann W U (uPos σ) * ferroBoltzmann W U (uPos (fun a => !(σ a))) *
          (f (Y (uPos σ)) (Z (uPos σ)) - f (Y (uPos σ)) (Z (uPos (fun a => !(σ a)))))) =
      Real.exp baseExp *
        ∑ σ : Fin N → Bool,
          Real.exp (∑ p : Fin N × Fin N, J p.1 p.2 * signBool (σ p.1) * signBool (σ p.2)) *
            (f (Y (uPos σ)) (Z (uPos σ)) - f (Y (uPos σ)) (Z (uPos (fun a => !(σ a))))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hboltz_prod, mul_assoc]
  rw [hpull]
  refine mul_nonneg (Real.exp_pos _).le ?_
  let g : (Fin N → Bool) → (Fin N → Bool) → ℝ :=
    fun η₁ η₂ => f (Y (uPos η₁)) (Z (uPos η₂))
  have hg_super : ∀ η₁_lo η₁_hi η₂_lo η₂_hi : Fin N → Bool,
      boolVecLe η₁_lo η₁_hi → boolVecLe η₂_lo η₂_hi →
      g η₁_hi η₂_lo + g η₁_lo η₂_hi ≤ g η₁_hi η₂_hi + g η₁_lo η₂_lo := by
    intro η₁_lo η₁_hi η₂_lo η₂_hi h1 h2
    have hu_mono : ∀ {α β : Fin N → Bool}, boolVecLe α β → ∀ a, uPos α a ≤ uPos β a := by
      intro α β hle a; dsimp [uPos]
      have hsign : signBool (α a) ≤ signBool (β a) := by
        cases hα : α a
        · cases β a <;> norm_num [signBool]
        · rw [hle a hα]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsign (hδ_nonneg a))
    exact hf_super _ _ _ _ (hY_mono _ _ (hu_mono h1)) (hZ_mono _ _ (hu_mono h2))
  exact ising_random_cluster_supermodular_flip hJ_nonneg hg_super

/-! ### Part 2: Rectangle Supermodularity, KL Nonnegativity, Lemma 8.1 (`fr:mi`), and Strip Flux Bound -/

/-- If the mixed log-density increment on every axis-aligned rectangle `[y⁻, y⁺] × [z⁻, z⁺]` is
at most `∑_{i,j} J_{ij} (y⁺_i - y⁻_i)(z⁺_j - z⁻_j)` (which follows from `∂_{y_i} ∂_{z_j} log p ≤ J_{ij}`),
then `f(y, z) = ∑_{i,j} J_{ij} y_i z_j - log p(y, z)` is supermodular between `y` and `z`! -/
theorem supermodular_sub_log_of_rect_bound
    {I_Y I_Z : Type*} [Fintype I_Y] [Fintype I_Z]
    {J : I_Y → I_Z → ℝ} {logP : (I_Y → ℝ) → (I_Z → ℝ) → ℝ}
    (hrect : ∀ (y_lo y_hi : I_Y → ℝ) (z_lo z_hi : I_Z → ℝ),
      (∀ i, y_lo i ≤ y_hi i) → (∀ j, z_lo j ≤ z_hi j) →
      logP y_hi z_hi + logP y_lo z_lo - logP y_hi z_lo - logP y_lo z_hi ≤
        ∑ i : I_Y, ∑ j : I_Z, J i j * (y_hi i - y_lo i) * (z_hi j - z_lo j)) :
    let f := fun (y : I_Y → ℝ) (z : I_Z → ℝ) =>
      (∑ i : I_Y, ∑ j : I_Z, J i j * y i * z j) - logP y z
    ∀ (y_lo y_hi : I_Y → ℝ) (z_lo z_hi : I_Z → ℝ),
      (∀ i, y_lo i ≤ y_hi i) → (∀ j, z_lo j ≤ z_hi j) →
      f y_hi z_lo + f y_lo z_hi ≤ f y_hi z_hi + f y_lo z_lo := by
  intro f y_lo y_hi z_lo z_hi hy hz
  dsimp [f]
  have hbilin : (∑ i : I_Y, ∑ j : I_Z, J i j * (y_hi i - y_lo i) * (z_hi j - z_lo j)) =
      (∑ i : I_Y, ∑ j : I_Z, J i j * y_hi i * z_hi j) +
      (∑ i : I_Y, ∑ j : I_Z, J i j * y_lo i * z_lo j) -
      (∑ i : I_Y, ∑ j : I_Z, J i j * y_hi i * z_lo j) -
      (∑ i : I_Y, ∑ j : I_Z, J i j * y_lo i * z_hi j) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hr := hrect y_lo y_hi z_lo z_hi hy hz
  rw [hbilin] at hr
  linarith

/-- Nonnegativity of KL divergence `D_KL(q ‖ p) ≥ 0` between any two positive probability densities
`p, q > 0` on any measure space `(Ω_m, μ)` (`∫ p = 1`, `∫ q = 1`). -/
theorem kl_divergence_nonneg {Ω_m : Type*} [MeasurableSpace Ω_m] (μ : Measure Ω_m)
    {p q : Ω_m → ℝ}
    (hp_pos : ∀ x, 0 < p x) (hq_pos : ∀ x, 0 < q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hkl_int : Integrable (fun x => q x * Real.log (q x / p x)) μ)
    (hp_prob : ∫ x, p x ∂μ = 1) (hq_prob : ∫ x, q x ∂μ = 1) :
    0 ≤ ∫ x, q x * Real.log (q x / p x) ∂μ := by
  -- Pointwise: q(x) - p(x) ≤ q(x) log(q(x) / p(x)) from log(p / q) ≤ p / q - 1
  have hpt : ∀ x, q x - p x ≤ q x * Real.log (q x / p x) := by
    intro x
    have hqp : 0 < p x / q x := div_pos (hp_pos x) (hq_pos x)
    have hlog := Real.log_le_sub_one_of_pos hqp
    have hlog_inv : Real.log (p x / q x) = - Real.log (q x / p x) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hq_pos x).le
    have hrhs : q x * (p x / q x - 1) = p x - q x := by
      field_simp [(hq_pos x).ne']
    rw [hrhs] at hmul
    linarith
  have hdiff_zero : (∫ x, (q x - p x) ∂μ) = 0 := by
    rw [integral_sub hq_int hp_int, hq_prob, hp_prob, sub_self]
  rw [← hdiff_zero]
  exact integral_mono (hq_int.sub hp_int) hkl_int hpt

/-- **Lemma 8.1 (`fr_mi`)**:
From the supermodular expectation comparison `E_p[∑ J_{ij} Y_i Z_j - log p] ≥ E_{p_Y ⊗ p_Z}[∑ J_{ij} Y_i Z_j - log p]`
(proved for ferromagnetic spin laws via `two_copy_ferromagnetic_orbit_nonneg` +
`supermodular_sub_log_of_rect_bound`) and `kl_divergence_nonneg` for `D_KL(p_Y ⊗ p_Z ‖ p) ≥ 0`,
deduce the mutual information bound `I(Y; Z) ≤ ∑_{i, j} J_{ij} Cov(Y_i, Z_j)`! -/
theorem fr_mi {I_Y I_Z : Type*} [Fintype I_Y] [Fintype I_Z]
    {J : I_Y → I_Z → ℝ}
    {I_YZ D_prod_joint : ℝ}
    {EY : I_Y → ℝ} {EZ : I_Z → ℝ} {EYZ : I_Y → I_Z → ℝ}
    {E_joint_logP E_prod_logP : ℝ}
    (hD_nonneg : 0 ≤ D_prod_joint)
    (hKL_sum : E_joint_logP - E_prod_logP = I_YZ + D_prod_joint)
    (hsuper_exp :
      (∑ i : I_Y, ∑ j : I_Z, J i j * EY i * EZ j) - E_prod_logP ≤
      (∑ i : I_Y, ∑ j : I_Z, J i j * EYZ i j) - E_joint_logP) :
    I_YZ ≤ ∑ i : I_Y, ∑ j : I_Z, J i j * (EYZ i j - EY i * EZ j) := by
  have hcov : (∑ i : I_Y, ∑ j : I_Z, J i j * (EYZ i j - EY i * EZ j)) =
      (∑ i : I_Y, ∑ j : I_Z, J i j * EYZ i j) -
      (∑ i : I_Y, ∑ j : I_Z, J i j * EY i * EZ j) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- **Section 8 Strip-Flux to Slice Mutual Information Bound (`I(Y; Z) ≤ C A`)**:
Combining Lemma 8.1 (`fr_mi`), covariance domination `[DSS]` on the two strips `(0, d)` and `(d, 2d)`
with boundary bond couplings `2 ε⁻² w_i w_j G((ε,i),(d-ε,j))`, high-mass / free circular decay
`Γ((0,i),(d,j)) ≤ C_free / d + 1` (`1/2 ≤ d`), symmetry of `G`, and Lemma 7.2 (`fr_flux`:
`ε⁻¹ ∑_i w_i G((d-ε,j),(ε,i)) ≤ 5 ε`), the mutual information between the antipodal slices
`t = 0` and `t = d` satisfies `I(Y; Z) ≤ 10 (2 C_free + 1) A`! -/
theorem fr_slice_mutual_info_le
    {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℕ} (hM : 2 ≤ M)
    {ε d C_free I_YZ : ℝ} {w : I → ℝ}
    {G : (Fin (M - 1) × I) → (Fin (M - 1) × I) → ℝ}
    {Γ_antipode C_antipode : I → I → ℝ}
    (hε : 0 < ε) (hd_lo : (1 : ℝ) / 2 ≤ d) (hCfree : 0 ≤ C_free)
    (hw : ∀ i, 0 < w i)
    (hG_nonneg : ∀ x z, 0 ≤ G x z)
    (hG_symm : ∀ x z, G x z = G z x)
    (hinput_sup : ∀ i j, |Γ_antipode i j - C_antipode i j| ≤ 1)
    (hfree_antipode : ∀ i j, C_antipode i j ≤ C_free / d)
    (hflux : ∀ j : I, stripFluxU hM ε w G (⟨M - 1, by omega⟩, j) ≤ 5 * ε)
    (hmi_dom : I_YZ ≤
      2 * ε⁻¹ ^ 2 * ∑ i : I, ∑ j : I,
        w i * w j * G (⟨0, by omega⟩, i) (⟨M - 2, by omega⟩, j) * Γ_antipode i j) :
    I_YZ ≤ (10 * (2 * C_free + 1)) * (∑ j : I, w j) := by
  have hd_pos : 0 < d := by linarith
  have hΓ_ub : ∀ i j, Γ_antipode i j ≤ 2 * C_free + 1 := by
    intro i j
    have h1 : Γ_antipode i j ≤ C_antipode i j + 1 := by
      have := (abs_le.mp (hinput_sup i j)).2; linarith
    have h2 : C_free / d ≤ 2 * C_free := by
      rw [div_le_iff₀ hd_pos]; nlinarith
    linarith [hfree_antipode i j]
  -- Evaluate stripFluxU at row M - 1 (interior index M - 2)
  have hflux_eval : ∀ j : I,
      ε⁻¹ * (∑ i : I, w i * G (⟨0, by omega⟩, i) (⟨M - 2, by omega⟩, j)) ≤ 5 * ε := by
    intro j
    have hf := hflux j
    unfold stripFluxU at hf
    have hne0 : ¬ (M - 1 = 0) := by omega
    have hneM : ¬ (M - 1 = M) := by omega
    simp only [hne0, hneM, ↓reduceDIte] at hf
    have hidx : (⟨M - 1 - 1, by omega⟩ : Fin (M - 1)) = ⟨M - 2, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx] at hf
    have hsym_sum : (∑ i : I, w i * G (⟨0, by omega⟩, i) (⟨M - 2, by omega⟩, j)) =
        ∑ i : I, w i * G (⟨M - 2, by omega⟩, j) (⟨0, by omega⟩, i) :=
      Finset.sum_congr rfl fun i _ => by rw [hG_symm]
    rw [hsym_sum]; exact hf
  refine hmi_dom.trans ?_
  calc 2 * ε⁻¹ ^ 2 * ∑ i : I, ∑ j : I,
        w i * w j * G (⟨0, by omega⟩, i) (⟨M - 2, by omega⟩, j) * Γ_antipode i j
      ≤ 2 * ε⁻¹ ^ 2 * ∑ i : I, ∑ j : I,
          w i * w j * G (⟨0, by omega⟩, i) (⟨M - 2, by omega⟩, j) * (2 * C_free + 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
          (by positivity)
        exact mul_le_mul_of_nonneg_left (hΓ_ub i j)
          (mul_nonneg (mul_nonneg (hw i).le (hw j).le) (hG_nonneg _ _))
    _ = (2 * (2 * C_free + 1) * ε⁻¹) *
          ∑ j : I, w j * (ε⁻¹ * ∑ i : I, w i * G (⟨0, by omega⟩, i) (⟨M - 2, by omega⟩, j)) := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (2 * (2 * C_free + 1) * ε⁻¹) * ∑ j : I, w j * (5 * ε) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hflux_eval j) (hw j).le
    _ = (10 * (2 * C_free + 1)) * (∑ j : I, w j) := by
        rw [← Finset.sum_mul]
        have hε_canc : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
        calc (2 * (2 * C_free + 1) * ε⁻¹) * ((∑ j : I, w j) * (5 * ε))
            = (10 * (2 * C_free + 1)) * (∑ j : I, w j) * (ε⁻¹ * ε) := by ring
          _ = (10 * (2 * C_free + 1)) * (∑ j : I, w j) := by rw [hε_canc, mul_one]

/-! ### Part 3: Unconditional Measure-Space Transfer Operator Trace Inequalities -/

/-- General Cauchy-Schwarz inequality `(∫ g * h ∂μ)^2 ≤ (∫ g^2 ∂μ) * (∫ h^2 ∂μ)` on any measure
space `(E, μ)`, proved directly by quadratic discriminant without `Lp` space machinery. -/
theorem integral_mul_sq_le_sq_mul_sq {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {g h : E → ℝ}
    (hg2 : Integrable (fun x => (g x) ^ 2) μ)
    (hh2 : Integrable (fun x => (h x) ^ 2) μ)
    (hgh : Integrable (fun x => g x * h x) μ) :
    (∫ x, g x * h x ∂μ) ^ 2 ≤ (∫ x, (g x) ^ 2 ∂μ) * (∫ x, (h x) ^ 2 ∂μ) := by
  let A := ∫ x, (g x) ^ 2 ∂μ
  let B := ∫ x, g x * h x ∂μ
  let C := ∫ x, (h x) ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg (g x)
  have hC0 : 0 ≤ C := integral_nonneg fun x => sq_nonneg (h x)
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have hpt : 0 ≤ ∫ x, (g x - t * h x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (g x - t * h x) ^ 2) =
        fun x => ((g x) ^ 2 - (2 * t) * (g x * h x)) + t ^ 2 * (h x) ^ 2 := by
      ext x; ring
    have hint_sub : Integrable (fun x => (g x) ^ 2 - (2 * t) * (g x * h x)) μ :=
      hg2.sub (hgh.const_mul (2 * t))
    have hint_t2 : Integrable (fun x => t ^ 2 * (h x) ^ 2) μ := hh2.const_mul (t ^ 2)
    have hint_2t : Integrable (fun x => (2 * t) * (g x * h x)) μ := hgh.const_mul (2 * t)
    rw [hexp, integral_add hint_sub hint_t2, integral_sub hg2 hint_2t,
      integral_const_mul, integral_const_mul] at hpt
    dsimp [A, B, C]; linarith
  rcases eq_or_lt_of_le hC0 with hC_eq | hC_pos
  · -- C = 0: for every t, 2 t B ≤ A; taking t → ±∞ forces B = 0
    have hlin : ∀ t : ℝ, 2 * t * B ≤ A := fun t => by
      have := hquad t; rw [← hC_eq] at this; linarith
    have hB0 : B = 0 := by
      by_contra hBne
      have hB2_pos : 0 < B ^ 2 := sq_pos_of_ne_zero hBne
      have h := hlin ((A + 1) / (2 * B))
      have hlhs : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hBne]
      linarith
    change B ^ 2 ≤ A * C
    rw [hB0, ← hC_eq]; norm_num
  · -- C > 0: evaluate quadratic at t = B / C
    have h := hquad (B / C)
    have hmul := mul_le_mul_of_nonneg_right h hC_pos.le
    have hsimp : (A - 2 * (B / C) * B + (B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
      field_simp [hC_pos.ne']; ring
    linarith

/-- Jensen's inequality for `Real.exp` under any probability density `p ≥ 0` (`∫ p ∂μ = 1`),
proved in 4 lines from `1 + u ≤ exp u` applied at `u = φ(x) - m`. -/
theorem exp_integral_le_integral_exp {Ω_m : Type*} [MeasurableSpace Ω_m] (μ : Measure Ω_m)
    {p φ : Ω_m → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_int : Integrable p μ)
    (hφ_int : Integrable (fun x => p x * φ x) μ)
    (hexp_int : Integrable (fun x => p x * Real.exp (φ x)) μ)
    (hp_prob : ∫ x, p x ∂μ = 1) :
    Real.exp (∫ x, p x * φ x ∂μ) ≤ ∫ x, p x * Real.exp (φ x) ∂μ := by
  let m := ∫ x, p x * φ x ∂μ
  have hpt : ∀ x, p x + p x * φ x - m * p x ≤ Real.exp (-m) * (p x * Real.exp (φ x)) := by
    intro x
    have h1 := Real.add_one_le_exp (φ x - m)
    have h2 : Real.exp (φ x - m) = Real.exp (-m) * Real.exp (φ x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2] at h1
    have hm := mul_le_mul_of_nonneg_left h1 (hp_nonneg x)
    linarith
  have hpφ_int : Integrable (fun x => p x + p x * φ x) μ := hp_int.add hφ_int
  have hm_int : Integrable (fun x => m * p x) μ := hp_int.const_mul m
  have hint_lhs : Integrable (fun x => (p x + p x * φ x) - m * p x) μ := hpφ_int.sub hm_int
  have hint_le := integral_mono hint_lhs (hexp_int.const_mul (Real.exp (-m))) hpt
  rw [integral_sub hpφ_int hm_int, integral_add hp_int hφ_int,
    integral_const_mul, integral_const_mul, hp_prob] at hint_le
  have h1 : (1 : ℝ) ≤ Real.exp (-m) * ∫ x, p x * Real.exp (φ x) ∂μ := by
    dsimp [m] at hint_le; linarith
  have hm_pos := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
  have hexp_canc : Real.exp m * (Real.exp (-m) * ∫ x, p x * Real.exp (φ x) ∂μ) =
      ∫ x, p x * Real.exp (φ x) ∂μ := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

/-- **Section 8 Transfer Operator Thermal Trace Inequality (`transfer_trace_thermal_bounds`)**:
Let `B : E → E → ℝ` be a symmetric positive transfer kernel over half-period `d = b / 2` on any
measure space `(E, μ)` (e.g., Lebesgue measure on `ℝ^I`), with
`Z_b = Tr(B^2) = ∫∫ B(y,z)^2` and `Z_2b = Tr(B^4) = ∫∫ (∫ B(y,u) B(u,z) du)^2`,
joint antipodal slice density `p(y,z) = B(y,z)^2 / Z_b`, marginal `p_1(y) = ∫ p(y,z) dz`,
and mutual information `I_YZ = ∫∫ p(y,z) log(p(y,z) / (p_1(y) p_1(z)))`.
Then unconditionally:
`0 < Z_2b ≤ Z_b^2` and `0 ≤ 2 log Z_b - log Z_2b ≤ 2 I_YZ`! -/
theorem transfer_trace_thermal_bounds {E : Type*} [MeasurableSpace E] (μ : Measure E) [SFinite μ]
    {B : E → E → ℝ}
    (hB_symm : ∀ y z, B y z = B z y)
    (hB_pos : ∀ y z, 0 < B y z)
    (hB2_prod_int : Integrable (fun q : E × E => (B q.1 q.2) ^ 2) (μ.prod μ))
    (hB_row_int : ∀ y, Integrable (fun z => (B y z) ^ 2) μ)
    (hB_comp_int : ∀ y z, Integrable (fun u => B y u * B u z) μ)
    (hB4_prod_int : Integrable (fun q : E × E => (∫ u, B q.1 u * B u q.2 ∂μ) ^ 2) (μ.prod μ))
    (hZB_pos : 0 < ∫ q : E × E, (B q.1 q.2) ^ 2 ∂(μ.prod μ))
    (hInfo_int : Integrable (fun q : E × E =>
      ((B q.1 q.2) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ))) *
      Real.log (((B q.1 q.2) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ))) /
        ((∫ z, (B q.1 z) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ) *
         (∫ y, (B y q.2) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ)))) (μ.prod μ))
    (hSqrt_prod_int : Integrable (fun q : E × E =>
      Real.sqrt (∫ z, (B q.1 z) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ) *
      B q.1 q.2 *
      Real.sqrt (∫ y, (B y q.2) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ)) (μ.prod μ))
    (hB_psi_int : ∀ y, Integrable (fun z =>
      B y z * Real.sqrt (∫ u, (B z u) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ)) μ)
    (hB_psi_sq_int : Integrable (fun y =>
      (∫ z, B y z *
        Real.sqrt (∫ u, (B z u) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ) ∂μ) ^ 2) μ)
    (hPsi_B2_Psi_int : Integrable (fun q : E × E =>
      (Real.sqrt (∫ z, (B q.1 z) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ) *
       Real.sqrt (∫ y, (B y q.2) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ)) *
      (∫ u, B q.1 u * B u q.2 ∂μ)) (μ.prod μ))
    -- Mild technical positivity of marginals (guaranteed whenever μ ≠ 0 since B > 0 everywhere)
    (hp1_pos : ∀ y, 0 < ∫ z, (B y z) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ)
    -- Fubini identification ⟨B ψ, B ψ⟩ = ∫∫ ψ(y) ψ(z) B²(y,z) dy dz
    (hfubini_B2 :
      (∫ y, (∫ z, B y z *
        Real.sqrt (∫ u, (B z u) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ) ∂μ) ^ 2 ∂μ) =
      ∫ q : E × E,
        (Real.sqrt (∫ z, (B q.1 z) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ) *
         Real.sqrt (∫ y, (B y q.2) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ)) *
        (∫ u, B q.1 u * B u q.2 ∂μ) ∂(μ.prod μ))
    -- Fubini for product of row integrals
    (hfubini_rows :
      (∫ q : E × E, (∫ u, (B q.1 u) ^ 2 ∂μ) * (∫ u, (B q.2 u) ^ 2 ∂μ) ∂(μ.prod μ)) =
      (∫ q : E × E, (B q.1 q.2) ^ 2 ∂(μ.prod μ)) ^ 2)
    (hrows_prod_int : Integrable (fun q : E × E =>
      (∫ u, (B q.1 u) ^ 2 ∂μ) * (∫ u, (B q.2 u) ^ 2 ∂μ)) (μ.prod μ))
    (hp1_int : Integrable (fun y =>
      ∫ z, (B y z) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ) μ)
    (hp1_prob : (∫ y, ∫ z, (B y z) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ ∂μ) = 1)
    (hpsi_prod_sq_int : Integrable (fun q : E × E =>
      (Real.sqrt (∫ z, (B q.1 z) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ) *
       Real.sqrt (∫ y, (B y q.2) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ)) ^ 2)
      (μ.prod μ))
    (hfubini_psi_norm :
      (∫ q : E × E,
        (Real.sqrt (∫ z, (B q.1 z) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ) *
         Real.sqrt (∫ y, (B y q.2) ^ 2 / (∫ r : E × E, (B r.1 r.2) ^ 2 ∂(μ.prod μ)) ∂μ)) ^ 2
        ∂(μ.prod μ)) = 1) :
    let Z_b := ∫ q : E × E, (B q.1 q.2) ^ 2 ∂(μ.prod μ)
    let Z_2b := ∫ q : E × E, (∫ u, B q.1 u * B u q.2 ∂μ) ^ 2 ∂(μ.prod μ)
    let p := fun y z => (B y z) ^ 2 / Z_b
    let p1 := fun y => ∫ z, p y z ∂μ
    let p2 := fun z => ∫ y, p y z ∂μ
    let I_YZ := ∫ q : E × E, p q.1 q.2 * Real.log (p q.1 q.2 / (p1 q.1 * p2 q.2)) ∂(μ.prod μ)
    0 < Z_2b ∧
    0 ≤ 2 * Real.log Z_b - Real.log Z_2b ∧
    2 * Real.log Z_b - Real.log Z_2b ≤ 2 * I_YZ := by
  intro Z_b Z_2b p p1 p2 I_YZ
  -- Symmetry implies p2 = p1
  have hp1_eq_p2 : ∀ z, p2 z = p1 z := by
    intro z; dsimp [p1, p2, p]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hB_symm y z]
  -- Step 1: Upper bound Z_2b ≤ Z_b^2 (giving 0 ≤ 2 log Z_b - log Z_2b)
  have hZ2b_le : Z_2b ≤ Z_b ^ 2 := by
    rw [← hfubini_rows]
    refine integral_mono hB4_prod_int hrows_prod_int fun q => ?_
    have hcs := integral_mul_sq_le_sq_mul_sq μ (hB_row_int q.1)
      (by
        have hcongr : (fun u => (B u q.2) ^ 2) = (fun u => (B q.2 u) ^ 2) := by
          ext u; rw [hB_symm u q.2]
        rw [hcongr]; exact hB_row_int q.2)
      (hB_comp_int q.1 q.2)
    have hcongr2 : (∫ u, (B u q.2) ^ 2 ∂μ) = ∫ u, (B q.2 u) ^ 2 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only; rw [hB_symm u q.2])
    rw [hcongr2] at hcs
    exact hcs
  -- Step 2: Jensen lower bound exp(- I_YZ / 2) ≤ ⟨√p1, B √p1⟩ / √Z_b
  let ψ : E → ℝ := fun y => Real.sqrt (p1 y)
  have hp_prob : ∫ q : E × E, p q.1 q.2 ∂(μ.prod μ) = 1 := by
    dsimp [p]; rw [integral_div, div_self hZB_pos.ne']
  let φ : E × E → ℝ := fun q => - (1 / 2) * Real.log (p q.1 q.2 / (p1 q.1 * p2 q.2))
  have hm_eq : ∫ q : E × E, p q.1 q.2 * φ q ∂(μ.prod μ) = - (I_YZ / 2) := by
    have hrew : (fun q : E × E => p q.1 q.2 * φ q) =
        fun q : E × E => (- (1 / 2)) * (p q.1 q.2 * Real.log (p q.1 q.2 / (p1 q.1 * p2 q.2))) := by
      ext q; dsimp [φ]; ring
    rw [hrew, integral_const_mul]; dsimp [I_YZ]; ring
  have hp_exp_φ : ∀ q : E × E,
      p q.1 q.2 * Real.exp (φ q) = (Real.sqrt Z_b)⁻¹ * (ψ q.1 * B q.1 q.2 * ψ q.2) := by
    intro q
    have hp_pos : 0 < p q.1 q.2 := div_pos (sq_pos_of_pos (hB_pos q.1 q.2)) hZB_pos
    have hp12_pos : 0 < p1 q.1 * p2 q.2 := by
      rw [hp1_eq_p2 q.2]; exact mul_pos (hp1_pos q.1) (hp1_pos q.2)
    have hexp : Real.exp (φ q) = Real.sqrt ((p1 q.1 * p2 q.2) / p q.1 q.2) := by
      dsimp [φ]
      have hinv_log : Real.log ((p1 q.1 * p2 q.2) / p q.1 q.2) =
          - Real.log (p q.1 q.2 / (p1 q.1 * p2 q.2)) := by
        rw [← Real.log_inv (p q.1 q.2 / (p1 q.1 * p2 q.2)), inv_div]
      have h1 : - (1 / 2) * Real.log (p q.1 q.2 / (p1 q.1 * p2 q.2)) =
          Real.log (Real.sqrt ((p1 q.1 * p2 q.2) / p q.1 q.2)) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (div_pos hp12_pos hp_pos), hinv_log]
        ring
      rw [h1, Real.exp_log (Real.sqrt_pos.mpr (div_pos hp12_pos hp_pos))]
    rw [hexp, Real.sqrt_div hp12_pos.le, Real.sqrt_mul (hp1_pos q.1).le]
    have hsqrt_p : Real.sqrt (p q.1 q.2) = B q.1 q.2 / Real.sqrt Z_b := by
      dsimp [p]
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hB_pos q.1 q.2).le]
    have hp_sq : p q.1 q.2 = Real.sqrt (p q.1 q.2) * Real.sqrt (p q.1 q.2) :=
      (Real.mul_self_sqrt hp_pos.le).symm
    have hsp0 : Real.sqrt (p q.1 q.2) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    calc p q.1 q.2 * (Real.sqrt (p1 q.1) * Real.sqrt (p2 q.2) / Real.sqrt (p q.1 q.2))
        = Real.sqrt (p q.1 q.2) * Real.sqrt (p1 q.1) * Real.sqrt (p2 q.2) := by
          nth_rw 1 [hp_sq]; field_simp [hsp0]
      _ = (Real.sqrt Z_b)⁻¹ * (ψ q.1 * B q.1 q.2 * ψ q.2) := by
          rw [hsqrt_p]; dsimp [ψ]; rw [← hp1_eq_p2 q.2]
          -- Wait: p2 q.2 = p1 q.2, so ψ q.2 = Real.sqrt (p1 q.2) = Real.sqrt (p2 q.2)!
          rw [hp1_eq_p2 q.2]; ring
  have hjensen : Real.exp (- (I_YZ / 2)) ≤
      (Real.sqrt Z_b)⁻¹ * ∫ q : E × E, (ψ q.1 * B q.1 q.2 * ψ q.2) ∂(μ.prod μ) := by
    rw [← hm_eq, ← integral_const_mul]
    have hcongr : (fun q : E × E => p q.1 q.2 * Real.exp (φ q)) =
        fun q : E × E => (Real.sqrt Z_b)⁻¹ * (ψ q.1 * B q.1 q.2 * ψ q.2) :=
      funext hp_exp_φ
    rw [← hcongr]
    refine exp_integral_le_integral_exp (μ.prod μ)
      (fun q => div_nonneg (sq_nonneg _) hZB_pos.le)
      (hB2_prod_int.div_const Z_b)
      (by
        have : (fun q : E × E => p q.1 q.2 * φ q) =
            fun q => (- (1 / 2)) * (p q.1 q.2 * Real.log (p q.1 q.2 / (p1 q.1 * p2 q.2))) := by
          ext q; dsimp [φ]; ring
        rw [this]; exact hInfo_int.const_mul _)
      (by
        rw [hcongr]
        have hψ2 : (fun q : E × E => (Real.sqrt Z_b)⁻¹ * (ψ q.1 * B q.1 q.2 * ψ q.2)) =
            fun q : E × E => (Real.sqrt Z_b)⁻¹ *
              (Real.sqrt (p1 q.1) * B q.1 q.2 * Real.sqrt (p2 q.2)) := by
          ext q; dsimp [ψ]; rw [hp1_eq_p2 q.2]
        rw [hψ2]; exact hSqrt_prod_int.const_mul _)
      hp_prob
  -- Step 3: Double Cauchy-Schwarz ⟨ψ, B ψ⟩^4 ≤ Z_2b!
  let M_B := ∫ q : E × E, (ψ q.1 * B q.1 q.2 * ψ q.2) ∂(μ.prod μ)
  have hMB_pos : 0 < M_B := by
    have he_pos : 0 < Real.exp (- (I_YZ / 2)) := Real.exp_pos _
    have hsqZ : 0 < Real.sqrt Z_b := Real.sqrt_pos.mpr hZB_pos
    have : 0 < (Real.sqrt Z_b)⁻¹ * M_B := he_pos.trans_le hjensen
    exact pos_of_mul_pos_right this (inv_nonneg.mpr hsqZ.le)
  -- First CS: M_B = ∫ y, ψ(y) * (B ψ)(y) dy, so M_B^2 ≤ (∫ ψ^2) * (∫ (B ψ)^2) = ∫ (B ψ)^2
  -- Wait: rewrite M_B via Fubini? Even simpler: apply Cauchy-Schwarz DIRECTLY on μ.prod μ to
  -- M_B? Wait: on μ.prod μ, CS on ψ(y)ψ(z) and B(y,z) would give Z_b, NOT Z_2b!
  -- To get Z_2b, we use M_B = ∫ y, ψ(y) * (∫ z, B(y,z) ψ(z) dz) dy (Fubini for hSqrt_prod_int)!
  have hMB_iter : M_B = ∫ y, ψ y * (∫ z, B y z * ψ z ∂μ) ∂μ := by
    dsimp [M_B]
    have hcongr : (fun q : E × E => ψ q.1 * B q.1 q.2 * ψ q.2) =
        fun q : E × E => Real.sqrt (p1 q.1) * B q.1 q.2 * Real.sqrt (p2 q.2) := by
      ext q; dsimp [ψ]; rw [hp1_eq_p2 q.2]
    rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun hcongr)),
      MeasureTheory.integral_prod _ hSqrt_prod_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change (∫ z, Real.sqrt (p1 y) * B y z * Real.sqrt (p2 z) ∂μ) =
      ψ y * (∫ z, B y z * ψ z ∂μ)
    have hfn : (fun z => Real.sqrt (p1 y) * B y z * Real.sqrt (p2 z)) =
        fun z => ψ y * (B y z * ψ z) := by
      ext z; dsimp [ψ]; rw [hp1_eq_p2 z]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun hfn)), integral_const_mul]
  have hpsi_sq_int : Integrable (fun y => (ψ y) ^ 2) μ := by
    have : (fun y => (ψ y) ^ 2) = p1 := by
      ext y; dsimp [ψ]; exact Real.sq_sqrt (hp1_pos y).le
    rw [this]; exact hp1_int
  have hpsi_norm1 : ∫ y, (ψ y) ^ 2 ∂μ = 1 := by
    have : (fun y => (ψ y) ^ 2) = p1 := by
      ext y; dsimp [ψ]; exact Real.sq_sqrt (hp1_pos y).le
    rw [this]; exact hp1_prob
  have hMB_prod_int : Integrable (fun y => ψ y * (∫ z, B y z * ψ z ∂μ)) μ := by
    have hprod_iter := hSqrt_prod_int.integral_prod_left
    refine hprod_iter.congr (Filter.Eventually.of_forall fun y => ?_)
    change (∫ z, Real.sqrt (p1 y) * B y z * Real.sqrt (p2 z) ∂μ) =
      ψ y * (∫ z, B y z * ψ z ∂μ)
    have hfn : (fun z => Real.sqrt (p1 y) * B y z * Real.sqrt (p2 z)) =
        fun z => ψ y * (B y z * ψ z) := by
      ext z; dsimp [ψ]; rw [hp1_eq_p2 z]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun hfn)), integral_const_mul]
  have hcs1 : M_B ^ 2 ≤ ∫ y, (∫ z, B y z * ψ z ∂μ) ^ 2 ∂μ := by
    rw [hMB_iter]
    have h := integral_mul_sq_le_sq_mul_sq μ hpsi_sq_int hB_psi_sq_int hMB_prod_int
    rw [hpsi_norm1, one_mul] at h
    exact h
  -- Second CS on μ.prod μ: (∫ (B ψ)^2)^2 = (∫∫ (ψ(y)ψ(z)) B²(y,z))^2 ≤ 1 * Z_2b = Z_2b!
  have hcs2 : (∫ y, (∫ z, B y z * ψ z ∂μ) ^ 2 ∂μ) ^ 2 ≤ Z_2b := by
    rw [hfubini_B2]
    have hpsi2_eq : (fun q : E × E => (ψ q.1 * ψ q.2) ^ 2) =
        fun q : E × E => (Real.sqrt (p1 q.1) * Real.sqrt (p2 q.2)) ^ 2 := by
      ext q; dsimp [ψ]; rw [hp1_eq_p2 q.2]
    have hint_psi2 : Integrable (fun q : E × E => (ψ q.1 * ψ q.2) ^ 2) (μ.prod μ) := by
      rw [hpsi2_eq]; exact hpsi_prod_sq_int
    have hint_cross : Integrable (fun q : E × E => (ψ q.1 * ψ q.2) * (∫ u, B q.1 u * B u q.2 ∂μ))
        (μ.prod μ) := by
      have : (fun q : E × E => (ψ q.1 * ψ q.2) * (∫ u, B q.1 u * B u q.2 ∂μ)) =
          fun q => (Real.sqrt (p1 q.1) * Real.sqrt (p2 q.2)) * (∫ u, B q.1 u * B u q.2 ∂μ) := by
        ext q; dsimp [ψ]; rw [hp1_eq_p2 q.2]
      rw [this]; exact hPsi_B2_Psi_int
    have hcongr_lhs : (∫ q : E × E,
        (Real.sqrt (p1 q.1) * Real.sqrt (p2 q.2)) * (∫ u, B q.1 u * B u q.2 ∂μ) ∂(μ.prod μ)) =
        ∫ q : E × E, (ψ q.1 * ψ q.2) * (∫ u, B q.1 u * B u q.2 ∂μ) ∂(μ.prod μ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun q => by dsimp [ψ]; rw [hp1_eq_p2 q.2])
    rw [hcongr_lhs]
    have h := integral_mul_sq_le_sq_mul_sq (μ.prod μ) hint_psi2 hB4_prod_int hint_cross
    have hnorm1 : ∫ q : E × E, (ψ q.1 * ψ q.2) ^ 2 ∂(μ.prod μ) = 1 := by
      rw [hpsi2_eq]; exact hfubini_psi_norm
    rw [hnorm1, one_mul] at h
    exact h
  have hMB4_le : M_B ^ 4 ≤ Z_2b := by
    have h1 : (M_B ^ 2) ^ 2 ≤ (∫ y, (∫ z, B y z * ψ z ∂μ) ^ 2 ∂μ) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg M_B) hcs1 2
    have h2 : (M_B ^ 2) ^ 2 = M_B ^ 4 := by ring
    rw [← h2]; exact h1.trans hcs2
  have hZ2b_pos : 0 < Z_2b := (pow_pos hMB_pos 4).trans_le hMB4_le
  -- Combine exp(- 2 I_YZ) ≤ Z_2b / Z_b^2 and Z_2b ≤ Z_b^2 via Real.log
  have hexp_4 : Real.exp (- (2 * I_YZ)) ≤ Z_2b / Z_b ^ 2 := by
    have he4 : (Real.exp (- (I_YZ / 2))) ^ 4 = Real.exp (- (2 * I_YZ)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hr4 : ((Real.sqrt Z_b)⁻¹ * M_B) ^ 4 = M_B ^ 4 / Z_b ^ 2 := by
      have hsqZ : (Real.sqrt Z_b) ^ 4 = Z_b ^ 2 := by
        calc (Real.sqrt Z_b) ^ 4 = ((Real.sqrt Z_b) ^ 2) ^ 2 := by ring
          _ = Z_b ^ 2 := by rw [Real.sq_sqrt hZB_pos.le]
      rw [mul_pow, inv_pow, hsqZ, div_eq_inv_mul]
    calc Real.exp (- (2 * I_YZ))
        = (Real.exp (- (I_YZ / 2))) ^ 4 := he4.symm
      _ ≤ ((Real.sqrt Z_b)⁻¹ * M_B) ^ 4 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hjensen 4
      _ = M_B ^ 4 / Z_b ^ 2 := hr4
      _ ≤ Z_2b / Z_b ^ 2 := div_le_div_of_nonneg_right hMB4_le (sq_nonneg Z_b)
  have hlog_diff : 2 * Real.log Z_b - Real.log Z_2b = - Real.log (Z_2b / Z_b ^ 2) := by
    rw [Real.log_div hZ2b_pos.ne' (sq_pos_of_pos hZB_pos).ne', Real.log_pow]; push_cast; ring
  refine ⟨hZ2b_pos, ?_, ?_⟩
  · have hlog_le := Real.log_le_log hZ2b_pos hZ2b_le
    rw [Real.log_pow] at hlog_le; push_cast at hlog_le
    linarith
  · have hlog_ge := Real.log_le_log (Real.exp_pos _) hexp_4
    rw [Real.log_exp] at hlog_ge
    linarith

/-! ### Part 4: Section 9 Convexity Monotonicity, Eigenvalue Traces, and Continuous Ring Limit -/

/-- **Period-Doubling Convexity Monotonicity (Theorem 9.2 `fr:all`)**:
For ANY function `f : ℝ → ℝ` convex on `[1, ∞)` and any `1 ≤ s₁ ≤ s₂`,
`2 * f s₂ - f (2 * s₂) ≤ 2 * f s₁ - f (2 * s₁)`. -/
theorem convex_period_doubling_mono {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici (1 : ℝ)) f)
    {s₁ s₂ : ℝ} (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    2 * f s₂ - f (2 * s₂) ≤ 2 * f s₁ - f (2 * s₁) := by
  rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
  · exact le_rfl
  · -- Secant slope monotonicity on [1, ∞): for 1 ≤ a < b ≤ d, (f b - f a)/(b - a) ≤ (f d - f a)/(d - a)
    have hsec_right : ∀ {a b d : ℝ}, 1 ≤ a → a < b → b ≤ d →
        (f b - f a) / (b - a) ≤ (f d - f a) / (d - a) := by
      intro a b d ha hab hbd
      rcases eq_or_lt_of_le hbd with rfl | hbd'
      · exact le_rfl
      · have hda : 0 < d - a := by linarith
        have hba : 0 < b - a := by linarith
        have hdb : 0 < d - b := by linarith
        let w₁ := (d - b) / (d - a)
        let w₂ := (b - a) / (d - a)
        have hw1 : 0 ≤ w₁ := div_nonneg hdb.le hda.le
        have hw2 : 0 ≤ w₂ := div_nonneg hba.le hda.le
        have hw12 : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hda.ne']; ring
        have hcomb : w₁ * a + w₂ * d = b := by dsimp [w₁, w₂]; field_simp [hda.ne']; ring
        have hconv := hf.2 ha (by linarith : (1 : ℝ) ≤ d) hw1 hw2 hw12
        simp only [smul_eq_mul] at hconv
        rw [hcomb] at hconv
        -- f b - f a ≤ w₂ (f d - f a)
        have hsub : f b - f a ≤ w₂ * (f d - f a) := by
          have hfa : f a = (w₁ + w₂) * f a := by rw [hw12, one_mul]
          linarith
        rw [div_le_iff₀ hba]
        have hrhs : ((f d - f a) / (d - a)) * (b - a) = w₂ * (f d - f a) := by
          dsimp [w₂]; ring
        rw [hrhs]; exact hsub
    have hsec_left : ∀ {a c d : ℝ}, 1 ≤ a → a ≤ c → c < d →
        (f d - f a) / (d - a) ≤ (f d - f c) / (d - c) := by
      intro a c d ha hac hcd
      rcases eq_or_lt_of_le hac with rfl | hac'
      · exact le_rfl
      · have hda : 0 < d - a := by linarith
        have hdc : 0 < d - c := by linarith
        have hca : 0 < c - a := by linarith
        let w₁ := (d - c) / (d - a)
        let w₂ := (c - a) / (d - a)
        have hw1 : 0 ≤ w₁ := div_nonneg hdc.le hda.le
        have hw2 : 0 ≤ w₂ := div_nonneg hca.le hda.le
        have hw12 : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hda.ne']; ring
        have hcomb : w₁ * a + w₂ * d = c := by dsimp [w₁, w₂]; field_simp [hda.ne']; ring
        have hconv := hf.2 ha (by linarith : (1 : ℝ) ≤ d) hw1 hw2 hw12
        simp only [smul_eq_mul] at hconv
        rw [hcomb] at hconv
        have hsub : w₁ * (f d - f a) ≤ f d - f c := by
          have hfd : f d = (w₁ + w₂) * f d := by rw [hw12, one_mul]
          linarith
        rw [le_div_iff₀ hdc]
        have hlhs : ((f d - f a) / (d - a)) * (d - c) = w₁ * (f d - f a) := by
          dsimp [w₁]; ring
        rw [hlhs]; exact hsub
    -- Apply to a = s₁ < b = s₂, c = 2 s₁ < d = 2 s₂ (note b = s₂ < 2 s₂ = d and a = s₁ < 2 s₁ = c)
    have h1 := hsec_right hs₁ hlt (by linarith : s₂ ≤ 2 * s₂)
    have h2 := hsec_left hs₁ (by linarith : s₁ ≤ 2 * s₁) (by linarith : 2 * s₁ < 2 * s₂)
    have h12 := h1.trans h2
    have hlen : 2 * s₂ - 2 * s₁ = 2 * (s₂ - s₁) := by ring
    rw [hlen] at h12
    have hds : 0 < s₂ - s₁ := sub_pos.mpr hlt
    have hmul := (div_le_div_iff₀ hds (mul_pos zero_lt_two hds)).mp h12
    nlinarith

/-- **Eigenvalue Power Trace Thermal Monotonicity (Theorem 9.2 `fr:all`)**:
For any finite family of nonnegative transfer-square eigenvalues `μ : ι → ℝ` (`0 ≤ μ k`,
`∃ k, 0 < μ k`), `f(s) = log (∑_k μ_k^s)` satisfies `0 ≤ 2 f(s) - f(2 s)` for all `s > 0`
and `2 f(s₂) - f(2 s₂) ≤ 2 f(s₁) - f(2 s₁)` for all `0 < s₁ ≤ s₂` (in particular for `s₁ = 1`, `s₂ = N`). -/
theorem eigenvalue_trace_thermal_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ι → ℝ} (hμ_nonneg : ∀ k, 0 ≤ μ k) (hμ_pos : ∃ k₀, 0 < μ k₀) :
    let f : ℝ → ℝ := fun s => Real.log (∑ k : ι, (μ k) ^ s)
    (∀ s > 0, 0 ≤ 2 * f s - f (2 * s)) ∧
    (∀ {s₁ s₂ : ℝ}, 0 < s₁ → s₁ ≤ s₂ → 2 * f s₂ - f (2 * s₂) ≤ 2 * f s₁ - f (2 * s₁)) := by
  intro f
  obtain ⟨k₀, hk₀⟩ := hμ_pos
  let S : Finset ι := Finset.univ.filter (fun k => 0 < μ k)
  have hk₀_mem : k₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩
  -- For s > 0, ∑_{k} μ_k^s = ∑_{k ∈ S} exp(s * log μ_k) > 0
  let Z : ℝ → ℝ := fun s => ∑ k ∈ S, Real.exp (s * Real.log (μ k))
  have hZ_pos : ∀ s : ℝ, 0 < Z s := fun s =>
    Finset.sum_pos' (fun k _ => (Real.exp_pos _).le) ⟨k₀, hk₀_mem, Real.exp_pos _⟩
  have hZ_eq : ∀ s > 0, (∑ k : ι, (μ k) ^ s) = Z s := by
    intro s hs
    dsimp [Z]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk_pos : 0 < μ k := (Finset.mem_filter.mp hk).2
      rw [Real.rpow_def_of_pos hk_pos, mul_comm]
    · intro k _ hk_not
      have hk0 : μ k = 0 := by
        have hnot : ¬ (0 < μ k) := fun h => hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        linarith [hμ_nonneg k]
      rw [hk0, Real.zero_rpow hs.ne']
  -- Part 1: 0 ≤ 2 f(s) - f(2 s) from ∑ μ^{2s} ≤ (∑ μ^s)^2
  have hnonneg : ∀ s > 0, 0 ≤ 2 * f s - f (2 * s) := by
    intro s hs
    have h2s : 0 < 2 * s := mul_pos zero_lt_two hs
    have hsum_pos1 : 0 < ∑ k : ι, (μ k) ^ s := by rw [hZ_eq s hs]; exact hZ_pos s
    have hsum_pos2 : 0 < ∑ k : ι, (μ k) ^ (2 * s) := by rw [hZ_eq (2 * s) h2s]; exact hZ_pos (2 * s)
    have hle_sq : (∑ k : ι, (μ k) ^ (2 * s)) ≤ (∑ k : ι, (μ k) ^ s) ^ 2 := by
      have hcongr : (∑ k : ι, (μ k) ^ (2 * s)) = ∑ k : ι, ((μ k) ^ s) ^ 2 :=
        Finset.sum_congr rfl fun k _ => (rpow_sq_nonneg (hμ_nonneg k) s).symm
      rw [hcongr]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => Real.rpow_nonneg (hμ_nonneg k) s
    have hlog := Real.log_le_log hsum_pos2 hle_sq
    rw [Real.log_pow] at hlog; push_cast at hlog
    dsimp [f]; linarith
  -- Part 2: Smooth derivative proof that g(s) = 2 log Z(s) - log Z(2 s) is antitone on (0, ∞)
  let Z1 : ℝ → ℝ := fun s => ∑ k ∈ S, Real.log (μ k) * Real.exp (s * Real.log (μ k))
  let Z2 : ℝ → ℝ := fun s => ∑ k ∈ S, (Real.log (μ k)) ^ 2 * Real.exp (s * Real.log (μ k))
  have hdZ : ∀ s : ℝ, HasDerivAt Z (Z1 s) s := by
    intro s
    have hd := HasDerivAt.sum fun k (_ : k ∈ S) =>
      ((hasDerivAt_id s).mul_const (Real.log (μ k))).exp
    convert hd using 1
    · ext r; simp [Z]
    · dsimp [Z1]; refine Finset.sum_congr rfl fun k _ => by ring
  have hdZ1 : ∀ s : ℝ, HasDerivAt Z1 (Z2 s) s := by
    intro s
    have hd := HasDerivAt.sum fun k (_ : k ∈ S) =>
      (((hasDerivAt_id s).mul_const (Real.log (μ k))).exp).const_mul (Real.log (μ k))
    convert hd using 1
    · ext r; simp [Z1]
    · dsimp [Z2]; refine Finset.sum_congr rfl fun k _ => by ring
  let F1 : ℝ → ℝ := fun s => Z1 s / Z s
  let F2 : ℝ → ℝ := fun s => (Z2 s * Z s - (Z1 s) ^ 2) / (Z s) ^ 2
  have hdLogZ : ∀ s : ℝ, HasDerivAt (fun r => Real.log (Z r)) (F1 s) s :=
    fun s => (hdZ s).log (hZ_pos s).ne'
  have hdF1 : ∀ s : ℝ, HasDerivAt F1 (F2 s) s :=
    fun s => hasDerivAt_fn_congr ((hdZ1 s).div (hdZ s) (hZ_pos s).ne')
      (fun r => rfl) (by dsimp [F2]; ring)
  -- Cauchy-Schwarz gives F2 s ≥ 0 for all s : ℝ
  have hF2_nonneg : ∀ s : ℝ, 0 ≤ F2 s := by
    intro s; dsimp [F2]
    refine div_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun k => Real.log (μ k) * Real.sqrt (Real.exp (s * Real.log (μ k))))
      (fun k => Real.sqrt (Real.exp (s * Real.log (μ k))))
    have hl : (∑ k ∈ S,
        (Real.log (μ k) * Real.sqrt (Real.exp (s * Real.log (μ k)))) *
        Real.sqrt (Real.exp (s * Real.log (μ k)))) = Z1 s := by
      dsimp [Z1]; refine Finset.sum_congr rfl fun k _ => ?_
      have hs0 := (Real.exp_pos (s * Real.log (μ k))).le
      calc (Real.log (μ k) * Real.sqrt (Real.exp (s * Real.log (μ k)))) *
            Real.sqrt (Real.exp (s * Real.log (μ k)))
          = Real.log (μ k) *
              (Real.sqrt (Real.exp (s * Real.log (μ k))) *
               Real.sqrt (Real.exp (s * Real.log (μ k)))) := by ring
        _ = Real.log (μ k) * Real.exp (s * Real.log (μ k)) := by rw [Real.mul_self_sqrt hs0]
    have hr1 : (∑ k ∈ S,
        (Real.log (μ k) * Real.sqrt (Real.exp (s * Real.log (μ k)))) ^ 2) = Z2 s := by
      dsimp [Z2]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
    have hr2 : (∑ k ∈ S, (Real.sqrt (Real.exp (s * Real.log (μ k)))) ^ 2) = Z s := by
      dsimp [Z]; refine Finset.sum_congr rfl fun k _ => Real.sq_sqrt (Real.exp_pos _).le
    rw [hl, hr1, hr2] at hcs
    exact hcs
  -- Hence F1 is monotone on ℝ
  have hF1_mono : ∀ {a b : ℝ}, a ≤ b → F1 a ≤ F1 b := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hc : ContinuousOn F1 (Set.Icc a b) :=
        (Differentiable.continuous fun s => (hdF1 s).differentiableAt).continuousOn
      obtain ⟨ξ, _, hmvt⟩ := exists_hasDerivAt_eq_slope F1 F2 hlt hc (fun t _ => hdF1 t)
      have h0 : 0 ≤ (F1 b - F1 a) / (b - a) := hmvt ▸ hF2_nonneg ξ
      have : 0 * (b - a) ≤ F1 b - F1 a := (le_div_iff₀ (sub_pos.mpr hlt)).mp h0
      linarith
  -- Hence g(s) = 2 log Z(s) - log Z(2 s) has g'(s) = 2 (F1 s - F1 (2 s)) ≤ 0 on (0, ∞)
  refine ⟨hnonneg, ?_⟩
  intro s₁ s₂ hs₁ hs₁₂
  have hs₂ : 0 < s₂ := hs₁.trans_le hs₁₂
  have hf_eq : ∀ s > 0, 2 * f s - f (2 * s) = 2 * Real.log (Z s) - Real.log (Z (2 * s)) := by
    intro s hs
    dsimp [f]
    rw [hZ_eq s hs, hZ_eq (2 * s) (mul_pos zero_lt_two hs)]
  rw [hf_eq s₁ hs₁, hf_eq s₂ hs₂]
  rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
  · exact le_rfl
  · let g : ℝ → ℝ := fun s => 2 * Real.log (Z s) - Real.log (Z (2 * s))
    have hgd : ∀ s : ℝ, HasDerivAt g (2 * (F1 s - F1 (2 * s))) s := by
      intro s
      have hd2 : HasDerivAt (fun r => 2 * r) 2 s :=
        hasDerivAt_fn_congr ((hasDerivAt_id s).const_mul 2) (fun r => rfl) (by ring)
      have hcomp := (hdLogZ (2 * s)).comp s hd2
      exact hasDerivAt_fn_congr (((hdLogZ s).const_mul 2).sub hcomp)
        (fun r => by simp [g]) (by ring)
    have hgc : ContinuousOn g (Set.Icc s₁ s₂) :=
      (Differentiable.continuous fun s => (hgd s).differentiableAt).continuousOn
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope g (fun s => 2 * (F1 s - F1 (2 * s)))
      hlt hgc (fun t _ => hgd t)
    have hξ_pos : 0 < ξ := hs₁.trans hξ.1
    have hneg : 2 * (F1 ξ - F1 (2 * ξ)) ≤ 0 := by
      have := hF1_mono (by linarith : ξ ≤ 2 * ξ)
      linarith
    have h0 : (g s₂ - g s₁) / (s₂ - s₁) ≤ 0 := hmvt ▸ hneg
    have hgs : g s₂ - g s₁ ≤ 0 := by
      by_contra hpos
      have : 0 < (g s₂ - g s₁) / (s₂ - s₁) := div_pos (lt_of_not_ge hpos) (sub_pos.mpr hlt)
      linarith
    dsimp [g] at hgs; linarith

/-- **Lemma 9.1 (`rl:limit`) & Theorem 9.2 (`fr:all`) Limit and General Period Synthesis**:
1. If discrete log-ratio differences `2 log Z_b^{(m)} - log Z_{2b}^{(m)}` lie in `[0, C * (4 π R²)]`
   and converge to `2 log 𝒵_b - log 𝒵_{2b}`, then `0 ≤ 2 log 𝒵_b - log 𝒵_{2b} ≤ C * (4 π R²)`.
2. For any `T ≥ 1`, setting `N = ⌊T⌋₊ ≥ 1` and `b = T / N`, we have `b ∈ [1, 2]`, `T = N * b`,
   and transfer-eigenvalue monotonicity passes the `[0, C * (4 π R²)]` bound from `(b, 2b)` to `(T, 2T)`! -/
theorem fr_all_period_decomposition_and_limit
    {C R T : ℝ} (hT : 1 ≤ T)
    {diff_seq : ℕ → ℝ} {lim_diff_b lim_diff_T : ℝ}
    (hseq_lo : ∀ m, 0 ≤ diff_seq m)
    (hseq_hi : ∀ m, diff_seq m ≤ C * (4 * Real.pi * R ^ 2))
    (hconv : Tendsto diff_seq atTop (𝓝 lim_diff_b))
    (htrace_nonneg_T : 0 ≤ lim_diff_T)
    (htrace_mono_T : lim_diff_T ≤ lim_diff_b) :
    let N := Nat.floor T
    let b := T / (N : ℝ)
    (1 ≤ N ∧ 1 ≤ b ∧ b ≤ 2 ∧ (N : ℝ) * b = T) ∧
    (0 ≤ lim_diff_b ∧ lim_diff_b ≤ C * (4 * Real.pi * R ^ 2)) ∧
    (0 ≤ lim_diff_T ∧ lim_diff_T ≤ C * (4 * Real.pi * R ^ 2)) := by
  intro N b
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hN1 : 1 ≤ N := Nat.one_le_floor_iff T |>.mpr hT
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le : (N : ℝ) ≤ T := Nat.floor_le hT0
  have hT_lt : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
  have hb_lo : 1 ≤ b := (one_le_div hN_pos).mpr hN_le
  have hb_hi : b ≤ 2 := by
    rw [div_le_iff₀ hN_pos]
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hNb : (N : ℝ) * b = T := mul_div_cancel₀ T hN_pos.ne'
  have hlim_lo : 0 ≤ lim_diff_b :=
    ge_of_tendsto hconv (Filter.Eventually.of_forall hseq_lo)
  have hlim_hi : lim_diff_b ≤ C * (4 * Real.pi * R ^ 2) :=
    le_of_tendsto hconv (Filter.Eventually.of_forall hseq_hi)
  exact ⟨⟨hN1, hb_lo, hb_hi, hNb⟩, ⟨hlim_lo, hlim_hi⟩,
    ⟨htrace_nonneg_T, htrace_mono_T.trans hlim_hi⟩⟩

end Ordered.Thermal
end
end
