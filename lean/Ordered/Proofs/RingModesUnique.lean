-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesLine

/-!
# Uniqueness of the massive line inverse
Project a bounded
homogeneous solution onto each real spatial mode and use its spectral gap.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Finset Set

private theorem scalar_unique {a : ℝ} (ha : 2 < a) (v : ℤ → ℝ)
    (hb : ∀ p, |v p| ≤ ⨆ j, |v j|)
    (he : ∀ p, a * v p = v (p+1) + v (p-1)) (p : ℤ) : v p = 0 := by
  let B := ⨆ j, |v j|
  have ha' : 0 < a := by linarith
  have hu : B ≤ (B+B) / a := by
    apply ciSup_le
    intro j
    rw [le_div_iff₀ ha', mul_comm, ← abs_of_pos ha', ← abs_mul, he]
    exact (abs_add_le ..).trans (add_le_add (hb _) (hb _))
  have h₁ : |v p| ≤ B := hb _
  have hh := (le_div_iff₀ ha').mp hu
  by_contra hn
  nlinarith [(abs_pos.mpr hn).trans_le h₁]

/-- The mass-one product graph source equation on the full time line.
The spatial part of the left side includes 1. -/
def IsLineInverse {ι : Type} [Fintype ι] (G : Mesh ι) (e : ℝ) (K : ℤ → ι → ι → ℝ) : Prop :=
  (∀ x y, ∃ B, ∀ p, |K p x y| ≤ B) ∧
  ∀ p x y, G.op (K p x) y + (2*K p x y - K (p+1) x y - K (p-1) x y) / e^2 =
    if p = 0 then G.delta x y / e else 0

variable {n m : ℕ} [NeZero m] {R e : ℝ} (hR : 0 < R) (hn : 2 ≤ n)

theorem isLineInverse (m : ℕ) [NeZero m] (he : 0 < e) :
    IsLineInverse (sphere R n m) e (green hR hn e) := by
  refine ⟨fun x y => ?_, green_equation hR hn he⟩
  have hs := (summable_green hR hn he x y).norm
  exact ⟨_, fun p => by simpa using hs.le_tsum p (fun _ _ => norm_nonneg _)⟩

theorem line_unique {K : ℤ → Sites n m → Sites n m → ℝ} (he : 0 < e)
    (hK : IsLineInverse (sphere R n m) e K) : K = green hR hn e := by
  let G := sphere R n m
  let H := green hR hn (m := m) e
  have hH := isLineInverse hR hn m he
  funext p x
  let f (j : ℤ) := K j x - H j x
  have hf (j : ℤ) : (2:ℝ) • f j + (e^2) • (G.op (f j)) = f (j+1) + f (j-1) := by
    funext y
    have hk := hK.2 j x y
    have hh : G.op (H j x) y + (2*H j x y - H (j+1) x y - H (j-1) x y) / e^2 =
        if j = 0 then G.delta x y / e else 0 := hH.2 j x y
    have hc := hk.trans hh.symm
    change G.op (K j x) y + _ = _ at hc
    field_simp at hc
    simp only [f, Pi.smul_apply, map_sub, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    linarith
  choose b hb using hK.1 x
  choose c hc using hH.1 x
  let T := transform hR hn m
  have hz : T (f p) = 0 := by
    funext α
    let u := fun j => T (f j) α
    let Z := fun y => |G.w y * vector hR hn α y| * (b y + c y)
    have hu : ∀ j, |u j| ≤ ∑ y, Z y := by
      intro j
      change |∑ y, G.w y * vector hR hn α y * f j y| ≤ _
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add (hb y j) (hc y j))) (abs_nonneg _)
    have hω := frequency_pos hR hn α
    apply scalar_unique (a := 2 + e^2 * frequency hR hn α ^ 2)
      (by exact lt_add_of_pos_right _ (by positivity)) u
      (fun j => le_ciSup ⟨_, forall_mem_range.mpr hu⟩ j) _ p
    intro j
    have hi := congrFun (congrArg T (hf j)) α
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hi
    have hd : T (G.op (f j)) α = frequency hR hn α ^ 2 * T (f j) α :=
      diagonalize hR hn _ _
    rw [hd] at hi
    unfold u
    linarith
  have hf0 := T.injective (hz.trans (map_zero T).symm)
  exact sub_eq_zero.mp hf0

end Ordered.RingModes
