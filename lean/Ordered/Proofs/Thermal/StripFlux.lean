-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Thermal.Foundations
public import Ordered.Proofs.Thermal.PairBootstrap
public import Ordered.Proofs.Thermal.ProductGraph

@[expose] public section
noncomputable section
namespace Ordered.Thermal

open scoped BigOperators

/-! ### Lemma 7.1 (`fr:loss`): Prediction + Midpoint Reflection Positivity Reduction -/

/-- Single-predictor step of Lemma 7.1 (`fr:loss`): given midpoint reflection Cauchy-Schwarz
`E_F0^2 ≤ Γ(x, θ₀ x) E_F02` and `E_Fd^2 ≤ Γ(x, θ_d x) E_Fd2`, Griffiths cross-positivity
`E_F02 + E_Fd2 ≤ E_F2` (`E[F₀ F_d] ≥ 0`), high-mass bound `|Γ - C_free_ker| ≤ 1`, and
circular free decay `C_free_ker(x, θ₀ x) ≤ C_free / t`, `C_free_ker(x, θ_d x) ≤ C_free / (d - t)`
for `0 < t < d ≤ 1`, every predictor ratio `(E_F0 + E_Fd)^2 / E_F2` is at most
`2 (C_free + 1) / min t (d - t)`. -/
theorem fr_loss_predictor_ratio_le
    {t d C_free Γ_0 Γ_d C_0 C_d E_F0 E_Fd E_F02 E_Fd2 E_F2 : ℝ}
    (ht0 : 0 < t) (htd : t < d) (hd1 : d ≤ 1) (hCfree : 0 ≤ C_free)
    (hdiff0 : |Γ_0 - C_0| ≤ 1) (hdiffd : |Γ_d - C_d| ≤ 1)
    (hfree0 : C_0 ≤ C_free / t) (hfreed : C_d ≤ C_free / (d - t))
    (hF02_nonneg : 0 ≤ E_F02) (hFd2_nonneg : 0 ≤ E_Fd2) (hF2_pos : 0 < E_F2)
    (href0 : E_F0 ^ 2 ≤ Γ_0 * E_F02)
    (hrefd : E_Fd ^ 2 ≤ Γ_d * E_Fd2)
    (hgriff : E_F02 + E_Fd2 ≤ E_F2) :
    (E_F0 + E_Fd) ^ 2 / E_F2 ≤ (2 * (C_free + 1)) / min t (d - t) := by
  have hdt0 : 0 < d - t := sub_pos.mpr htd
  have hmin_pos : 0 < min t (d - t) := lt_min ht0 hdt0
  have ht1 : t ≤ 1 := htd.le.trans hd1
  have hdt1 : d - t ≤ 1 := by linarith
  have hΓ0_le : Γ_0 ≤ (C_free + 1) / min t (d - t) := by
    have h1 : Γ_0 ≤ C_0 + 1 := by have := (abs_le.mp hdiff0).2; linarith
    have h2 : (1 : ℝ) ≤ 1 / t := (one_le_div ht0).mpr ht1
    have h3 : Γ_0 ≤ (C_free + 1) / t := by
      calc Γ_0 ≤ C_free / t + 1 := by linarith
        _ ≤ C_free / t + 1 / t := by linarith
        _ = (C_free + 1) / t := by ring
    refine h3.trans ?_
    rw [div_le_div_iff₀ ht0 hmin_pos]
    exact mul_le_mul_of_nonneg_left (min_le_left t (d - t)) (by linarith)
  have hΓd_le : Γ_d ≤ (C_free + 1) / min t (d - t) := by
    have h1 : Γ_d ≤ C_d + 1 := by have := (abs_le.mp hdiffd).2; linarith
    have h2 : (1 : ℝ) ≤ 1 / (d - t) := (one_le_div hdt0).mpr hdt1
    have h3 : Γ_d ≤ (C_free + 1) / (d - t) := by
      calc Γ_d ≤ C_free / (d - t) + 1 := by linarith
        _ ≤ C_free / (d - t) + 1 / (d - t) := by linarith
        _ = (C_free + 1) / (d - t) := by ring
    refine h3.trans ?_
    rw [div_le_div_iff₀ hdt0 hmin_pos]
    exact mul_le_mul_of_nonneg_left (min_le_right t (d - t)) (by linarith)
  have hsq : (E_F0 + E_Fd) ^ 2 ≤ ((2 * (C_free + 1)) / min t (d - t)) * E_F2 := by
    calc (E_F0 + E_Fd) ^ 2
        ≤ 2 * E_F0 ^ 2 + 2 * E_Fd ^ 2 := by nlinarith [sq_nonneg (E_F0 - E_Fd)]
      _ ≤ 2 * (Γ_0 * E_F02) + 2 * (Γ_d * E_Fd2) := by linarith
      _ ≤ 2 * (((C_free + 1) / min t (d - t)) * E_F02) +
            2 * (((C_free + 1) / min t (d - t)) * E_Fd2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΓ0_le hF02_nonneg) zero_le_two)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΓd_le hFd2_nonneg) zero_le_two)
      _ = ((2 * (C_free + 1)) / min t (d - t)) * (E_F02 + E_Fd2) := by ring
      _ ≤ ((2 * (C_free + 1)) / min t (d - t)) * E_F2 :=
          mul_le_mul_of_nonneg_left hgriff (div_nonneg (by linarith) hmin_pos.le)
  exact (div_le_iff₀ hF2_pos).mpr hsq

/-- **Lemma 7.1 (`fr_loss`)**: Combining the quadratic prediction inequality (`[Z, (A.4)]`) with
`fr_loss_predictor_ratio_le` yields `0 ≤ Γ(x,x) - G(x,x) ≤ 2 (C_free + 1) / min t (d - t)`. -/
theorem fr_loss
    {t d C_free Γ_xx G_xx : ℝ}
    (ht0 : 0 < t) (htd : t < d) (hd1 : d ≤ 1) (hCfree : 0 ≤ C_free)
    (hG_le_Γ : G_xx ≤ Γ_xx)
    (hpred : ∀ B : ℝ,
      (∀ (Γ_0 Γ_d C_0 C_d E_F0 E_Fd E_F02 E_Fd2 E_F2 : ℝ),
        |Γ_0 - C_0| ≤ 1 → |Γ_d - C_d| ≤ 1 →
        C_0 ≤ C_free / t → C_d ≤ C_free / (d - t) →
        0 ≤ E_F02 → 0 ≤ E_Fd2 → 0 < E_F2 →
        E_F0 ^ 2 ≤ Γ_0 * E_F02 → E_Fd ^ 2 ≤ Γ_d * E_Fd2 →
        E_F02 + E_Fd2 ≤ E_F2 →
        (E_F0 + E_Fd) ^ 2 / E_F2 ≤ B) →
      Γ_xx - G_xx ≤ B) :
    0 ≤ Γ_xx - G_xx ∧ Γ_xx - G_xx ≤ (2 * (C_free + 1)) / min t (d - t) := by
  refine ⟨sub_nonneg.mpr hG_le_Γ, hpred _ ?_⟩
  intro Γ_0 Γ_d C_0 C_d E_F0 E_Fd E_F02 E_Fd2 E_F2
    hd0 hdd hf0 hfd h02 hd2 h2pos hr0 hrd hgr
  exact fr_loss_predictor_ratio_le ht0 htd hd1 hCfree hd0 hdd hf0 hfd h02 hd2 h2pos hr0 hrd hgr

/-! ### Algebraic Comparisons and Strip Potential / Jump Estimates `(7.1 / fr:stripest)` -/

/-- Pointwise quadratic comparison used in `(7.1 / fr:stripest)`: for `γ, c ≥ 0` with `γ - c ≤ 1`,
`γ^2 ≤ 4 c^2 + 2 γ`. -/
lemma gamma_sq_le_four_c_sq_add_two {γ c : ℝ} (hγ : 0 ≤ γ) (_hc : 0 ≤ c) (hdiff : γ - c ≤ 1) :
    γ ^ 2 ≤ 4 * c ^ 2 + 2 * γ := by
  by_cases h : γ ≤ 2 * c
  · have h1 : γ ^ 2 ≤ (2 * c) ^ 2 := pow_le_pow_left₀ hγ h 2
    linarith
  · have hlt : γ < 2 := by linarith
    have h2 : γ ^ 2 ≤ 2 * γ := by nlinarith
    nlinarith [sq_nonneg c]

/-- Pointwise cubic comparison used in `(7.1 / fr:stripest)`: for `γ, c ≥ 0` with `γ - c ≤ 1`,
`γ^3 ≤ 8 c^3 + 4 γ`. -/
lemma gamma_cube_le_eight_c_cube_add_four {γ c : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hdiff : γ - c ≤ 1) :
    γ ^ 3 ≤ 8 * c ^ 3 + 4 * γ := by
  by_cases h : γ ≤ 2 * c
  · have h1 : γ ^ 3 ≤ (2 * c) ^ 3 := pow_le_pow_left₀ hγ h 3
    have h2 : (2 * c) ^ 3 = 8 * c ^ 3 := by ring
    linarith
  · have hlt : γ < 2 := by linarith
    have h2 : γ ^ 2 ≤ 4 := by nlinarith
    have h3 : γ ^ 3 ≤ 4 * γ := by nlinarith
    have hc3 : 0 ≤ c ^ 3 := pow_nonneg hc 3
    linarith

section StripOperator

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Time coordinate `t_k = (k + 1) ε` of interior strip row `k : Fin (M - 1)`. -/
def stripTime (M : ℕ) (ε : ℝ) (k : Fin (M - 1)) : ℝ :=
  ((k.1 + 1 : ℕ) : ℝ) * ε

/-- Nonnegative jump kernel `K(x,z) = 96 λ_x λ_z G(x,z)^3` on the strip `D = Fin (M - 1) × I`. -/
def stripJumpKer {M : ℕ} (lam : I → ℝ)
    (G : (Fin (M - 1) × I) → (Fin (M - 1) × I) → ℝ)
    (x z : Fin (M - 1) × I) : ℝ :=
  96 * lam x.2 * lam z.2 * (G x z) ^ 3

/-- Effective potential `V(x) = r_{b,v}(x) + 12 λ_x G(x,x) - ∫_D K(x,z) dz` on the strip `D`. -/
def stripPot {M : ℕ} (r_bv lam : I → ℝ)
    (G : (Fin (M - 1) × I) → (Fin (M - 1) × I) → ℝ)
    (ε : ℝ) (w : I → ℝ) (x : Fin (M - 1) × I) : ℝ :=
  r_bv x.2 + 12 * lam x.2 * G x x -
    ∑ z : Fin (M - 1) × I, (ε * w z.2) * stripJumpKer lam G x z

/-- Strip linear operator `ℒ f(x)` acting on functions `f : Fin (M + 1) × I → ℝ` defined on the
closed strip `0 ≤ m ≤ M` (`t = m ε`) and evaluated at interior sites `x = (k, i) ∈ Fin (M - 1) × I`
(corresponding to row `m = k + 1`). -/
def stripOp {M : ℕ} (hM : 2 ≤ M) (L_x : I → I → ℝ) (r_bv lam : I → ℝ)
    (G : (Fin (M - 1) × I) → (Fin (M - 1) × I) → ℝ)
    (ε : ℝ) (w : I → ℝ)
    (f : Fin (M + 1) × I → ℝ) (x : Fin (M - 1) × I) : ℝ :=
  let mMid : Fin (M + 1) := ⟨x.1.1 + 1, by omega⟩
  let mNext : Fin (M + 1) := ⟨x.1.1 + 2, by omega⟩
  let mPrev : Fin (M + 1) := ⟨x.1.1, by omega⟩
  matAct L_x (fun j => f (mMid, j)) x.2 -
  ((f (mNext, x.2) + f (mPrev, x.2) - 2 * f (mMid, x.2)) / ε ^ 2) +
  (∑ z : Fin (M - 1) × I, (ε * w z.2) * stripJumpKer lam G x z *
    (f (mMid, x.2) - f (⟨z.1.1 + 1, by omega⟩, z.2))) +
  stripPot r_bv lam G ε w x * f (mMid, x.2)

lemma stripOp_linear {M : ℕ} (hM : 2 ≤ M) (L_x : I → I → ℝ) (r_bv lam : I → ℝ)
    (G : (Fin (M - 1) × I) → (Fin (M - 1) × I) → ℝ)
    (ε : ℝ) (w : I → ℝ) (a b : ℝ) (f g : Fin (M + 1) × I → ℝ) (x : Fin (M - 1) × I) :
    stripOp hM L_x r_bv lam G ε w (fun p => a * f p + b * g p) x =
      a * stripOp hM L_x r_bv lam G ε w f x + b * stripOp hM L_x r_bv lam G ε w g x := by
  unfold stripOp matAct
  dsimp only
  have h1 : (∑ y, L_x x.2 y * (a * f (⟨x.1.1 + 1, by omega⟩, y) + b * g (⟨x.1.1 + 1, by omega⟩, y))) =
      a * (∑ y, L_x x.2 y * f (⟨x.1.1 + 1, by omega⟩, y)) +
      b * (∑ y, L_x x.2 y * g (⟨x.1.1 + 1, by omega⟩, y)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  have h2 : (∑ z : Fin (M - 1) × I, (ε * w z.2) * stripJumpKer lam G x z *
      ((a * f (⟨x.1.1 + 1, by omega⟩, x.2) + b * g (⟨x.1.1 + 1, by omega⟩, x.2)) -
       (a * f (⟨z.1.1 + 1, by omega⟩, z.2) + b * g (⟨z.1.1 + 1, by omega⟩, z.2)))) =
      a * (∑ z : Fin (M - 1) × I, (ε * w z.2) * stripJumpKer lam G x z *
        (f (⟨x.1.1 + 1, by omega⟩, x.2) - f (⟨z.1.1 + 1, by omega⟩, z.2))) +
      b * (∑ z : Fin (M - 1) × I, (ε * w z.2) * stripJumpKer lam G x z *
        (g (⟨x.1.1 + 1, by omega⟩, x.2) - g (⟨z.1.1 + 1, by omega⟩, z.2))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [h1, h2]; ring

/-- **Strip Estimates `(7.1 / fr:stripest)`**:
From `(4.2 / fr:input)`, `(4.3 / fr:free)`, `(4.4 / fr:jump)`, `0 ≤ G ≤ Γ` on `D`, and Lemma 7.1
(`fr:loss`), deduce `V(x) ≥ v - C_V1 / min t (d - t)` and `∫_D K(x,z) |t - t_z|^{1/2} dz ≤ C_K2`. -/
theorem fr_strip_estimates
    {M N : ℕ} [NeZero N] (hM : 2 ≤ M)
    {ε d v lam_max C_L2 C_tjump C_loss : ℝ}
    {w lam r_bv : I → ℝ}
    {C_bv Γ : (ZMod N × I) → (ZMod N × I) → ℝ}
    {circDist : ZMod N → ZMod N → ℝ}
    {G : (Fin (M - 1) × I) → (Fin (M - 1) × I) → ℝ}
    {embedT : Fin (M - 1) → ZMod N}
    (hε : 0 < ε) (hd_eq : d = (M : ℝ) * ε) (hd_le1 : d ≤ 1) (hv : 1 ≤ v)
    (hw : ∀ i, 0 < w i)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam_max : ∀ i, lam i ≤ lam_max) (hlam_pos : 0 ≤ lam_max)
    (hembed_inj : Function.Injective embedT)
    (hembed_dist : ∀ k₁ k₂ : Fin (M - 1),
      |stripTime M ε k₁ - stripTime M ε k₂| = circDist (embedT k₁) (embedT k₂))
    (hr_ti : ∀ i : I, ∀ k : Fin (M - 1),
      r_bv i = v - 12 * lam i * C_bv (embedT k, i) (embedT k, i) +
        96 * lam i * ∑ y, prodWeight N ε w y * lam y.2 * (C_bv (embedT k, i) y) ^ 3)
    (hC_nonneg : ∀ x y, 0 ≤ C_bv x y)
    (hΓ_nonneg : ∀ x y, 0 ≤ Γ x y)
    (hG_nonneg : ∀ x z, 0 ≤ G x z)
    (hG_le_Γ : ∀ x z, G x z ≤ Γ (embedT x.1, x.2) (embedT z.1, z.2))
    (hinput_sup : ∀ x y, |Γ x y - C_bv x y| ≤ 1)
    (hinput_row : ∀ x, ∑ y, prodWeight N ε w y * Γ x y ≤ 2 / v)
    (hfree_L2 : ∀ x, wL2Sq (prodWeight N ε w) (C_bv x) ≤ C_L2)
    (hfree_jump : ∀ x,
      ∑ y, prodWeight N ε w y * (C_bv x y) ^ 3 * Real.sqrt (circDist x.1 y.1) ≤ C_tjump)
    (hloss : ∀ x : Fin (M - 1) × I,
      Γ (embedT x.1, x.2) (embedT x.1, x.2) - G x x ≤
        C_loss / min (stripTime M ε x.1) (d - stripTime M ε x.1)) :
    let C_per_V := 12 * lam_max + 288 * lam_max ^ 2 * (5 * max 0 C_L2 + 4)
    let C_V1 := C_per_V + 12 * lam_max * max 0 C_loss
    let C_K2 := 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8)
    (∀ x : Fin (M - 1) × I,
      v - C_V1 / min (stripTime M ε x.1) (d - stripTime M ε x.1) ≤
        stripPot r_bv lam G ε w x) ∧
    (∀ x : Fin (M - 1) × I,
      ∑ z : Fin (M - 1) × I, (ε * w z.2) * stripJumpKer lam G x z *
        Real.sqrt |stripTime M ε x.1 - stripTime M ε z.1| ≤ C_K2) := by
  intro C_per_V C_V1 C_K2
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  let emb : Fin (M - 1) × I → ZMod N × I := fun x => (embedT x.1, x.2)
  have hemb_inj : Function.Injective emb := by
    intro x₁ x₂ h
    have h1 : embedT x₁.1 = embedT x₂.1 := congrArg Prod.fst h
    have h2 : (emb x₁).2 = (emb x₂).2 := congrArg Prod.snd h
    exact Prod.ext (hembed_inj h1) h2
  have htime_bounds : ∀ k : Fin (M - 1),
      0 < stripTime M ε k ∧ stripTime M ε k < d ∧
      0 < min (stripTime M ε k) (d - stripTime M ε k) ∧
      min (stripTime M ε k) (d - stripTime M ε k) ≤ 1 := by
    intro k
    unfold stripTime
    have hk1 : (1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k.1))
    have hk2 : ((k.1 + 1 : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : k.1 + 1 < M)
    have ht0 : 0 < ((k.1 + 1 : ℕ) : ℝ) * ε := mul_pos (by linarith) hε
    have htd : ((k.1 + 1 : ℕ) : ℝ) * ε < d := by rw [hd_eq]; exact mul_lt_mul_of_pos_right hk2 hε
    refine ⟨ht0, htd, lt_min ht0 (sub_pos.mpr htd), (min_le_left _ _).trans (htd.le.trans hd_le1)⟩
  have hΓ_L2 : ∀ X : ZMod N × I, wL2Sq (prodWeight N ε w) (Γ X) ≤ 4 * max 0 C_L2 + 4 := by
    intro X
    calc wL2Sq (prodWeight N ε w) (Γ X)
        ≤ ∑ y, prodWeight N ε w y * (4 * (C_bv X y) ^ 2 + 2 * Γ X y) := by
          unfold wL2Sq
          refine Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left
              (gamma_sq_le_four_c_sq_add_two (hΓ_nonneg X y) (hC_nonneg X y)
                ((le_abs_self _).trans (hinput_sup X y)))
              (prodWeight_pos hε hw y).le
      _ = 4 * wL2Sq (prodWeight N ε w) (C_bv X) + 2 * ∑ y, prodWeight N ε w y * Γ X y := by
          unfold wL2Sq; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ 4 * max 0 C_L2 + 2 * (2 / v) := by
          have h1 := (hfree_L2 X).trans (le_max_right 0 C_L2)
          linarith [hinput_row X]
      _ ≤ 4 * max 0 C_L2 + 4 := by
          have : 2 / v ≤ 2 := (div_le_iff₀ hv0).mpr (by linarith)
          linarith
  -- Helper: sum of nonnegative terms over strip embeds ≤ sum over full circle
  have hsub_circle : ∀ f : ZMod N × I → ℝ, (∀ y, 0 ≤ f y) →
      (∑ z : Fin (M - 1) × I, f (emb z)) ≤ ∑ y : ZMod N × I, f y := by
    intro f hf
    rw [← Finset.sum_image (f := f) (g := emb) (fun _ _ _ _ h => hemb_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hf y
  refine ⟨?_, ?_⟩
  · intro x
    let ρ := min (stripTime M ε x.1) (d - stripTime M ε x.1)
    have hρ_pos : 0 < ρ := (htime_bounds x.1).2.2.1
    have hρ_le1 : ρ ≤ 1 := (htime_bounds x.1).2.2.2
    -- Upper bound strip jump integral by periodic Γ^3 integral
    have hK_le_Γ : (∑ z : Fin (M - 1) × I, (ε * w z.2) * stripJumpKer lam G x z) ≤
        96 * lam x.2 * ∑ y : ZMod N × I, prodWeight N ε w y * lam y.2 * (Γ (emb x) y) ^ 3 := by
      unfold stripJumpKer
      have h1 : (∑ z : Fin (M - 1) × I, (ε * w z.2) * (96 * lam x.2 * lam z.2 * (G x z) ^ 3)) ≤
          96 * lam x.2 * ∑ z : Fin (M - 1) × I,
            prodWeight N ε w (emb z) * lam (emb z).2 * (Γ (emb x) (emb z)) ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        unfold prodWeight; dsimp [emb]
        have hg3 : (G x z) ^ 3 ≤ (Γ (emb x) (emb z)) ^ 3 :=
          pow_le_pow_left₀ (hG_nonneg x z) (hG_le_Γ x z) 3
        have hc0 : 0 ≤ (ε * w z.2) * (96 * lam x.2 * lam z.2) :=
          mul_nonneg (mul_nonneg hε.le (hw z.2).le)
            (mul_nonneg (mul_nonneg (by norm_num) (hlam0 x.2)) (hlam0 z.2))
        calc (ε * w z.2) * (96 * lam x.2 * lam z.2 * (G x z) ^ 3)
            = ((ε * w z.2) * (96 * lam x.2 * lam z.2)) * (G x z) ^ 3 := by ring
          _ ≤ ((ε * w z.2) * (96 * lam x.2 * lam z.2)) * (Γ (emb x) (emb z)) ^ 3 :=
              mul_le_mul_of_nonneg_left hg3 hc0
          _ = 96 * lam x.2 * (ε * w z.2 * lam z.2 * (Γ (emb x) (emb z)) ^ 3) := by ring
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (hlam0 x.2)))
      exact hsub_circle (fun y => prodWeight N ε w y * lam y.2 * (Γ (emb x) y) ^ 3) fun y =>
        mul_nonneg (mul_nonneg (prodWeight_pos hε hw y).le (hlam0 y.2))
          (pow_nonneg (hΓ_nonneg _ y) 3)
    -- Periodic expression differs from v by at most C_per_V
    have hper_diff : v - C_per_V ≤
        r_bv x.2 + 12 * lam x.2 * Γ (emb x) (emb x) -
        96 * lam x.2 * ∑ y : ZMod N × I, prodWeight N ε w y * lam y.2 * (Γ (emb x) y) ^ 3 := by
      rw [hr_ti x.2 x.1]
      have hdiag : - lam_max ≤ lam x.2 * (Γ (emb x) (emb x) - C_bv (emb x) (emb x)) := by
        have h1 : -1 ≤ Γ (emb x) (emb x) - C_bv (emb x) (emb x) :=
          (abs_le.mp (hinput_sup (emb x) (emb x))).1
        have h2 : - lam x.2 ≤ lam x.2 * (Γ (emb x) (emb x) - C_bv (emb x) (emb x)) := by
          nlinarith [hlam0 x.2]
        linarith [hlam_max x.2]
      have hcube : 96 * lam x.2 *
          ((∑ y, prodWeight N ε w y * lam y.2 * (Γ (emb x) y) ^ 3) -
           (∑ y, prodWeight N ε w y * lam y.2 * (C_bv (emb x) y) ^ 3)) ≤
          288 * lam_max ^ 2 * (5 * max 0 C_L2 + 4) := by
        rw [← Finset.sum_sub_distrib]
        have hsum_le : (∑ y : ZMod N × I,
            (prodWeight N ε w y * lam y.2 * (Γ (emb x) y) ^ 3 -
             prodWeight N ε w y * lam y.2 * (C_bv (emb x) y) ^ 3)) ≤
            3 * lam_max * (wL2Sq (prodWeight N ε w) (Γ (emb x)) +
              wL2Sq (prodWeight N ε w) (C_bv (emb x))) := by
          unfold wL2Sq
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          let a := Γ (emb x) y
          let c := C_bv (emb x) y
          have ha0 : 0 ≤ a := hΓ_nonneg _ _
          have hc0 : 0 ≤ c := hC_nonneg _ _
          have hcub : |a ^ 3 - c ^ 3| ≤ 3 * (a ^ 2 + c ^ 2) := by
            have hfac : a ^ 3 - c ^ 3 = (a - c) * (a ^ 2 + a * c + c ^ 2) := by ring
            have hp2 : 0 ≤ a ^ 2 + a * c + c ^ 2 := by nlinarith
            have hle3 : a ^ 2 + a * c + c ^ 2 ≤ 3 * (a ^ 2 + c ^ 2) := by
              nlinarith [sq_nonneg (a - c), sq_nonneg a, sq_nonneg c]
            rw [hfac, abs_mul, abs_of_nonneg hp2]
            calc |a - c| * (a ^ 2 + a * c + c ^ 2)
                ≤ 1 * (3 * (a ^ 2 + c ^ 2)) :=
                  mul_le_mul (hinput_sup (emb x) y) hle3 hp2 zero_le_one
              _ = 3 * (a ^ 2 + c ^ 2) := one_mul _
          have hw0 : 0 ≤ prodWeight N ε w y := (prodWeight_pos hε hw y).le
          calc prodWeight N ε w y * lam y.2 * a ^ 3 - prodWeight N ε w y * lam y.2 * c ^ 3
              = prodWeight N ε w y * lam y.2 * (a ^ 3 - c ^ 3) := by ring
            _ ≤ prodWeight N ε w y * lam y.2 * |a ^ 3 - c ^ 3| :=
                mul_le_mul_of_nonneg_left (le_abs_self (a ^ 3 - c ^ 3))
                  (mul_nonneg hw0 (hlam0 y.2))
            _ ≤ (prodWeight N ε w y * lam_max) * (3 * (a ^ 2 + c ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hlam_max y.2) hw0) hcub
                  (abs_nonneg _) (mul_nonneg hw0 hlam_pos)
            _ = 3 * lam_max * (prodWeight N ε w y * a ^ 2 + prodWeight N ε w y * c ^ 2) := by ring
        have hL2_tot : wL2Sq (prodWeight N ε w) (Γ (emb x)) +
            wL2Sq (prodWeight N ε w) (C_bv (emb x)) ≤ 5 * max 0 C_L2 + 4 := by
          have h1 := hΓ_L2 (emb x)
          have h2 := (hfree_L2 (emb x)).trans (le_max_right 0 C_L2)
          linarith
        have hsum_le' : (∑ y : ZMod N × I,
            (prodWeight N ε w y * lam y.2 * (Γ (emb x) y) ^ 3 -
             prodWeight N ε w y * lam y.2 * (C_bv (emb x) y) ^ 3)) ≤
            3 * lam_max * (5 * max 0 C_L2 + 4) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left hL2_tot (by positivity))
        calc 96 * lam x.2 * ∑ y : ZMod N × I,
              (prodWeight N ε w y * lam y.2 * (Γ (emb x) y) ^ 3 -
               prodWeight N ε w y * lam y.2 * (C_bv (emb x) y) ^ 3)
            ≤ 96 * lam x.2 * (3 * lam_max * (5 * max 0 C_L2 + 4)) :=
              mul_le_mul_of_nonneg_left hsum_le' (mul_nonneg (by norm_num) (hlam0 x.2))
          _ ≤ 96 * lam_max * (3 * lam_max * (5 * max 0 C_L2 + 4)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlam_max x.2) (by norm_num))
                (by positivity)
          _ = 288 * lam_max ^ 2 * (5 * max 0 C_L2 + 4) := by ring
      dsimp [C_per_V]; linarith
    -- Combine with pinning loss 12 λ_x (Γ - G) ≤ 12 λ_max max(0, C_loss) / ρ
    have hpin : 12 * lam x.2 * (Γ (emb x) (emb x) - G x x) ≤
        (12 * lam_max * max 0 C_loss) / ρ := by
      have hl1 : Γ (emb x) (emb x) - G x x ≤ max 0 C_loss / ρ :=
        (hloss x).trans (div_le_div_of_nonneg_right (le_max_right 0 C_loss) hρ_pos.le)
      have hl0 : 0 ≤ Γ (emb x) (emb x) - G x x := sub_nonneg.mpr (hG_le_Γ x x)
      calc 12 * lam x.2 * (Γ (emb x) (emb x) - G x x)
          ≤ (12 * lam_max) * (max 0 C_loss / ρ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hlam_max x.2) (by norm_num))
              hl1 hl0 (by positivity)
        _ = (12 * lam_max * max 0 C_loss) / ρ := by ring
    have hCper_ρ : C_per_V ≤ C_per_V / ρ := by
      have hc0 : 0 ≤ C_per_V := by dsimp [C_per_V]; positivity
      have h1 : (1 : ℝ) ≤ 1 / ρ := (one_le_div hρ_pos).mpr hρ_le1
      calc C_per_V = C_per_V * 1 := (mul_one _).symm
        _ ≤ C_per_V * (1 / ρ) := mul_le_mul_of_nonneg_left h1 hc0
        _ = C_per_V / ρ := by ring
    unfold stripPot
    have hsplit_V : r_bv x.2 + 12 * lam x.2 * G x x -
        (∑ z : Fin (M - 1) × I, (ε * w z.2) * stripJumpKer lam G x z) ≥
        (r_bv x.2 + 12 * lam x.2 * Γ (emb x) (emb x) -
          96 * lam x.2 * ∑ y : ZMod N × I, prodWeight N ε w y * lam y.2 * (Γ (emb x) y) ^ 3) -
        12 * lam x.2 * (Γ (emb x) (emb x) - G x x) := by linarith
    have hdiv_add : C_V1 / ρ = C_per_V / ρ + (12 * lam_max * max 0 C_loss) / ρ := by
      dsimp [C_V1]; ring
    change v - C_V1 / ρ ≤ _
    linarith
  · -- Second estimate of (7.1 / fr:stripest): jump kernel half-Hölder time moment ≤ C_K2
    intro x
    unfold stripJumpKer
    have h1 : (∑ z : Fin (M - 1) × I,
        (ε * w z.2) * (96 * lam x.2 * lam z.2 * (G x z) ^ 3) *
          Real.sqrt |stripTime M ε x.1 - stripTime M ε z.1|) ≤
        96 * lam_max ^ 2 * ∑ z : Fin (M - 1) × I,
          prodWeight N ε w (emb z) *
            (8 * (C_bv (emb x) (emb z)) ^ 3 * Real.sqrt (circDist (emb x).1 (emb z).1) +
             4 * Γ (emb x) (emb z)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have hdist_le1 : |stripTime M ε x.1 - stripTime M ε z.1| ≤ 1 := by
        have hx := htime_bounds x.1; have hz := htime_bounds z.1
        rw [abs_le]; constructor <;> linarith
      have hsq_le1 : Real.sqrt |stripTime M ε x.1 - stripTime M ε z.1| ≤ 1 :=
        Real.sqrt_le_one.mpr hdist_le1
      have hg3 : (G x z) ^ 3 ≤ 8 * (C_bv (emb x) (emb z)) ^ 3 + 4 * Γ (emb x) (emb z) :=
        (pow_le_pow_left₀ (hG_nonneg x z) (hG_le_Γ x z) 3).trans
          (gamma_cube_le_eight_c_cube_add_four (hΓ_nonneg _ _) (hC_nonneg _ _)
            ((le_abs_self _).trans (hinput_sup _ _)))
      have hll : 96 * lam x.2 * lam z.2 ≤ 96 * lam_max ^ 2 := by
        have := mul_le_mul (hlam_max x.2) (hlam_max z.2) (hlam0 z.2) hlam_pos
        nlinarith
      have hw0 : 0 ≤ ε * w z.2 := mul_nonneg hε.le (hw z.2).le
      have hsq0 : 0 ≤ Real.sqrt |stripTime M ε x.1 - stripTime M ε z.1| := Real.sqrt_nonneg _
      calc (ε * w z.2) * (96 * lam x.2 * lam z.2 * (G x z) ^ 3) *
            Real.sqrt |stripTime M ε x.1 - stripTime M ε z.1|
          = (ε * w z.2) * (96 * lam x.2 * lam z.2) *
              ((G x z) ^ 3 * Real.sqrt |stripTime M ε x.1 - stripTime M ε z.1|) := by ring
        _ ≤ (ε * w z.2) * (96 * lam_max ^ 2) *
              ((8 * (C_bv (emb x) (emb z)) ^ 3 + 4 * Γ (emb x) (emb z)) *
                Real.sqrt |stripTime M ε x.1 - stripTime M ε z.1|) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hll hw0)
              (mul_le_mul_of_nonneg_right hg3 hsq0)
              (mul_nonneg (pow_nonneg (hG_nonneg x z) 3) hsq0) (by positivity)
        _ = (96 * lam_max ^ 2 * (ε * w z.2)) *
              (8 * (C_bv (emb x) (emb z)) ^ 3 * Real.sqrt |stripTime M ε x.1 - stripTime M ε z.1| +
               4 * Γ (emb x) (emb z) * Real.sqrt |stripTime M ε x.1 - stripTime M ε z.1|) := by ring
        _ ≤ (96 * lam_max ^ 2 * (ε * w z.2)) *
              (8 * (C_bv (emb x) (emb z)) ^ 3 * Real.sqrt |stripTime M ε x.1 - stripTime M ε z.1| +
               4 * Γ (emb x) (emb z) * 1) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl
                (mul_le_mul_of_nonneg_left hsq_le1 (mul_nonneg (by norm_num) (hΓ_nonneg _ _))))
              (mul_nonneg (by positivity) hw0)
        _ = 96 * lam_max ^ 2 *
              (prodWeight N ε w (emb z) *
                (8 * (C_bv (emb x) (emb z)) ^ 3 * Real.sqrt (circDist (emb x).1 (emb z).1) +
                 4 * Γ (emb x) (emb z))) := by
            unfold prodWeight; dsimp [emb]; rw [hembed_dist x.1 z.1]; ring
    refine h1.trans ?_
    have h2 : (∑ z : Fin (M - 1) × I,
        prodWeight N ε w (emb z) *
          (8 * (C_bv (emb x) (emb z)) ^ 3 * Real.sqrt (circDist (emb x).1 (emb z).1) +
           4 * Γ (emb x) (emb z))) ≤
        ∑ y : ZMod N × I,
          prodWeight N ε w y *
            (8 * (C_bv (emb x) y) ^ 3 * Real.sqrt (circDist (emb x).1 y.1) +
             4 * Γ (emb x) y) :=
      hsub_circle
        (fun y => prodWeight N ε w y *
          (8 * (C_bv (emb x) y) ^ 3 * Real.sqrt (circDist (emb x).1 y.1) +
           4 * Γ (emb x) y))
        fun y => mul_nonneg (prodWeight_pos hε hw y).le
          (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hC_nonneg _ _) 3))
            (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) (hΓ_nonneg _ _)))
    have h3 : (∑ y : ZMod N × I,
          prodWeight N ε w y *
            (8 * (C_bv (emb x) y) ^ 3 * Real.sqrt (circDist (emb x).1 y.1) +
             4 * Γ (emb x) y)) ≤ 8 * max 0 C_tjump + 8 := by
      have hsplit : (∑ y : ZMod N × I,
          prodWeight N ε w y *
            (8 * (C_bv (emb x) y) ^ 3 * Real.sqrt (circDist (emb x).1 y.1) +
             4 * Γ (emb x) y)) =
          8 * (∑ y, prodWeight N ε w y * (C_bv (emb x) y) ^ 3 * Real.sqrt (circDist (emb x).1 y.1)) +
          4 * (∑ y, prodWeight N ε w y * Γ (emb x) y) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsplit]
      have hj := (hfree_jump (emb x)).trans (le_max_right 0 C_tjump)
      have hr := hinput_row (emb x)
      have h2v : 2 / v ≤ 2 := (div_le_iff₀ hv0).mpr (by linarith)
      linarith
    calc 96 * lam_max ^ 2 * ∑ z : Fin (M - 1) × I,
          prodWeight N ε w (emb z) *
            (8 * (C_bv (emb x) (emb z)) ^ 3 * Real.sqrt (circDist (emb x).1 (emb z).1) +
             4 * Γ (emb x) (emb z))
        ≤ 96 * lam_max ^ 2 * (8 * max 0 C_tjump + 8) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)

/-! ### Boundary-Driven Flux Subsolution (`ℒ u ≤ 0`) -/

/-- Zero-boundary extension of an interior strip function `g : Fin (M - 1) × I → ℝ` to `Fin (M + 1) × I`. -/
def stripExtZero {M : ℕ} (hM : 2 ≤ M) (g : Fin (M - 1) × I → ℝ)
    (p : Fin (M + 1) × I) : ℝ :=
  if h0 : p.1.1 = 0 then 0
  else if htop : p.1.1 = M then 0
  else g (⟨p.1.1 - 1, by omega⟩, p.2)

/-- Boundary-driven flux profile `u(t, i)` of Section 7, equal to `1` at `t = 0`, `0` at `t = d`,
and `ε⁻¹ ∑_j w_j G((t, i), (ε, j))` inside the strip `D`. -/
def stripFluxU {M : ℕ} (hM : 2 ≤ M) (ε : ℝ) (w : I → ℝ)
    (G : (Fin (M - 1) × I) → (Fin (M - 1) × I) → ℝ)
    (p : Fin (M + 1) × I) : ℝ :=
  if h0 : p.1.1 = 0 then 1
  else if htop : p.1.1 = M then 0
  else ε⁻¹ * ∑ j : I, w j * G (⟨p.1.1 - 1, by omega⟩, p.2) (⟨0, by omega⟩, j)

/-- Exact cancellation of the boundary Laplacian jump with the first-row source `ε⁻² 1_{t = ε}`:
if `ℒ G(·, y) ≤ δ_y` on the strip with zero endpoint values (first skeleton inequality), then
the driven flux profile `stripFluxU` satisfies `ℒ u ≤ 0` everywhere on `D`! -/
theorem strip_flux_subsolution
    {M : ℕ} (hM : 2 ≤ M) {L_x : I → I → ℝ} {r_bv lam w : I → ℝ}
    {G : (Fin (M - 1) × I) → (Fin (M - 1) × I) → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hw : ∀ i, 0 < w i)
    (hskel1 : ∀ y x : Fin (M - 1) × I,
      stripOp hM L_x r_bv lam G ε w (stripExtZero hM (fun u => G u y)) x ≤
        if x = y then (ε * w y.2)⁻¹ else 0) :
    ∀ x : Fin (M - 1) × I,
      stripOp hM L_x r_bv lam G ε w (stripFluxU hM ε w G) x ≤ 0 := by
  intro x
  let b0 : Fin (M + 1) × I → ℝ := fun p => if p.1.1 = 0 then 1 else 0
  let u0 : Fin (M - 1) × I → ℝ := fun z => ε⁻¹ * ∑ j : I, w j * G z (⟨0, by omega⟩, j)
  have hdecomp : stripFluxU hM ε w G = fun p => 1 * stripExtZero hM u0 p + 1 * b0 p := by
    ext p; unfold stripFluxU stripExtZero; dsimp [b0, u0]
    by_cases h0 : p.1.1 = 0
    · simp [h0]
    · by_cases htop : p.1.1 = M
      · simp [h0, htop]
      · simp [h0, htop]
  rw [hdecomp, stripOp_linear]
  simp only [one_mul]
  -- Step 1: Compute stripOp on b0 = - (if x.1.1 = 0 then 1 / ε^2 else 0)
  have hb0_val : stripOp hM L_x r_bv lam G ε w b0 x =
      - ((if x.1.1 = 0 then (1 : ℝ) else 0) / ε ^ 2) := by
    unfold stripOp matAct; dsimp [b0]
    have hmid : ¬ (x.1.1 + 1 = 0) := by omega
    have hnext : ¬ (x.1.1 + 2 = 0) := by omega
    have hzmid : ∀ z : Fin (M - 1) × I, ¬ (z.1.1 + 1 = 0) := fun _ => by omega
    simp only [hmid, hnext, hzmid, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_self, zero_add]
    ring
  -- Step 2: Express stripExtZero u0 as finite linear combination of stripExtZero (G · (0, j))
  have hu0_lin : ∀ x' : Fin (M - 1) × I,
      stripOp hM L_x r_bv lam G ε w (stripExtZero hM u0) x' =
        ∑ j : I, (ε⁻¹ * w j) *
          stripOp hM L_x r_bv lam G ε w
            (stripExtZero hM (fun u => G u (⟨0, by omega⟩, j))) x' := by
    intro x'
    -- Inductively or directly unfold stripOp on the finite sum over j : I
    have hpt : ∀ p : Fin (M + 1) × I,
        stripExtZero hM u0 p =
          ∑ j : I, (ε⁻¹ * w j) * stripExtZero hM (fun u => G u (⟨0, by omega⟩, j)) p := by
      intro p; unfold stripExtZero; dsimp [u0]
      by_cases h0 : p.1.1 = 0
      · simp [h0]
      · by_cases htop : p.1.1 = M
        · simp [htop]
        · simp only [h0, htop, ↓reduceDIte, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    have hfun : stripExtZero hM u0 =
        fun p => ∑ j : I, (ε⁻¹ * w j) * stripExtZero hM (fun u => G u (⟨0, by omega⟩, j)) p :=
      funext hpt
    rw [hfun]
    -- Linearity of stripOp over Finset.sum
    have hsum_op : ∀ (S : Finset I) (g : I → Fin (M + 1) × I → ℝ),
        stripOp hM L_x r_bv lam G ε w (fun p => ∑ j ∈ S, g j p) x' =
          ∑ j ∈ S, stripOp hM L_x r_bv lam G ε w (g j) x' := by
      intro S g
      induction S using Finset.induction_on with
      | empty =>
        unfold stripOp matAct; simp
      | @insert a S ha ih =>
        have hrew : (fun p => ∑ j ∈ insert a S, g j p) =
            fun p => 1 * g a p + 1 * (∑ j ∈ S, g j p) := by
          ext p; simp [Finset.sum_insert ha]
        rw [hrew, stripOp_linear, one_mul, one_mul, ih, Finset.sum_insert ha]
    rw [hsum_op]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrew : (fun p => (ε⁻¹ * w j) * stripExtZero hM (fun u => G u (⟨0, by omega⟩, j)) p) =
        fun p => (ε⁻¹ * w j) * stripExtZero hM (fun u => G u (⟨0, by omega⟩, j)) p +
          0 * (fun _ => 0) p := by ext p; ring
    rw [hrew, stripOp_linear]
    unfold stripOp matAct; simp
  rw [hu0_lin x, hb0_val]
  have hu0_le : (∑ j : I, (ε⁻¹ * w j) *
      stripOp hM L_x r_bv lam G ε w
        (stripExtZero hM (fun u => G u (⟨0, by omega⟩, j))) x) ≤
      (if x.1.1 = 0 then (1 : ℝ) else 0) / ε ^ 2 := by
    calc (∑ j : I, (ε⁻¹ * w j) *
          stripOp hM L_x r_bv lam G ε w
            (stripExtZero hM (fun u => G u (⟨0, by omega⟩, j))) x)
        ≤ ∑ j : I, (ε⁻¹ * w j) *
            (if x = (⟨0, by omega⟩, j) then (ε * w j)⁻¹ else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hskel1 (⟨0, by omega⟩, j) x)
            (mul_nonneg (inv_nonneg.mpr hε.le) (hw j).le)
      _ = (if x.1.1 = 0 then (1 : ℝ) else 0) / ε ^ 2 := by
          by_cases hx0 : x.1.1 = 0
          · have hx_eq : x = (⟨0, by omega⟩, x.2) := Prod.ext (Fin.ext hx0) rfl
            rw [if_pos hx0, Finset.sum_eq_single x.2]
            · rw [if_pos hx_eq]; field_simp [hε.ne', (hw x.2).ne']
            · intro j _ hjx
              have hne : x ≠ (⟨0, by omega⟩, j) := fun h => hjx (congrArg Prod.snd h).symm
              rw [if_neg hne, mul_zero]
            · intro hx2; exact False.elim (hx2 (Finset.mem_univ x.2))
          · rw [if_neg hx0, zero_div]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : x ≠ (⟨0, by omega⟩, j) := fun h => hx0 (congrArg (fun q => q.1.1) h)
            rw [if_neg hne, mul_zero]
  linarith

end StripOperator

/-! ### Barrier Function `B(t)`, Discrete Concavity, Supersolution, and Lemma 7.2 (`fr:flux`) -/

/-- Dimensionless unit-interval barrier `f(z) = (1 - z)(1 + √z) + (1/2)((1 - z) - (1 - z)√(1 - z))`
of Lemma 7.2 (`fr:flux`). -/
def stripBarrierUnit (z : ℝ) : ℝ :=
  (1 - z) * (1 + Real.sqrt z) + (1 / 2) * ((1 - z) - (1 - z) * Real.sqrt (1 - z))

/-- Physical-time barrier `B(t) = stripBarrierUnit (t / d)` on `[0, d]`. -/
def stripBarrier (d t : ℝ) : ℝ :=
  stripBarrierUnit (t / d)

/-- First derivative of `stripBarrierUnit` on `(0, 1)`. -/
def stripBarrierUnitDeriv1 (z : ℝ) : ℝ :=
  - (3 : ℝ) / 2 + (1 / 2) * (Real.sqrt z)⁻¹ - (3 / 2) * Real.sqrt z +
    (3 / 4) * Real.sqrt (1 - z)

/-- Second derivative of `stripBarrierUnit` on `(0, 1)`. -/
def stripBarrierUnitDeriv2 (z : ℝ) : ℝ :=
  - (4 * z * Real.sqrt z)⁻¹ - 3 * (4 * Real.sqrt z)⁻¹ - 3 * (8 * Real.sqrt (1 - z))⁻¹

lemma stripBarrierUnit_zero : stripBarrierUnit 0 = 1 := by
  unfold stripBarrierUnit; simp

lemma stripBarrierUnit_one : stripBarrierUnit 1 = 0 := by
  unfold stripBarrierUnit; simp

lemma stripBarrierUnit_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    1 - z ≤ stripBarrierUnit z ∧ stripBarrierUnit z ≤ (5 / 2) * (1 - z) := by
  unfold stripBarrierUnit
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hsqz0 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg z
  have hsqz1 : Real.sqrt z ≤ 1 := Real.sqrt_le_one.mpr hz1
  have hsq1z0 : 0 ≤ Real.sqrt (1 - z) := Real.sqrt_nonneg (1 - z)
  have hsq1z1 : Real.sqrt (1 - z) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  constructor
  · have hpart2 : 0 ≤ (1 - z) - (1 - z) * Real.sqrt (1 - z) := by
      have : (1 - z) * Real.sqrt (1 - z) ≤ (1 - z) * 1 :=
        mul_le_mul_of_nonneg_left hsq1z1 h1z
      linarith
    nlinarith [mul_nonneg h1z hsqz0]
  · nlinarith [mul_nonneg h1z hsq1z0]

lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm]
    convert this hb ha (lt_of_not_ge hba).le using 1
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    have hsq : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hba
    have hmul : b ≤ Real.sqrt a * Real.sqrt b := by
      calc b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb).symm
        _ ≤ Real.sqrt a * Real.sqrt b := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg b)
    have ha_sq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
    have hb_sq : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
    nlinarith

lemma stripBarrierUnit_holder {z₁ z₂ : ℝ}
    (hz₁ : z₁ ∈ Set.Icc (0 : ℝ) 1) (hz₂ : z₂ ∈ Set.Icc (0 : ℝ) 1) :
    |stripBarrierUnit z₁ - stripBarrierUnit z₂| ≤ (11 / 2) * Real.sqrt |z₁ - z₂| := by
  have hrew : ∀ z, stripBarrierUnit z =
      (3 : ℝ) / 2 - (3 / 2) * z + Real.sqrt z - z * Real.sqrt z -
        (1 / 2) * ((1 - z) * Real.sqrt (1 - z)) := by
    intro z; unfold stripBarrierUnit; ring
  rw [hrew z₁, hrew z₂]
  have hd_le1 : |z₁ - z₂| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]
  have hd_le_sq : |z₁ - z₂| ≤ Real.sqrt |z₁ - z₂| := by
    have hs1 : Real.sqrt |z₁ - z₂| ≤ 1 := Real.sqrt_le_one.mpr hd_le1
    calc |z₁ - z₂| = Real.sqrt |z₁ - z₂| * Real.sqrt |z₁ - z₂| :=
          (Real.mul_self_sqrt (abs_nonneg _)).symm
      _ ≤ Real.sqrt |z₁ - z₂| * 1 := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
      _ = Real.sqrt |z₁ - z₂| := mul_one _
  have h_mul_sqrt : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      |a * Real.sqrt a - b * Real.sqrt b| ≤ 2 * Real.sqrt |a - b| := by
    intro a b ha hb
    have hsplit : a * Real.sqrt a - b * Real.sqrt b =
        a * (Real.sqrt a - Real.sqrt b) + (a - b) * Real.sqrt b := by ring
    have hab1 : |a - b| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have hab_sq : |a - b| ≤ Real.sqrt |a - b| := by
      have hs1 : Real.sqrt |a - b| ≤ 1 := Real.sqrt_le_one.mpr hab1
      calc |a - b| = Real.sqrt |a - b| * Real.sqrt |a - b| :=
            (Real.mul_self_sqrt (abs_nonneg _)).symm
        _ ≤ Real.sqrt |a - b| * 1 := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
        _ = Real.sqrt |a - b| := mul_one _
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg (Real.sqrt_nonneg b)]
    have h1 : a * |Real.sqrt a - Real.sqrt b| ≤ 1 * Real.sqrt |a - b| :=
      mul_le_mul ha.2 (abs_sqrt_sub_sqrt_le ha.1 hb.1) (abs_nonneg _) zero_le_one
    have h2 : |a - b| * Real.sqrt b ≤ Real.sqrt |a - b| * 1 :=
      mul_le_mul hab_sq (Real.sqrt_le_one.mpr hb.2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have h1 : |(- (3 : ℝ) / 2) * (z₁ - z₂)| ≤ (3 / 2) * Real.sqrt |z₁ - z₂| := by
    rw [abs_mul, abs_of_neg (by norm_num : (- (3 : ℝ) / 2) < 0)]; linarith
  have h2 : |Real.sqrt z₁ - Real.sqrt z₂| ≤ Real.sqrt |z₁ - z₂| :=
    abs_sqrt_sub_sqrt_le hz₁.1 hz₂.1
  have h3 : |z₁ * Real.sqrt z₁ - z₂ * Real.sqrt z₂| ≤ 2 * Real.sqrt |z₁ - z₂| :=
    h_mul_sqrt z₁ z₂ hz₁ hz₂
  have h4 : |(1 - z₁) * Real.sqrt (1 - z₁) - (1 - z₂) * Real.sqrt (1 - z₂)| ≤
      2 * Real.sqrt |z₁ - z₂| := by
    have := h_mul_sqrt (1 - z₁) (1 - z₂) ⟨by linarith [hz₁.2], by linarith [hz₁.1]⟩
      ⟨by linarith [hz₂.2], by linarith [hz₂.1]⟩
    have heq : |(1 - z₁) - (1 - z₂)| = |z₁ - z₂| := by
      rw [show (1 - z₁) - (1 - z₂) = - (z₁ - z₂) by ring, abs_neg]
    rw [heq] at this; exact this
  have hcomb : ((3 : ℝ) / 2 - (3 / 2) * z₁ + Real.sqrt z₁ - z₁ * Real.sqrt z₁ -
        (1 / 2) * ((1 - z₁) * Real.sqrt (1 - z₁))) -
      ((3 : ℝ) / 2 - (3 / 2) * z₂ + Real.sqrt z₂ - z₂ * Real.sqrt z₂ -
        (1 / 2) * ((1 - z₂) * Real.sqrt (1 - z₂))) =
      ((- (3 : ℝ) / 2) * (z₁ - z₂) + (Real.sqrt z₁ - Real.sqrt z₂)) -
      ((z₁ * Real.sqrt z₁ - z₂ * Real.sqrt z₂) +
       (1 / 2) * ((1 - z₁) * Real.sqrt (1 - z₁) - (1 - z₂) * Real.sqrt (1 - z₂))) := by ring
  rw [hcomb]
  refine (abs_sub _ _).trans ?_
  have ha : |(- (3 : ℝ) / 2) * (z₁ - z₂) + (Real.sqrt z₁ - Real.sqrt z₂)| ≤
      (5 / 2) * Real.sqrt |z₁ - z₂| :=
    (abs_add_le _ _).trans (by linarith)
  have hb : |(z₁ * Real.sqrt z₁ - z₂ * Real.sqrt z₂) +
      (1 / 2) * ((1 - z₁) * Real.sqrt (1 - z₁) - (1 - z₂) * Real.sqrt (1 - z₂))| ≤
      3 * Real.sqrt |z₁ - z₂| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  linarith

lemma continuous_stripBarrierUnit : ContinuousOn stripBarrierUnit (Set.Icc 0 1) := by
  unfold stripBarrierUnit
  exact (((continuous_const.sub continuous_id).mul (continuous_const.add Real.continuous_sqrt)).add
    (continuous_const.mul ((continuous_const.sub continuous_id).sub
      ((continuous_const.sub continuous_id).mul
        (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))))).continuousOn

lemma hasDerivAt_fn_congr {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hfg : ∀ u, f u = g u) (hd : f' = g') :
    HasDerivAt g g' x := by
  rwa [← funext hfg, ← hd]

lemma hasDerivAt_stripBarrierUnit {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt stripBarrierUnit (stripBarrierUnitDeriv1 z) z := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have hsqz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hsq1z : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1z
  have hd_lin : HasDerivAt (fun u => (3 : ℝ) / 2 - (3 / 2) * u) (- (3 : ℝ) / 2) z :=
    hasDerivAt_fn_congr
      ((hasDerivAt_const z ((3 : ℝ) / 2)).sub ((hasDerivAt_id z).const_mul ((3 : ℝ) / 2)))
      (fun u => by simp) (by ring)
  have hd_sq : HasDerivAt Real.sqrt ((1 / 2) * (Real.sqrt z)⁻¹) z :=
    (Real.hasDerivAt_sqrt hz0.ne').congr_deriv (by ring)
  have hd_usq : HasDerivAt (fun u => u * Real.sqrt u) ((3 / 2) * Real.sqrt z) z := by
    refine hasDerivAt_fn_congr ((hasDerivAt_id z).mul hd_sq) (fun u => by simp) ?_
    have hz_eq : z = Real.sqrt z * Real.sqrt z := (Real.mul_self_sqrt hz0.le).symm
    have hsq : z * (Real.sqrt z)⁻¹ = Real.sqrt z := by
      nth_rw 1 [hz_eq]; field_simp [hsqz.ne']
    calc (1 : ℝ) * Real.sqrt z + z * ((1 / 2) * (Real.sqrt z)⁻¹)
        = Real.sqrt z + (1 / 2) * (z * (Real.sqrt z)⁻¹) := by ring
      _ = (3 / 2) * Real.sqrt z := by rw [hsq]; ring
  have hd_1u : HasDerivAt (fun u => 1 - u) (-1) z :=
    hasDerivAt_fn_congr ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z))
      (fun u => by simp) (by ring)
  have hd_1usq : HasDerivAt (fun u => (1 - u) * Real.sqrt (1 - u))
      (- (3 / 2) * Real.sqrt (1 - z)) z := by
    have hds : HasDerivAt (fun u => Real.sqrt (1 - u)) (- (1 / (2 * Real.sqrt (1 - z)))) z :=
      hasDerivAt_fn_congr ((Real.hasDerivAt_sqrt h1z.ne').comp z hd_1u)
        (fun u => rfl) (by ring)
    refine hasDerivAt_fn_congr (hd_1u.mul hds) (fun u => rfl) ?_
    have h1z_eq : 1 - z = Real.sqrt (1 - z) * Real.sqrt (1 - z) := (Real.mul_self_sqrt h1z.le).symm
    have hsq : (1 - z) * (1 / (2 * Real.sqrt (1 - z))) = (1 / 2) * Real.sqrt (1 - z) := by
      nth_rw 1 [h1z_eq]; field_simp [hsq1z.ne']
    calc (-1 : ℝ) * Real.sqrt (1 - z) + (1 - z) * (- (1 / (2 * Real.sqrt (1 - z))))
        = - Real.sqrt (1 - z) - (1 - z) * (1 / (2 * Real.sqrt (1 - z))) := by ring
      _ = - (3 / 2) * Real.sqrt (1 - z) := by rw [hsq]; ring
  refine hasDerivAt_fn_congr
    (((hd_lin.add hd_sq).sub hd_usq).sub (hd_1usq.const_mul ((1 : ℝ) / 2)))
    (fun u => by simp [stripBarrierUnit]; ring)
    (by unfold stripBarrierUnitDeriv1; ring)

lemma hasDerivAt_stripBarrierUnitDeriv1 {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt stripBarrierUnitDeriv1 (stripBarrierUnitDeriv2 z) z := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have hsqz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hsq1z : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1z
  have hd1 : HasDerivAt (fun u => - (3 : ℝ) / 2 + (1 / 2) * (Real.sqrt u)⁻¹)
      (- (4 * z * Real.sqrt z)⁻¹) z := by
    have hds := ((Real.hasDerivAt_sqrt hz0.ne').inv hsqz.ne').const_mul ((1 : ℝ) / 2)
    refine hasDerivAt_fn_congr ((hasDerivAt_const z (- (3 : ℝ) / 2)).add hds)
      (fun u => by simp) ?_
    have hz_eq : (Real.sqrt z) ^ 2 = z := Real.sq_sqrt hz0.le
    rw [hz_eq]
    field_simp [hz0.ne', hsqz.ne']
    ring
  have hd2 : HasDerivAt (fun u => (3 : ℝ) / 2 * Real.sqrt u) (3 * (4 * Real.sqrt z)⁻¹) z :=
    hasDerivAt_fn_congr ((Real.hasDerivAt_sqrt hz0.ne').const_mul ((3 : ℝ) / 2))
      (fun u => rfl) (by field_simp [hsqz.ne']; ring)
  have hd3 : HasDerivAt (fun u => (3 : ℝ) / 4 * Real.sqrt (1 - u))
      (- 3 * (8 * Real.sqrt (1 - z))⁻¹) z := by
    have hd_1u : HasDerivAt (fun u => 1 - u) (-1) z :=
      hasDerivAt_fn_congr ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z))
        (fun u => by simp) (by ring)
    exact hasDerivAt_fn_congr
      (((Real.hasDerivAt_sqrt h1z.ne').comp z hd_1u).const_mul ((3 : ℝ) / 4))
      (fun u => rfl) (by field_simp [hsq1z.ne']; ring)
  exact hasDerivAt_fn_congr ((hd1.sub hd2).add hd3)
    (fun u => by simp [stripBarrierUnitDeriv1])
    (by unfold stripBarrierUnitDeriv2; ring)

lemma neg_stripBarrierUnitDeriv2_lb {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (1 / 4) * ((z * Real.sqrt z)⁻¹ + (Real.sqrt (1 - z))⁻¹) ≤ - stripBarrierUnitDeriv2 z := by
  unfold stripBarrierUnitDeriv2
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have hsqz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hsq1z : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1z
  have h1 : (4 * z * Real.sqrt z)⁻¹ = (1 / 4) * (z * Real.sqrt z)⁻¹ := by ring
  have h2 : 0 ≤ 3 * (4 * Real.sqrt z)⁻¹ := by positivity
  have h3 : (1 / 4) * (Real.sqrt (1 - z))⁻¹ ≤ 3 * (8 * Real.sqrt (1 - z))⁻¹ := by
    have : (8 * Real.sqrt (1 - z))⁻¹ = (1 / 8) * (Real.sqrt (1 - z))⁻¹ := by ring
    rw [this]
    have hi : 0 < (Real.sqrt (1 - z))⁻¹ := inv_pos.mpr hsq1z
    linarith
  linarith

/-- Discrete second-difference concavity lower bound for `stripBarrier d` on `[ε, d - ε]`,
proved via three applications of the Mean Value Theorem on `[0, ε/2]`, `[ε/2, ε]`, and `[t-u_*, t+u_*]`. -/
theorem stripBarrier_second_diff_lb
    {d ε t : ℝ} (hd_lo : (1 : ℝ) / 2 ≤ d) (hd_hi : d ≤ 1)
    (hε : 0 < ε) (ht_lo : ε ≤ t) (ht_hi : t ≤ d - ε) :
    (1 / 24) * ((t * Real.sqrt t)⁻¹ + (Real.sqrt (d - t))⁻¹) ≤
      - ((stripBarrier d (t + ε) + stripBarrier d (t - ε) - 2 * stripBarrier d t) / ε ^ 2) := by
  have hd_pos : 0 < d := by linarith
  let z := t / d
  let δ := ε / d
  have hδ : 0 < δ := div_pos hε hd_pos
  have hz_lo : δ ≤ z := div_le_div_of_nonneg_right ht_lo hd_pos.le
  have hz_hi : z ≤ 1 - δ := by
    dsimp [z, δ]; rw [le_sub_iff_add_le, ← add_div, div_le_one hd_pos]; linarith
  -- Work on the unit interval with h(u) = f(z + u) + f(z - u) - 2 f(z) for u ∈ [0, δ]
  let h : ℝ → ℝ := fun u =>
    stripBarrierUnit (z + u) + stripBarrierUnit (z - u) - 2 * stripBarrierUnit z
  have hh_cont : ContinuousOn h (Set.Icc 0 δ) := by
    have hc1 : ContinuousOn (fun u => stripBarrierUnit (z + u)) (Set.Icc 0 δ) :=
      continuous_stripBarrierUnit.comp (continuous_const.add continuous_id).continuousOn
        fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hc2 : ContinuousOn (fun u => stripBarrierUnit (z - u)) (Set.Icc 0 δ) :=
      continuous_stripBarrierUnit.comp (continuous_const.sub continuous_id).continuousOn
        fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact (hc1.add hc2).sub continuousOn_const
  have hh_deriv : ∀ u ∈ Set.Ioo 0 δ,
      HasDerivAt h (stripBarrierUnitDeriv1 (z + u) - stripBarrierUnitDeriv1 (z - u)) u := by
    intro u hu
    have hd_p : HasDerivAt (fun r => z + r) 1 u :=
      hasDerivAt_fn_congr ((hasDerivAt_id u).const_add z) (fun r => rfl) rfl
    have hd_m : HasDerivAt (fun r => z - r) (-1) u :=
      hasDerivAt_fn_congr ((hasDerivAt_const u z).sub (hasDerivAt_id u))
        (fun r => by simp) (by ring)
    have h1 := (hasDerivAt_stripBarrierUnit (by linarith [hu.1]) (by linarith [hu.2])).comp u hd_p
    have h2 := (hasDerivAt_stripBarrierUnit (by linarith [hu.2]) (by linarith [hu.1])).comp u hd_m
    exact hasDerivAt_fn_congr ((h1.add h2).sub_const (2 * stripBarrierUnit z))
      (fun r => by simp [h]) (by ring)
  -- Helper: for any u ∈ (0, δ), MVT on f' over [z - u, z + u] gives ζ ∈ (z - u, z + u) with
  -- f'(z - u) - f'(z + u) = 2 u * (- f''(ζ)) > 0
  have hf1_mvt : ∀ u ∈ Set.Ioo 0 δ,
      ∃ ζ ∈ Set.Ioo (z - u) (z + u),
        stripBarrierUnitDeriv1 (z - u) - stripBarrierUnitDeriv1 (z + u) =
          (2 * u) * (- stripBarrierUnitDeriv2 ζ) := by
    intro u hu
    have hzu_lt : z - u < z + u := by linarith [hu.1]
    have hf1_cont : ContinuousOn stripBarrierUnitDeriv1 (Set.Icc (z - u) (z + u)) := by
      intro w hw
      exact (hasDerivAt_stripBarrierUnitDeriv1 (by linarith [hw.1, hu.2])
        (by linarith [hw.2, hu.2])).continuousAt.continuousWithinAt
    have hf1_der : ∀ w ∈ Set.Ioo (z - u) (z + u),
        HasDerivAt stripBarrierUnitDeriv1 (stripBarrierUnitDeriv2 w) w :=
      fun w hw => hasDerivAt_stripBarrierUnitDeriv1 (by linarith [hw.1, hu.2])
        (by linarith [hw.2, hu.2])
    obtain ⟨ζ, hζ, hmvt⟩ := exists_hasDerivAt_eq_slope stripBarrierUnitDeriv1
      stripBarrierUnitDeriv2 hzu_lt hf1_cont hf1_der
    refine ⟨ζ, hζ, ?_⟩
    have hlen : (z + u) - (z - u) = 2 * u := by ring
    rw [hlen] at hmvt
    have := (eq_div_iff (by linarith [hu.1] : 2 * u ≠ 0)).mp hmvt
    linarith
  -- Step 1: h(δ / 2) ≤ 0 by MVT on [0, δ / 2]
  have hh_half_nonpos : h (δ / 2) ≤ 0 := by
    have hδ2 : 0 < δ / 2 := half_pos hδ
    obtain ⟨u₁, hu₁, hmvt1⟩ := exists_hasDerivAt_eq_slope h
      (fun u => stripBarrierUnitDeriv1 (z + u) - stripBarrierUnitDeriv1 (z - u))
      hδ2 (hh_cont.mono (Set.Icc_subset_Icc_right (by linarith)))
      (fun u hu => hh_deriv u ⟨hu.1, hu.2.trans (by linarith)⟩)
    obtain ⟨ζ₁, hζ₁, hval1⟩ := hf1_mvt u₁ ⟨hu₁.1, hu₁.2.trans (by linarith)⟩
    have hf2_pos : 0 < - stripBarrierUnitDeriv2 ζ₁ := by
      have hζ0 : 0 < ζ₁ := by linarith [hζ₁.1, hu₁.2]
      have hζ1 : ζ₁ < 1 := by linarith [hζ₁.2, hu₁.2]
      have h1ζ0 : 0 < 1 - ζ₁ := sub_pos.mpr hζ1
      have hlb := neg_stripBarrierUnitDeriv2_lb hζ0 hζ1
      have : 0 < (1 / 4) * ((ζ₁ * Real.sqrt ζ₁)⁻¹ + (Real.sqrt (1 - ζ₁))⁻¹) := by positivity
      linarith
    have hneg : stripBarrierUnitDeriv1 (z + u₁) - stripBarrierUnitDeriv1 (z - u₁) ≤ 0 := by
      have : 0 ≤ (2 * u₁) * (- stripBarrierUnitDeriv2 ζ₁) :=
        mul_nonneg (by linarith [hu₁.1]) hf2_pos.le
      linarith
    have hh0 : h 0 = 0 := by dsimp [h]; ring
    rw [hh0, sub_zero, sub_zero] at hmvt1
    have hdiv0 : h (δ / 2) / (δ / 2) ≤ 0 := hmvt1 ▸ hneg
    by_contra hpos
    have : 0 < h (δ / 2) / (δ / 2) := div_pos (lt_of_not_ge hpos) hδ2
    linarith
  -- Step 2: MVT on [δ / 2, δ] gives u₂ ∈ (δ / 2, δ) and ζ₂ ∈ (z - u₂, z + u₂)
  have hδ_lt : δ / 2 < δ := half_lt_self hδ
  obtain ⟨u₂, hu₂, hmvt2⟩ := exists_hasDerivAt_eq_slope h
    (fun u => stripBarrierUnitDeriv1 (z + u) - stripBarrierUnitDeriv1 (z - u))
    hδ_lt (hh_cont.mono (Set.Icc_subset_Icc_left (by linarith)))
    (fun u hu => hh_deriv u ⟨(half_pos hδ).trans hu.1, hu.2⟩)
  obtain ⟨ζ₂, hζ₂, hval2⟩ := hf1_mvt u₂ ⟨(half_pos hδ).trans hu₂.1, hu₂.2⟩
  have hζ₂_pos : 0 < ζ₂ := by linarith [hζ₂.1, hu₂.2]
  have hζ₂_lt1 : ζ₂ < 1 := by linarith [hζ₂.2, hu₂.2]
  have hf2_lb := neg_stripBarrierUnitDeriv2_lb hζ₂_pos hζ₂_lt1
  have hf2_nonneg : 0 ≤ - stripBarrierUnitDeriv2 ζ₂ := by
    have h1ζ : 0 < 1 - ζ₂ := sub_pos.mpr hζ₂_lt1
    have : 0 < (1 / 4) * ((ζ₂ * Real.sqrt ζ₂)⁻¹ + (Real.sqrt (1 - ζ₂))⁻¹) := by positivity
    linarith
  have hlen2 : δ - δ / 2 = δ / 2 := by ring
  rw [hlen2] at hmvt2
  have hdiff2 : h (δ / 2) - h δ = (δ / 2) * ((2 * u₂) * (- stripBarrierUnitDeriv2 ζ₂)) := by
    have hm2 := (eq_div_iff (half_pos hδ).ne').mp hmvt2
    have hneg_v2 : stripBarrierUnitDeriv1 (z + u₂) - stripBarrierUnitDeriv1 (z - u₂) =
        - ((2 * u₂) * (- stripBarrierUnitDeriv2 ζ₂)) := by linarith
    rw [hneg_v2] at hm2
    linarith
  have h_neg_hδ : (δ ^ 2 / 2) * (- stripBarrierUnitDeriv2 ζ₂) ≤ - h δ := by
    have hu₂_ge : δ ≤ 2 * u₂ := by linarith [hu₂.1]
    have hmul : (δ / 2) * (δ * (- stripBarrierUnitDeriv2 ζ₂)) ≤
        (δ / 2) * ((2 * u₂) * (- stripBarrierUnitDeriv2 ζ₂)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu₂_ge hf2_nonneg) (half_pos hδ).le
    calc (δ ^ 2 / 2) * (- stripBarrierUnitDeriv2 ζ₂)
        = (δ / 2) * (δ * (- stripBarrierUnitDeriv2 ζ₂)) := by ring
      _ ≤ h (δ / 2) - h δ := by linarith
      _ ≤ - h δ := by linarith
  -- Step 3: Compare ζ₂ < 2 z and 1 - ζ₂ < 2 (1 - z), then rescale z = t / d, δ = ε / d
  have hζ_le_2z : ζ₂ ≤ 2 * z := by linarith [hζ₂.2, hu₂.2]
  have h1ζ_le_21z : 1 - ζ₂ ≤ 2 * (1 - z) := by linarith [hζ₂.1, hu₂.2]
  have hz_pos : 0 < z := hδ.trans_le hz_lo
  have h1z_pos : 0 < 1 - z := by linarith [hz_hi]
  have h_inv1 : (3 * z * Real.sqrt z)⁻¹ ≤ (ζ₂ * Real.sqrt ζ₂)⁻¹ := by
    refine inv_anti₀ (mul_pos hζ₂_pos (Real.sqrt_pos.mpr hζ₂_pos)) ?_
    have hsq2 : Real.sqrt 2 ≤ (3 : ℝ) / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqζ : Real.sqrt ζ₂ ≤ (3 / 2) * Real.sqrt z := by
      calc Real.sqrt ζ₂ ≤ Real.sqrt (2 * z) := Real.sqrt_le_sqrt hζ_le_2z
        _ = Real.sqrt 2 * Real.sqrt z := Real.sqrt_mul zero_le_two z
        _ ≤ (3 / 2) * Real.sqrt z := mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg z)
    calc ζ₂ * Real.sqrt ζ₂ ≤ (2 * z) * ((3 / 2) * Real.sqrt z) :=
          mul_le_mul hζ_le_2z hsqζ (Real.sqrt_nonneg _) (by positivity)
      _ = 3 * z * Real.sqrt z := by ring
  have h_inv2 : (3 * Real.sqrt (1 - z))⁻¹ ≤ (Real.sqrt (1 - ζ₂))⁻¹ := by
    refine inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr hζ₂_lt1)) ?_
    have hsq2 : Real.sqrt 2 ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc Real.sqrt (1 - ζ₂) ≤ Real.sqrt (2 * (1 - z)) := Real.sqrt_le_sqrt h1ζ_le_21z
      _ = Real.sqrt 2 * Real.sqrt (1 - z) := Real.sqrt_mul zero_le_two _
      _ ≤ 3 * Real.sqrt (1 - z) := mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
  -- Connect h δ to stripBarrier d
  have hhδ_eq : - ((stripBarrier d (t + ε) + stripBarrier d (t - ε) - 2 * stripBarrier d t) / ε ^ 2) =
      (- h δ) / ε ^ 2 := by
    have hte : (t + ε) / d = t / d + ε / d := add_div t ε d
    have htm : (t - ε) / d = t / d - ε / d := sub_div t ε d
    dsimp [h, stripBarrier, z, δ]
    rw [hte, htm]
    ring
  rw [hhδ_eq]
  have hdiv_δ : (1 / (24 * d ^ 2)) * ((z * Real.sqrt z)⁻¹ + (Real.sqrt (1 - z))⁻¹) ≤
      (- h δ) / ε ^ 2 := by
    have h1 : (1 / 12) * ((z * Real.sqrt z)⁻¹ + (Real.sqrt (1 - z))⁻¹) ≤
        - stripBarrierUnitDeriv2 ζ₂ := by
      have ha : (3 * z * Real.sqrt z)⁻¹ = (1 / 3) * (z * Real.sqrt z)⁻¹ := by ring
      have hb : (3 * Real.sqrt (1 - z))⁻¹ = (1 / 3) * (Real.sqrt (1 - z))⁻¹ := by ring
      rw [ha] at h_inv1; rw [hb] at h_inv2
      linarith
    have hδ_ε : δ ^ 2 / (2 * ε ^ 2) = 1 / (2 * d ^ 2) := by
      dsimp [δ]; field_simp [hε.ne', hd_pos.ne']
    calc (1 / (24 * d ^ 2)) * ((z * Real.sqrt z)⁻¹ + (Real.sqrt (1 - z))⁻¹)
        = (1 / (2 * d ^ 2)) * ((1 / 12) * ((z * Real.sqrt z)⁻¹ + (Real.sqrt (1 - z))⁻¹)) := by
          ring
      _ ≤ (δ ^ 2 / (2 * ε ^ 2)) * (- stripBarrierUnitDeriv2 ζ₂) := by
          rw [hδ_ε]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((δ ^ 2 / 2) * (- stripBarrierUnitDeriv2 ζ₂)) / ε ^ 2 := by ring
      _ ≤ (- h δ) / ε ^ 2 := div_le_div_of_nonneg_right h_neg_hδ (sq_nonneg ε)
  refine le_trans ?_ hdiv_δ
  -- Since 0 < d ≤ 1, d^(-1/2) ≥ 1 and d^(-3/2) ≥ 1!
  have ht_pos : 0 < t := hε.trans_le ht_lo
  have hdt_pos : 0 < d - t := by linarith
  have hterm1 : (t * Real.sqrt t)⁻¹ ≤ (1 / d ^ 2) * (z * Real.sqrt z)⁻¹ := by
    dsimp [z]
    rw [Real.sqrt_div ht_pos.le]
    have hsqd : Real.sqrt d ≤ 1 := Real.sqrt_le_one.mpr hd_hi
    have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hrhs : (1 / d ^ 2) * (t / d * (Real.sqrt t / Real.sqrt d))⁻¹ =
        ((Real.sqrt d)⁻¹) * (t * Real.sqrt t)⁻¹ := by
      have hd_eq : d ^ 2 = d * (Real.sqrt d * Real.sqrt d) := by
        rw [Real.mul_self_sqrt hd_pos.le]; ring
      rw [hd_eq]
      field_simp [hd_pos.ne', hsqd_pos.ne', ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']
    rw [hrhs]
    have h1 : (1 : ℝ) ≤ (Real.sqrt d)⁻¹ := (one_le_inv₀ hsqd_pos).mpr hsqd
    calc (t * Real.sqrt t)⁻¹ = 1 * (t * Real.sqrt t)⁻¹ := (one_mul _).symm
      _ ≤ (Real.sqrt d)⁻¹ * (t * Real.sqrt t)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  have hterm2 : (Real.sqrt (d - t))⁻¹ ≤ (1 / d ^ 2) * (Real.sqrt (1 - z))⁻¹ := by
    have h1z_eq : 1 - z = (d - t) / d := by dsimp [z]; field_simp [hd_pos.ne']
    rw [h1z_eq, Real.sqrt_div hdt_pos.le]
    have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hsqdt_pos : 0 < Real.sqrt (d - t) := Real.sqrt_pos.mpr hdt_pos
    have hrhs : (1 / d ^ 2) * (Real.sqrt (d - t) / Real.sqrt d)⁻¹ =
        (Real.sqrt d / d ^ 2) * (Real.sqrt (d - t))⁻¹ := by
      field_simp [hd_pos.ne', hsqd_pos.ne', hsqdt_pos.ne']
    rw [hrhs]
    have h1 : (1 : ℝ) ≤ Real.sqrt d / d ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hd_pos)]
      have hd2_le : d ^ 2 ≤ d := by nlinarith
      have hdsq_le : d ≤ Real.sqrt d := by
        have hsq1 : Real.sqrt d ≤ 1 := Real.sqrt_le_one.mpr hd_hi
        calc d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd_pos.le).symm
          _ ≤ Real.sqrt d * 1 := mul_le_mul_of_nonneg_left hsq1 hsqd_pos.le
          _ = Real.sqrt d := mul_one _
      exact hd2_le.trans hdsq_le
    calc (Real.sqrt (d - t))⁻¹ = 1 * (Real.sqrt (d - t))⁻¹ := (one_mul _).symm
      _ ≤ (Real.sqrt d / d ^ 2) * (Real.sqrt (d - t))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  calc (1 / 24) * ((t * Real.sqrt t)⁻¹ + (Real.sqrt (d - t))⁻¹)
      ≤ (1 / 24) * ((1 / d ^ 2) * (z * Real.sqrt z)⁻¹ + (1 / d ^ 2) * (Real.sqrt (1 - z))⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by norm_num)
    _ = (1 / (24 * d ^ 2)) * ((z * Real.sqrt z)⁻¹ + (Real.sqrt (1 - z))⁻¹) := by ring

/-- Explicit mass threshold `v_strip` above which `stripBarrier` is a strict supersolution of `stripOp`. -/
def stripMassThreshold (C_V1 C_K2 : ℝ) : ℝ :=
  let c1 := max 0 C_V1
  let c2 := max 0 C_K2
  let t0 := min ((1 : ℝ) / 8) ((1 / (60 * (c1 + 1) + 24 * (8 * c2 + 1))) ^ 2)
  let δ0 := min ((1 : ℝ) / 8) ((1 / (24 * (5 * c1 + 8 * c2 + 1))) ^ 2)
  let η0 := min t0 δ0
  max 1 (((5 / 2) * c1 / η0 + 8 * c2 + 1) / η0)

/-- Extended barrier `B_ext (m, i) = stripBarrier d (m * ε)` on `Fin (M + 1) × I`. -/
def stripBarrierExt {I : Type*} (M : ℕ) (d ε : ℝ) (p : Fin (M + 1) × I) : ℝ :=
  stripBarrier d ((p.1.1 : ℝ) * ε)

/-- Strict supersolution theorem (`stripOp B_ext > 0`) for `v ≥ stripMassThreshold C_V1 C_K2`. -/
theorem stripBarrier_supersolution
    {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℕ} (hM : 2 ≤ M)
    {L_x : I → I → ℝ} {r_bv lam w : I → ℝ}
    {G : (Fin (M - 1) × I) → (Fin (M - 1) × I) → ℝ}
    {d ε v C_V1 C_K2 : ℝ}
    (hLx : GraphLaplacian w L_x)
    (hd_lo : (1 : ℝ) / 2 ≤ d) (hd_hi : d ≤ 1) (hd_eq : d = (M : ℝ) * ε)
    (hε : 0 < ε) (hw : ∀ i, 0 < w i)
    (hlam0 : ∀ i, 0 ≤ lam i) (hG_nonneg : ∀ x z, 0 ≤ G x z)
    (hV_lb : ∀ x : Fin (M - 1) × I,
      v - C_V1 / min (stripTime M ε x.1) (d - stripTime M ε x.1) ≤
        stripPot r_bv lam G ε w x)
    (hK_ub : ∀ x : Fin (M - 1) × I,
      ∑ z : Fin (M - 1) × I, (ε * w z.2) * stripJumpKer lam G x z *
        Real.sqrt |stripTime M ε x.1 - stripTime M ε z.1| ≤ C_K2)
    (hv : stripMassThreshold C_V1 C_K2 ≤ v) :
    ∀ x : Fin (M - 1) × I,
      0 < stripOp hM L_x r_bv lam G ε w (stripBarrierExt M d ε) x := by
  intro x
  have hd_pos : 0 < d := by linarith
  have hv1 : 1 ≤ v := (le_max_left _ _).trans hv
  let c1 := max 0 C_V1
  let c2 := max 0 C_K2
  have hc1_0 : 0 ≤ c1 := le_max_left _ _
  have hc2_0 : 0 ≤ c2 := le_max_left _ _
  let t := stripTime M ε x.1
  have ht_lo : ε ≤ t := by
    dsimp [t, stripTime]
    have : (1 : ℝ) ≤ ((x.1.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
    nlinarith
  have ht_hi : t ≤ d - ε := by
    dsimp [t, stripTime]; rw [hd_eq]
    have : ((x.1.1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) - 1 := by
      have hlt : x.1.1 + 1 ≤ M - 1 := by omega
      have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := Nat.cast_sub (by omega) |>.trans (by simp)
      rw [← hM1]; exact_mod_cast hlt
    nlinarith
  have ht_pos : 0 < t := hε.trans_le ht_lo
  have hdt_pos : 0 < d - t := by linarith
  -- Evaluate the 4 pieces of stripOp B_ext at x
  unfold stripOp
  dsimp only
  -- Piece 1: spatial Laplacian of spatially constant B_ext is 0
  have hLx_zero : matAct L_x (fun j => stripBarrierExt M d ε (⟨x.1.1 + 1, by omega⟩, j)) x.2 = 0 := by
    unfold stripBarrierExt; dsimp only; exact hLx.apply_const _ _
  -- Piece 2: time second difference ≥ (1 / 24) ((t √t)⁻¹ + (√(d - t))⁻¹)
  have htime_mid : stripBarrierExt M d ε (⟨x.1.1 + 1, by omega⟩, x.2) = stripBarrier d t := rfl
  have htime_next : stripBarrierExt M d ε (⟨x.1.1 + 2, by omega⟩, x.2) = stripBarrier d (t + ε) := by
    unfold stripBarrierExt; dsimp [t, stripTime]; push_cast; ring_nf
  have htime_prev : stripBarrierExt M d ε (⟨x.1.1, by omega⟩, x.2) = stripBarrier d (t - ε) := by
    unfold stripBarrierExt; dsimp [t, stripTime]; push_cast; ring_nf
  have hdiff_lb := stripBarrier_second_diff_lb hd_lo hd_hi hε ht_lo ht_hi
  -- Piece 3: jump term ≥ - 8 c2 via 1/2-Hölder of stripBarrier
  have hB_holder : ∀ z : Fin (M - 1) × I,
      |stripBarrier d t - stripBarrier d (stripTime M ε z.1)| ≤
        8 * Real.sqrt |t - stripTime M ε z.1| := by
    intro z
    let tz := stripTime M ε z.1
    have htz_0 : 0 ≤ tz := by
      dsimp [tz, stripTime]; positivity
    have htz_d : tz ≤ d := by
      dsimp [tz, stripTime]; rw [hd_eq]
      have : ((z.1.1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : z.1.1 + 1 ≤ M)
      exact mul_le_mul_of_nonneg_right this hε.le
    have hhold := stripBarrierUnit_holder
      (z₁ := t / d) ⟨div_nonneg ht_pos.le hd_pos.le, (div_le_one hd_pos).mpr (by linarith)⟩
      (z₂ := tz / d) ⟨div_nonneg htz_0 hd_pos.le, (div_le_one hd_pos).mpr htz_d⟩
    unfold stripBarrier
    refine hhold.trans ?_
    rw [← sub_div, abs_div, abs_of_pos hd_pos, Real.sqrt_div (abs_nonneg _)]
    have hsqd : (Real.sqrt d)⁻¹ ≤ (10 : ℝ) / 7 := by
      -- d ≥ 1/2 > 49/100 ⟹ √d ≥ 7/10 ⟹ (√d)⁻¹ ≤ 10/7, and (11/2)*(10/7) = 55/7 ≤ 8!
      have hd49 : ((7 : ℝ) / 10) ^ 2 ≤ d := by linarith
      have h710 : (7 : ℝ) / 10 ≤ Real.sqrt d := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 10)]
        exact Real.sqrt_le_sqrt hd49
      exact (inv_le_iff_one_le_mul₀' (Real.sqrt_pos.mpr hd_pos)).mpr (by linarith)
    calc (11 / 2) * (Real.sqrt |t - tz| / Real.sqrt d)
        = ((11 / 2) * (Real.sqrt d)⁻¹) * Real.sqrt |t - tz| := by ring
      _ ≤ (((11 : ℝ) / 2) * (10 / 7)) * Real.sqrt |t - tz| :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ ≤ 8 * Real.sqrt |t - tz| :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  have hjump_lb : - (8 * c2) ≤
      ∑ z : Fin (M - 1) × I, (ε * w z.2) * stripJumpKer lam G x z *
        (stripBarrierExt M d ε (⟨x.1.1 + 1, by omega⟩, x.2) -
         stripBarrierExt M d ε (⟨z.1.1 + 1, by omega⟩, z.2)) := by
    have habs : |∑ z : Fin (M - 1) × I, (ε * w z.2) * stripJumpKer lam G x z *
        (stripBarrierExt M d ε (⟨x.1.1 + 1, by omega⟩, x.2) -
         stripBarrierExt M d ε (⟨z.1.1 + 1, by omega⟩, z.2))| ≤ 8 * c2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum : (∑ z : Fin (M - 1) × I, |(ε * w z.2) * stripJumpKer lam G x z *
          (stripBarrierExt M d ε (⟨x.1.1 + 1, by omega⟩, x.2) -
           stripBarrierExt M d ε (⟨z.1.1 + 1, by omega⟩, z.2))|) ≤
          8 * ∑ z : Fin (M - 1) × I, (ε * w z.2) * stripJumpKer lam G x z *
            Real.sqrt |t - stripTime M ε z.1| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        have hK0 : 0 ≤ (ε * w z.2) * stripJumpKer lam G x z :=
          mul_nonneg (mul_nonneg hε.le (hw z.2).le)
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hlam0 x.2)) (hlam0 z.2))
              (pow_nonneg (hG_nonneg x z) 3))
        rw [abs_mul, abs_of_nonneg hK0]
        have hz_eq : stripBarrierExt M d ε (⟨z.1.1 + 1, by omega⟩, z.2) =
            stripBarrier d (stripTime M ε z.1) := rfl
        rw [htime_mid, hz_eq]
        calc (ε * w z.2) * stripJumpKer lam G x z * |stripBarrier d t - stripBarrier d (stripTime M ε z.1)|
            ≤ (ε * w z.2) * stripJumpKer lam G x z * (8 * Real.sqrt |t - stripTime M ε z.1|) :=
              mul_le_mul_of_nonneg_left (hB_holder z) hK0
          _ = 8 * ((ε * w z.2) * stripJumpKer lam G x z * Real.sqrt |t - stripTime M ε z.1|) := by
              ring
      exact hsum.trans (mul_le_mul_of_nonneg_left
        ((hK_ub x).trans (le_max_right 0 C_K2)) (by norm_num))
    exact neg_le_of_abs_le habs
  -- Piece 4: B(t) bounds and potential lower bound
  have hB_bounds := stripBarrierUnit_bounds
    (div_nonneg ht_pos.le hd_pos.le) ((div_le_one hd_pos).mpr (by linarith))
  have hB_pos : 0 < stripBarrier d t := by
    unfold stripBarrier
    have : 0 < 1 - t / d := sub_pos.mpr ((div_lt_one hd_pos).mpr (by linarith))
    linarith [hB_bounds.1]
  have hB_le_52 : stripBarrier d t ≤ (5 : ℝ) / 2 := by
    unfold stripBarrier
    have : 1 - t / d ≤ 1 := by have : 0 ≤ t / d := div_nonneg ht_pos.le hd_pos.le; linarith
    linarith [hB_bounds.2]
  have hB_le_5dt : stripBarrier d t ≤ 5 * (d - t) := by
    unfold stripBarrier
    have h1 : 1 - t / d = (d - t) / d := by field_simp [hd_pos.ne']
    have h2 : (d - t) / d ≤ 2 * (d - t) := by
      rw [div_le_iff₀ hd_pos]; nlinarith
    linarith [hB_bounds.2]
  have hB_ge_dt : d - t ≤ stripBarrier d t := by
    unfold stripBarrier
    have h1 : 1 - t / d = (d - t) / d := by field_simp [hd_pos.ne']
    have h2 : d - t ≤ (d - t) / d := (le_div_iff₀ hd_pos).mpr (by nlinarith)
    linarith [hB_bounds.1]
  have hV_B_lb : (v - c1 / min t (d - t)) * stripBarrier d t ≤
      stripPot r_bv lam G ε w x * stripBarrier d t := by
    refine mul_le_mul_of_nonneg_right ?_ hB_pos.le
    have := hV_lb x
    have hc1_le : C_V1 / min t (d - t) ≤ c1 / min t (d - t) :=
      div_le_div_of_nonneg_right (le_max_right 0 C_V1) (lt_min ht_pos hdt_pos).le
    change v - C_V1 / min t (d - t) ≤ _ at this
    linarith
  rw [hLx_zero, zero_sub, htime_mid, htime_next, htime_prev]
  simp_rw [htime_mid] at hjump_lb
  -- Three-region case analysis on t ∈ (0, d)
  let t0 := min ((1 : ℝ) / 8) ((1 / (60 * (c1 + 1) + 24 * (8 * c2 + 1))) ^ 2)
  let δ0 := min ((1 : ℝ) / 8) ((1 / (24 * (5 * c1 + 8 * c2 + 1))) ^ 2)
  have ht0_pos : 0 < t0 := by
    dsimp [t0]; refine lt_min (by norm_num) (sq_pos_of_pos (one_div_pos.mpr (by positivity)))
  have hδ0_pos : 0 < δ0 := by
    dsimp [δ0]; refine lt_min (by norm_num) (sq_pos_of_pos (one_div_pos.mpr (by positivity)))
  by_cases hnear0 : t ≤ t0
  · -- Near t = 0: min t (d - t) = t, B ≤ 5/2, and (1/24)(t √t)⁻¹ dominates (5/2) c1 / t + 8 c2 + 1
    have ht_18 : t ≤ (1 : ℝ) / 8 := hnear0.trans (min_le_left _ _)
    have hmin_t : min t (d - t) = t := min_eq_left (by linarith)
    rw [hmin_t] at hV_B_lb
    have hsq_t : Real.sqrt t ≤ 1 / (60 * (c1 + 1) + 24 * (8 * c2 + 1)) := by
      have h1 : t ≤ (1 / (60 * (c1 + 1) + 24 * (8 * c2 + 1))) ^ 2 :=
        hnear0.trans (min_le_right _ _)
      rw [← Real.sqrt_sq (one_div_pos.mpr (by positivity)).le]
      exact Real.sqrt_le_sqrt h1
    have hinv_sqt : 60 * (c1 + 1) + 24 * (8 * c2 + 1) ≤ (Real.sqrt t)⁻¹ :=
      (le_inv_comm₀ (by positivity) (Real.sqrt_pos.mpr ht_pos)).mpr (by simpa [one_div] using hsq_t)
    have h1_le_tinv : (1 : ℝ) ≤ t⁻¹ := (one_le_inv₀ ht_pos).mpr (by linarith)
    have hdom : (5 / 2) * c1 * t⁻¹ + (8 * c2 + 1) ≤ (1 / 24) * (t * Real.sqrt t)⁻¹ := by
      have hfac : (1 / 24) * (t * Real.sqrt t)⁻¹ = ((1 / 24) * (Real.sqrt t)⁻¹) * t⁻¹ := by
        rw [mul_inv]; ring
      rw [hfac]
      have hmul : ((5 / 2) * (c1 + 1) + (8 * c2 + 1)) * t⁻¹ ≤ ((1 / 24) * (Real.sqrt t)⁻¹) * t⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr ht_pos.le)
      have hlin : (8 * c2 + 1) * 1 ≤ (8 * c2 + 1) * t⁻¹ :=
        mul_le_mul_of_nonneg_left h1_le_tinv (by positivity)
      nlinarith [inv_nonneg.mpr ht_pos.le]
    have hpot_loss : - ((5 / 2) * c1 * t⁻¹) ≤ (v - c1 / t) * stripBarrier d t := by
      have hvB0 : 0 ≤ v * stripBarrier d t := mul_nonneg (by linarith) hB_pos.le
      have hcB : (c1 / t) * stripBarrier d t ≤ (5 / 2) * c1 * t⁻¹ := by
        calc (c1 / t) * stripBarrier d t
            ≤ (c1 / t) * (5 / 2) := mul_le_mul_of_nonneg_left hB_le_52 (div_nonneg hc1_0 ht_pos.le)
          _ = (5 / 2) * c1 * t⁻¹ := by ring
      linarith
    have hpos_dt : 0 ≤ (1 / 24) * (Real.sqrt (d - t))⁻¹ := by positivity
    linarith
  · by_cases hneard : d - t ≤ δ0
    · -- Near t = d: min t (d - t) = d - t, B(t) ≤ 5 (d - t), so potential loss ≤ 5 c1 (bounded!),
      -- dominated by (1 / 24) (√(d - t))⁻¹ ≥ 5 c1 + 8 c2 + 1
      have hdt_18 : d - t ≤ (1 : ℝ) / 8 := hneard.trans (min_le_left _ _)
      have hmin_dt : min t (d - t) = d - t := min_eq_right (by linarith)
      rw [hmin_dt] at hV_B_lb
      have hsq_dt : Real.sqrt (d - t) ≤ 1 / (24 * (5 * c1 + 8 * c2 + 1)) := by
        have h1 : d - t ≤ (1 / (24 * (5 * c1 + 8 * c2 + 1))) ^ 2 :=
          hneard.trans (min_le_right _ _)
        rw [← Real.sqrt_sq (one_div_pos.mpr (by positivity)).le]
        exact Real.sqrt_le_sqrt h1
      have hinv_sqdt : 24 * (5 * c1 + 8 * c2 + 1) ≤ (Real.sqrt (d - t))⁻¹ :=
        (le_inv_comm₀ (by positivity) (Real.sqrt_pos.mpr hdt_pos)).mpr
          (by simpa [one_div] using hsq_dt)
      have hpot_loss : - (5 * c1) ≤ (v - c1 / (d - t)) * stripBarrier d t := by
        have hvB0 : 0 ≤ v * stripBarrier d t := mul_nonneg (by linarith) hB_pos.le
        have hcB : (c1 / (d - t)) * stripBarrier d t ≤ 5 * c1 := by
          calc (c1 / (d - t)) * stripBarrier d t
              ≤ (c1 / (d - t)) * (5 * (d - t)) :=
                mul_le_mul_of_nonneg_left hB_le_5dt (div_nonneg hc1_0 hdt_pos.le)
            _ = 5 * c1 := by field_simp [hdt_pos.ne']
        linarith
      have hpos_t : 0 ≤ (1 / 24) * (t * Real.sqrt t)⁻¹ := by positivity
      linarith
    · -- Interior: t > t0 and d - t > δ0, so min t (d - t) ≥ η0 and B(t) ≥ d - t ≥ η0
      let η0 := min t0 δ0
      have hη0_pos : 0 < η0 := lt_min ht0_pos hδ0_pos
      have ht_ge : η0 ≤ t := (min_le_left _ _).trans (lt_of_not_ge hnear0).le
      have hdt_ge : η0 ≤ d - t := (min_le_right _ _).trans (lt_of_not_ge hneard).le
      have hmin_ge : η0 ≤ min t (d - t) := le_min ht_ge hdt_ge
      have hB_ge : η0 ≤ stripBarrier d t := hdt_ge.trans hB_ge_dt
      have hv_η : ((5 / 2) * c1 / η0 + 8 * c2 + 1) / η0 ≤ v :=
        (le_max_right _ _).trans hv
      have hvB : (5 / 2) * c1 / η0 + 8 * c2 + 1 ≤ v * stripBarrier d t := by
        calc (5 / 2) * c1 / η0 + 8 * c2 + 1
            = (((5 / 2) * c1 / η0 + 8 * c2 + 1) / η0) * η0 := by field_simp [hη0_pos.ne']
          _ ≤ v * stripBarrier d t :=
              mul_le_mul hv_η hB_ge hη0_pos.le (by linarith)
      have hcB : (c1 / min t (d - t)) * stripBarrier d t ≤ (5 / 2) * c1 / η0 := by
        have h1 : c1 / min t (d - t) ≤ c1 / η0 :=
          div_le_div_of_nonneg_left hc1_0 hη0_pos hmin_ge
        calc (c1 / min t (d - t)) * stripBarrier d t
            ≤ (c1 / η0) * (5 / 2) :=
              mul_le_mul h1 hB_le_52 hB_pos.le (div_nonneg hc1_0 hη0_pos.le)
          _ = (5 / 2) * c1 / η0 := by ring
      have hdiff_pos : 0 ≤ (1 / 24) * ((t * Real.sqrt t)⁻¹ + (Real.sqrt (d - t))⁻¹) := by positivity
      rw [sub_mul] at hV_B_lb
      linarith

/-- Discrete Maximum Principle on the strip `D = Fin (M - 1) × I` for `u / B`:
if `ℒ u ≤ 0` and `ℒ B > 0` on `D`, `B > 0` on `D`, `0 ≤ B` on the boundary `{0, M}`, and
`u ≤ B` on `{0, M}`, then `u ≤ B` everywhere on the closed strip `Fin (M + 1) × I`!
(Handles arbitrary signed potential `stripPot` by subtracting `α B` at a positive maximum `α > 1`
of `u / B` so `(u - α B)(x₀) = 0`.) -/
theorem strip_maximum_principle
    {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℕ} (hM : 2 ≤ M)
    {L_x : I → I → ℝ} {r_bv lam w : I → ℝ}
    {G : (Fin (M - 1) × I) → (Fin (M - 1) × I) → ℝ}
    {ε : ℝ} {u B : Fin (M + 1) × I → ℝ}
    (hLx : GraphLaplacian w L_x)
    (hε : 0 < ε) (hw : ∀ i, 0 < w i)
    (hlam0 : ∀ i, 0 ≤ lam i) (hG_nonneg : ∀ x z, 0 ≤ G x z)
    (hB_pos : ∀ x : Fin (M - 1) × I, 0 < B (⟨x.1.1 + 1, by omega⟩, x.2))
    (hB_bd0 : ∀ i : I, 0 ≤ B (⟨0, by omega⟩, i))
    (hB_bdM : ∀ i : I, 0 ≤ B (⟨M, by omega⟩, i))
    (hu_bd0 : ∀ i : I, u (⟨0, by omega⟩, i) ≤ B (⟨0, by omega⟩, i))
    (hu_bdM : ∀ i : I, u (⟨M, by omega⟩, i) ≤ B (⟨M, by omega⟩, i))
    (hu_sub : ∀ x : Fin (M - 1) × I, stripOp hM L_x r_bv lam G ε w u x ≤ 0)
    (hB_sup : ∀ x : Fin (M - 1) × I, 0 < stripOp hM L_x r_bv lam G ε w B x) :
    ∀ p : Fin (M + 1) × I, u p ≤ B p := by
  by_cases hne : Nonempty I
  · have hD_ne : (Finset.univ : Finset (Fin (M - 1) × I)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (by obtain ⟨i₀⟩ := hne; exact ⟨(⟨0, by omega⟩, i₀)⟩)
    let ratio : Fin (M - 1) × I → ℝ := fun x =>
      u (⟨x.1.1 + 1, by omega⟩, x.2) / B (⟨x.1.1 + 1, by omega⟩, x.2)
    obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image Finset.univ ratio hD_ne
    have hmax : ∀ z : Fin (M - 1) × I, ratio z ≤ ratio x₀ :=
      fun z => hx₀_max z (Finset.mem_univ z)
    -- Show ratio x₀ ≤ 1 by contradiction
    have hratio_le1 : ratio x₀ ≤ 1 := by
      by_contra hgt
      have hα_gt1 : 1 < ratio x₀ := lt_of_not_ge hgt
      let α := ratio x₀
      let diff : Fin (M + 1) × I → ℝ := fun p => 1 * u p + (- α) * B p
      -- Check diff ≤ 0 everywhere on Fin (M + 1) × I
      have hdiff_nonpos : ∀ p : Fin (M + 1) × I, diff p ≤ 0 := by
        intro p
        dsimp [diff]
        by_cases h0 : p.1.1 = 0
        · have hp : p = (⟨0, by omega⟩, p.2) := Prod.ext (Fin.ext h0) rfl
          rw [hp]
          have hu0 := hu_bd0 p.2; have hb0 := hB_bd0 p.2
          nlinarith
        · by_cases htop : p.1.1 = M
          · have hp : p = (⟨M, by omega⟩, p.2) := Prod.ext (Fin.ext htop) rfl
            rw [hp]
            have huM := hu_bdM p.2; have hbM := hB_bdM p.2
            nlinarith
          · let z : Fin (M - 1) × I := (⟨p.1.1 - 1, by omega⟩, p.2)
            have hp : p = (⟨z.1.1 + 1, by omega⟩, z.2) :=
              Prod.ext (Fin.ext (by dsimp [z]; omega)) rfl
            rw [hp]
            have hrz : ratio z ≤ α := hmax z
            have hBz := hB_pos z
            have huz : u (⟨z.1.1 + 1, by omega⟩, z.2) ≤ α * B (⟨z.1.1 + 1, by omega⟩, z.2) :=
              (div_le_iff₀ hBz).mp hrz
            linarith
      -- At x₀, diff (⟨x₀.1.1 + 1, _⟩, x₀.2) = 0
      have hdiff_zero : diff (⟨x₀.1.1 + 1, by omega⟩, x₀.2) = 0 := by
        dsimp [diff, α, ratio]
        have hB0 := (hB_pos x₀).ne'
        field_simp [hB0]; ring
      -- Therefore stripOp diff x₀ ≥ 0 by signs of off-diagonals and zero at x₀
      have hop_nonneg : 0 ≤ stripOp hM L_x r_bv lam G ε w diff x₀ := by
        unfold stripOp
        dsimp only
        rw [hdiff_zero]
        have h1 : 0 ≤ matAct L_x (fun j => diff (⟨x₀.1.1 + 1, by omega⟩, j)) x₀.2 := by
          refine hLx.nonneg_at_max (fun j => diff (⟨x₀.1.1 + 1, by omega⟩, j)) (x₀ := x₀.2) ?_
          intro j; rw [hdiff_zero]; exact hdiff_nonpos _
        have h2 : 0 ≤ - ((diff (⟨x₀.1.1 + 2, by omega⟩, x₀.2) +
            diff (⟨x₀.1.1, by omega⟩, x₀.2) - 2 * 0) / ε ^ 2) := by
          have hn := hdiff_nonpos (⟨x₀.1.1 + 2, by omega⟩, x₀.2)
          have hp := hdiff_nonpos (⟨x₀.1.1, by omega⟩, x₀.2)
          have hnum : diff (⟨x₀.1.1 + 2, by omega⟩, x₀.2) +
              diff (⟨x₀.1.1, by omega⟩, x₀.2) - 2 * 0 ≤ 0 := by linarith
          exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg ε))
        have h3 : 0 ≤ ∑ z : Fin (M - 1) × I, (ε * w z.2) * stripJumpKer lam G x₀ z *
            (0 - diff (⟨z.1.1 + 1, by omega⟩, z.2)) := by
          refine Finset.sum_nonneg fun z _ => ?_
          have hK0 : 0 ≤ (ε * w z.2) * stripJumpKer lam G x₀ z :=
            mul_nonneg (mul_nonneg hε.le (hw z.2).le)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hlam0 x₀.2)) (hlam0 z.2))
                (pow_nonneg (hG_nonneg x₀ z) 3))
          have hdz := hdiff_nonpos (⟨z.1.1 + 1, by omega⟩, z.2)
          exact mul_nonneg hK0 (by linarith)
        have h4 : stripPot r_bv lam G ε w x₀ * 0 = 0 := mul_zero _
        linarith
      -- On the other hand, linearity gives stripOp diff x₀ = stripOp u x₀ - α * stripOp B x₀ < 0!
      have hop_neg : stripOp hM L_x r_bv lam G ε w diff x₀ < 0 := by
        dsimp [diff]
        rw [stripOp_linear]
        have hu0 := hu_sub x₀
        have hB0 := hB_sup x₀
        nlinarith
      linarith
    -- Deduce u p ≤ B p for all p : Fin (M + 1) × I
    intro p
    by_cases h0 : p.1.1 = 0
    · have hp : p = (⟨0, by omega⟩, p.2) := Prod.ext (Fin.ext h0) rfl
      rw [hp]; exact hu_bd0 p.2
    · by_cases htop : p.1.1 = M
      · have hp : p = (⟨M, by omega⟩, p.2) := Prod.ext (Fin.ext htop) rfl
        rw [hp]; exact hu_bdM p.2
      · let z : Fin (M - 1) × I := (⟨p.1.1 - 1, by omega⟩, p.2)
        have hp : p = (⟨z.1.1 + 1, by omega⟩, z.2) :=
          Prod.ext (Fin.ext (by dsimp [z]; omega)) rfl
        rw [hp]
        have hrz : ratio z ≤ 1 := (hmax z).trans hratio_le1
        have hBz := hB_pos z
        have := (div_le_iff₀ hBz).mp hrz
        linarith
  · intro p; exact False.elim (hne ⟨p.2⟩)

/-- **Lemma 7.2 (`fr_flux`)**:
For `v ≥ stripMassThreshold C_V1 C_K2`, the strip boundary-row flux `stripFluxU` satisfies
`u(t, i) ≤ stripBarrier d t` at every interior row, and in particular at the far facing row
`t = d - ε` (`m = M - 1`):
`stripFluxU (M - 1, i) = ε⁻¹ ∑_j w_j G((d - ε, i), (ε, j)) ≤ 5 ε`
uniformly in the spatial graph `(I, w)`, `1/2 ≤ d ≤ 1`, `0 < ε`, and `M = d / ε ≥ 2`! -/
theorem fr_flux
    {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℕ} (hM : 2 ≤ M)
    {L_x : I → I → ℝ} {r_bv lam w : I → ℝ}
    {G : (Fin (M - 1) × I) → (Fin (M - 1) × I) → ℝ}
    {d ε v C_V1 C_K2 : ℝ}
    (hLx : GraphLaplacian w L_x)
    (hd_lo : (1 : ℝ) / 2 ≤ d) (hd_hi : d ≤ 1) (hd_eq : d = (M : ℝ) * ε)
    (hε : 0 < ε) (hw : ∀ i, 0 < w i)
    (hlam0 : ∀ i, 0 ≤ lam i) (hG_nonneg : ∀ x z, 0 ≤ G x z)
    (hskel1 : ∀ y x : Fin (M - 1) × I,
      stripOp hM L_x r_bv lam G ε w (stripExtZero hM (fun u => G u y)) x ≤
        if x = y then (ε * w y.2)⁻¹ else 0)
    (hV_lb : ∀ x : Fin (M - 1) × I,
      v - C_V1 / min (stripTime M ε x.1) (d - stripTime M ε x.1) ≤
        stripPot r_bv lam G ε w x)
    (hK_ub : ∀ x : Fin (M - 1) × I,
      ∑ z : Fin (M - 1) × I, (ε * w z.2) * stripJumpKer lam G x z *
        Real.sqrt |stripTime M ε x.1 - stripTime M ε z.1| ≤ C_K2)
    (hv : stripMassThreshold C_V1 C_K2 ≤ v) :
    (∀ p : Fin (M + 1) × I, stripFluxU hM ε w G p ≤ stripBarrierExt M d ε p) ∧
    (∀ i : I, stripFluxU hM ε w G (⟨M - 1, by omega⟩, i) ≤ 5 * ε) := by
  have hd_pos : 0 < d := by linarith
  have hB_pos : ∀ x : Fin (M - 1) × I,
      0 < stripBarrierExt M d ε (⟨x.1.1 + 1, by omega⟩, x.2) := by
    intro x
    unfold stripBarrierExt stripBarrier
    have ht_lt_d : ((x.1.1 + 1 : ℕ) : ℝ) * ε < d := by
      rw [hd_eq]; exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : x.1.1 + 1 < M)) hε
    have ht0 : 0 ≤ ((x.1.1 + 1 : ℕ) : ℝ) * ε := by positivity
    have hb := stripBarrierUnit_bounds (div_nonneg ht0 hd_pos.le) ((div_le_one hd_pos).mpr ht_lt_d.le)
    have : 0 < 1 - ((x.1.1 + 1 : ℕ) : ℝ) * ε / d :=
      sub_pos.mpr ((div_lt_one hd_pos).mpr ht_lt_d)
    linarith [hb.1]
  have hB0 : ∀ i : I, stripBarrierExt M d ε (⟨0, by omega⟩, i) = 1 := by
    intro i; unfold stripBarrierExt stripBarrier; simp [stripBarrierUnit_zero]
  have hBM : ∀ i : I, stripBarrierExt M d ε (⟨M, by omega⟩, i) = 0 := by
    intro i; unfold stripBarrierExt stripBarrier
    dsimp
    rw [← hd_eq, div_self hd_pos.ne', stripBarrierUnit_one]
  have hu0 : ∀ i : I, stripFluxU hM ε w G (⟨0, by omega⟩, i) = 1 := by
    intro i; unfold stripFluxU; simp
  have huM : ∀ i : I, stripFluxU hM ε w G (⟨M, by omega⟩, i) = 0 := by
    intro i; unfold stripFluxU
    have hM0 : (M : ℕ) ≠ 0 := by omega
    simp [hM0]
  have hmp := strip_maximum_principle hM hLx hε hw hlam0 hG_nonneg hB_pos
    (fun i => by rw [hB0 i]; norm_num)
    (fun i => by rw [hBM i])
    (fun i => by rw [hu0 i, hB0 i])
    (fun i => by rw [huM i, hBM i])
    (strip_flux_subsolution hM hε hw hskel1)
    (stripBarrier_supersolution hM hLx hd_lo hd_hi hd_eq hε hw hlam0 hG_nonneg hV_lb hK_ub hv)
  refine ⟨hmp, fun i => (hmp (⟨M - 1, by omega⟩, i)).trans ?_⟩
  unfold stripBarrierExt stripBarrier
  dsimp
  have hM1 : ((M - 1 : ℕ) : ℝ) * ε = d - ε := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, one_mul, ← hd_eq]
  rw [hM1]
  have ht0 : 0 ≤ d - ε := by
    have : 2 * ε ≤ d := by
      rw [hd_eq]
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith
    linarith
  have hb := (stripBarrierUnit_bounds (div_nonneg ht0 hd_pos.le)
    ((div_le_one hd_pos).mpr (by linarith))).2
  have h1z : 1 - (d - ε) / d = ε / d := by field_simp [hd_pos.ne']; ring
  rw [h1z] at hb
  have hεd : ε / d ≤ 2 * ε := (div_le_iff₀ hd_pos).mpr (by nlinarith)
  linarith

end Ordered.Thermal
end
end
