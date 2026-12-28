-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoLimitForm

/-! The missing edges at the two spheres. A test which vanishes at both times has opposite radial fluxes in the two copies, and the edges between the copies control the jump. A test which is constant in time near the spheres is cut off instead. Every test is a sum of the two kinds. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable {P : Physical} {v : E} {a : Motion.Axes v} {F : Factor P}

theorem Close.mono {r s : ℝ} (h : r ≤ s) {z : E} (hz : Close P r z) : Close P s z :=
  hz.imp (fun h' => h'.trans (by linarith)) (fun h' => h'.trans (by linarith))

theorem Close.step {h : ℝ} {z e : E} (hz : Close P h z) (he : ‖e‖ ≤ 2*h) :
    Close P (2*h) (z + e) := by
  have h1 : |‖z + e‖ - ‖z‖| ≤ 2*h := by
    have := abs_norm_sub_norm_le (z+e) z
    rw [add_sub_cancel_left] at this
    exact this.trans he
  have h2 (c : ℝ) (hc : |‖z‖ - c| ≤ 2*h) : |‖z + e‖ - c| ≤ 2*(2*h) := by
    rw [show ‖z + e‖ - c = (‖z + e‖ - ‖z‖) + (‖z‖ - c) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  exact hz.imp (h2 _) (h2 _)

/-- A cutoff which vanishes near the spheres sees no missing edge. -/
theorem Folded.miss_zero {n : ℕ} {C : ℝ} (Z : P.Folded a F n C) {ξ : ℝ → ℝ} (χ : ℝ → ℝ)
    (Y : Angular) {h : ℝ} (hh : 2*mesh n ≤ h)
    (hξ : ∀ b, ∀ z, Close P h z → ξ (P.heightTime b ‖z‖) = 0) (i : Z.I) :
    Z.miss ξ χ Y i = 0 := by
  have hm := mesh_pos n
  apply Finset.sum_eq_zero
  intro s _
  split_ifs with hs
  · rfl
  · have h1 := (Z.outer_close ⟨s,hs⟩).2
    have h2 := h1.step (e := hop n s) (by rw [Folded.step_norm]; linarith)
    rw [edge, hξ _ _ (h1.mono (by linarith)), hξ _ _ (h2.mono hh)]
    simp

/-- Fluxes through one missing edge in the two copies. -/
theorem edge_fold (χ : Twice) (hχ : Function.Periodic χ.f P.period) (h0 : χ.f 0 = 0)
    (h1 : χ.f (P.period/2) = 0) (Y : Angular) : ∃ K, 0 ≤ K ∧ ∀ n, 2*mesh n ≤ P.R/8 →
      ∀ b, ∀ z ∈ P.shell, ∀ s, Close P (mesh n) z →
        |P.edge F b (fun _ => 1) χ.f Y z (z + hop n s)| ≤ K*mesh n ∧
        |P.edge F b (fun _ => 1) χ.f Y z (z + hop n s) +
          P.edge F (!b) (fun _ => 1) χ.f Y z (z + hop n s)| ≤ K*mesh n^2 := by
  have hR := P.radius_pos
  have hbound {φ : Bool → E → ℝ} (hφ : ∀ b, ContinuousOn (φ b) {0}ᶜ) :
      ∃ M, 0 ≤ M ∧ ∀ b, ∀ z ∈ collar (P.R/2) (5*P.R+P.R/2), |φ b z| ≤ M := by
    choose M hM using fun b => (collar_compact (P.R/2) (5*P.R+P.R/2)).exists_bound_of_continuousOn
      ((hφ b).mono (collar_ne (half_pos hR)))
    refine ⟨|M false| + |M true|, by positivity, fun b z hz => (hM b z hz).trans ?_⟩
    cases b
    · linarith [le_abs_self (M false), abs_nonneg (M true)]
    · linarith [le_abs_self (M true), abs_nonneg (M false)]
  obtain ⟨M,hM0,hM⟩ := hbound fun b => amp_cont (P := P) b F.twice round
  obtain ⟨H,hH0,hH⟩ := hbound (φ := fun _ => Y.H) fun _ => Y.smooth.continuousOn
  choose L hL0 hL using fun b => step_bound (wave_smooth (P := P) b χ Y) (r := P.R) (s := 5*P.R) hR
  obtain ⟨B,hB0,hB⟩ := fold_bounds χ hχ
  obtain ⟨A,hA0,hA⟩ := fold_bounds (P := P) F.twice F.periodic
  let L' := L false + L true
  have hL' (b : Bool) : L b ≤ L' := by
    cases b
    · exact le_add_of_nonneg_right (hL0 true)
    · exact le_add_of_nonneg_left (hL0 false)
  have hL'0 : 0 ≤ L' := add_nonneg (hL0 _) (hL0 _)
  let K := M^2*L' + M^2*(8*B*H) + 8*M*A*L'
  refine ⟨K, by positivity, fun n hn b z hz s hc => ?_⟩
  have hm := mesh_pos n
  obtain ⟨h,hh,hs⟩ := step_cases n s
  let y := z + hop n s
  have hzc : z ∈ collar (P.R/2) (5*P.R+P.R/2) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hyc : y ∈ collar (P.R/2) (5*P.R+P.R/2) := by
    change z + hop n s ∈ _
    rw [hs]; exact collar_step hz (axis_norm _) (by rw [hh]; linarith)
  have hz0 : z ≠ 0 := collar_ne (half_pos hR) hzc
  have hy0 : y ≠ 0 := collar_ne (half_pos hR) hyc
  have hc1 : Close P (2*mesh n) z := hc.mono (by linarith)
  have hc2 : Close P (2*mesh n) y := hc.step (by rw [Folded.step_norm]; linarith)
  let p (b : Bool) := P.amp b F.twice.f round
  let ψ (b : Bool) := P.wave b χ.f Y
  have he (b : Bool) : P.edge F b (fun _ => 1) χ.f Y z y = p b z * p b y * (ψ b z - ψ b y) := by
    rw [edge, root_conformal F b hz0 hy0]
    simp only [p, ψ, Factor.twice]
    ring
  have hd (b : Bool) : |ψ b z - ψ b y| ≤ L'*mesh n := by
    change |ψ b z - ψ b (z + hop n s)| ≤ _
    rw [hs, abs_sub_comm]
    refine (hL b h (by rw [hh]; linarith) s.1 z hz).trans ?_
    rw [hh]; exact mul_le_mul_of_nonneg_right (hL' _) hm.le
  have hp (b : Bool) {x : E} (hx : x ∈ collar (P.R/2) (5*P.R+P.R/2)) : |p b x| ≤ M := hM b x hx
  -- the sum of the two copies of the test is of second order
  have hsum {x : E} (hx : x ∈ collar (P.R/2) (5*P.R+P.R/2)) (hcx : Close P (2*mesh n) x) :
      |ψ b x + ψ (!b) x| ≤ 4*B*H*mesh n^2 := by
    have h2 := (hB (2*mesh n) (by linarith) hn x hcx).2 h0 h1
    have h3 : ψ b x + ψ (!b) x = (χ.f (P.heightTime false ‖x‖) + χ.f (P.heightTime true ‖x‖)) *
        Y.H x := by cases b <;> simp [ψ, wave] <;> ring
    rw [h3, abs_mul]
    refine (mul_le_mul h2 (hH b x hx) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hdiff {x : E} (hx : x ∈ collar (P.R/2) (5*P.R+P.R/2)) (hcx : Close P (2*mesh n) x) :
      |p (!b) x - p b x| ≤ 4*A*mesh n := by
    have h2 := (hA (2*mesh n) (by linarith) hn x hcx).1
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (collar_ne (half_pos hR) hx)
    have h3 : |p (!b) x - p b x| = √(P.R/‖x‖) *
        |F.twice.f (P.heightTime false ‖x‖) - F.twice.f (P.heightTime true ‖x‖)| := by
      rw [← abs_of_nonneg (sqrt_nonneg (P.R/‖x‖)), ← abs_mul]
      cases b
      · rw [abs_sub_comm]
        simp only [p, amp, round, mul_one, Bool.not_false, mul_sub, abs_of_nonneg (sqrt_nonneg _)]
      · simp only [p, amp, round, mul_one, Bool.not_true, mul_sub, abs_of_nonneg (sqrt_nonneg _)]
    have h4 : √(P.R/‖x‖) ≤ 2 := by
      apply sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ hxn]
      linarith [hx.1]
    rw [h3]
    refine (mul_le_mul h4 h2 (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
  change |P.edge F b _ χ.f Y z y| ≤ _ ∧ |P.edge F b _ χ.f Y z y + P.edge F (!b) _ χ.f Y z y| ≤ _
  rw [he, he]
  constructor
  · rw [abs_mul, abs_mul]
    calc _ ≤ M*M*(L'*mesh n) := mul_le_mul (mul_le_mul (hp b hzc) (hp b hyc) (abs_nonneg _) hM0)
          (hd b) (abs_nonneg _) (by positivity)
      _ = M^2*L'*mesh n := by ring
      _ ≤ K*mesh n := by
          apply mul_le_mul_of_nonneg_right _ hm.le
          have : 0 ≤ M^2*(8*B*H) + 8*M*A*L' := by positivity
          unfold K; linarith
  · have hsp : p b z * p b y * (ψ b z - ψ b y) + p (!b) z * p (!b) y * (ψ (!b) z - ψ (!b) y) =
        p b z * p b y * ((ψ b z + ψ (!b) z) - (ψ b y + ψ (!b) y)) +
        ((p (!b) z - p b z) * p (!b) y + p b z * (p (!b) y - p b y)) * (ψ (!b) z - ψ (!b) y) := by
      ring
    rw [hsp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have g1 : |p b z| * |p b y| * |(ψ b z + ψ (!b) z) - (ψ b y + ψ (!b) y)| ≤
        M*M*(4*B*H*mesh n^2 + 4*B*H*mesh n^2) :=
      mul_le_mul (mul_le_mul (hp b hzc) (hp b hyc) (abs_nonneg _) hM0)
        ((abs_sub _ _).trans (add_le_add (hsum hzc hc1) (hsum hyc hc2)))
        (abs_nonneg _) (by positivity)
    have g2 : |(p (!b) z - p b z) * p (!b) y + p b z * (p (!b) y - p b y)| ≤
        4*A*mesh n*M + M*(4*A*mesh n) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (hdiff hzc hc1) (hp _ hyc) (abs_nonneg _) (by positivity))
        (mul_le_mul (hp _ hzc) (hdiff hyc hc2) (abs_nonneg _) hM0)
    refine (add_le_add g1 (mul_le_mul g2 (hd (!b)) (abs_nonneg _) (by positivity))).trans ?_
    have h5 : 0 ≤ M^2*L'*mesh n^2 := by positivity
    unfold K
    linarith

variable (a) in
/-- The missing edges of a test which vanishes on both spheres. -/
theorem miss_small (χ : Twice) (hχ : Function.Periodic χ.f P.period) (h0 : χ.f 0 = 0)
    (h1 : χ.f (P.period/2) = 0) (Y : Angular) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ n, mesh n < δ → ∀ (Z : P.Folded a F n C) (u : Z.I → ℝ),
      |mesh n * ∑ i, u i * Z.miss (fun _ => 1) χ.f Y i| ≤ ε * Z.size u := by
  have hR := P.radius_pos
  obtain ⟨K,hK0,hK⟩ := edge_fold (F := F) χ hχ h0 h1 Y
  let C' := |C|
  let J := 6*K*(√(2*C') + C')
  have hJ : 0 ≤ J := by positivity
  let κ := (ε/(J+1))^2
  obtain ⟨ρ,hρ,hκ⟩ := P.rim_small a F (ε := κ) (by positivity)
  refine ⟨min (ρ/4) (P.R/16), lt_min (by positivity) (by positivity), fun n hn Z u => ?_⟩
  rw [lt_min_iff] at hn
  have hm := mesh_pos n
  have hm3 : 0 < mesh n^3 := pow_pos hm 3
  have hC : C ≤ C' := le_abs_self C
  let m := Z.miss (fun _ => 1) χ.f Y
  let O (i : Z.I) : ℝ := if Z.Outer i then 1 else 0
  have hO0 (i) : 0 ≤ O i := by unfold O; split_ifs <;> norm_num
  have hO1 (i) : O i ≤ 1 := by unfold O; split_ifs <;> norm_num
  have hOt (i) : O (Z.twin i) = O i := by simp only [O, Z.outer_twin]
  have hOf (i) : O i ≤ Z.flag (2*mesh n) i := by
    by_cases h : Z.Outer i
    · simp only [O, if_pos h, Folded.flag, if_pos (Z.outer_close h).1, le_refl]
    · simp only [O, if_neg h]; exact Z.flag_nn _ i
  have hw (i : Z.I) : 0 ≤ Z.G.w i := (Z.valid.pos i).le
  have hmass : (∑ i, Z.G.w i * O i) ≤ κ := by
    calc _ ≤ ∑ i, Z.G.w i * Z.flag (2*mesh n) i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hOf i) (hw i)
      _ ≤ _ := (Z.rim_sum _).trans ((P.rimMass_mono a F (by linarith [hn.1])).trans hκ)
  have hcount : (∑ i, O i * mesh n^3) ≤ C'*κ := (Z.mesh_weight O hO0).trans
    (mul_le_mul hC hmass (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hO0 i)) (abs_nonneg C))
  have hin (i : Z.I) (h : ¬Z.Outer i) : m i = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    rw [if_pos]
    by_contra hs
    exact h ⟨s,hs⟩
  have hdir : ((Finset.univ : Finset Dir).card : ℝ) = 6 := by simp [Fintype.card_prod]
  have hm1 (i : Z.I) : |m i| ≤ O i * (6*K*mesh n) := by
    by_cases h : Z.Outer i
    · simp only [O, if_pos h, one_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (K*mesh n)
        fun s _ => ?_).trans (le_of_eq (by rw [nsmul_eq_mul, hdir]; ring)))
      split_ifs
      · rw [abs_zero]; positivity
      · exact (hK n (by linarith [hn.2]) _ _ (Z.pos_shell i) s (Z.outer_close h).2).1
    · rw [hin i h, abs_zero]; simp only [O, if_neg h, zero_mul, le_refl]
  have hm2 (i : Z.I) : |m i + m (Z.twin i)| ≤ O i * (6*K*mesh n^2) := by
    by_cases h : Z.Outer i
    · simp only [O, if_pos h, one_mul, m, Folded.miss, Z.twin_pos, Z.twin_copy,
        ← Finset.sum_add_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (K*mesh n^2)
        fun s _ => ?_).trans (le_of_eq (by rw [nsmul_eq_mul, hdir]; ring)))
      split_ifs
      · rw [add_zero, abs_zero]; positivity
      · exact (hK n (by linarith [hn.2]) _ _ (Z.pos_shell i) s (Z.outer_close h).2).2
    · rw [hin i h, hin _ (fun h' => h ((Z.outer_twin i).mp h')), add_zero, abs_zero]
      simp only [O, if_neg h, zero_mul, le_refl]
  let d (i : Z.I) := u i - u (Z.twin i)
  have hsum : (∑ i, u i * m i) = ((∑ i, d i * m i) + ∑ i, u (Z.twin i) * (m i + m (Z.twin i)))/2 := by
    have h2 := Z.twin_sum fun i => u i * m i
    have h3 : (∑ i, u i * m i) + ∑ i, u (Z.twin i) * m (Z.twin i) =
        (∑ i, d i * m i) + ∑ i, u (Z.twin i) * (m i + m (Z.twin i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [d]; ring
    linarith
  -- the jump
  have henergy : (∑ i, mesh n * O i * d i^2) ≤ 2*Z.G.energy u := by
    have h2 : (∑ i, mesh n * O i * d i^2) = ∑ i, ∑ j, Z.outer i j * (u i - u j)^2 :=
      Finset.sum_congr rfl fun i _ => by
        rw [Z.outer_sum i fun j => (u i - u j)^2]
        simp only [O, d]; split_ifs <;> ring
    have h3 : 2*Z.G.energy u = ∑ i, ∑ j, Z.G.c i j * (u i - u j)^2 := by
      unfold Mesh.energy Mesh.form
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, h3]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (Z.outer_le i j) (sq_nonneg _)
  have hjump : mesh n * (∑ i, mesh n * O i * |d i|) ≤ √(2*C') * √κ * Z.size u := by
    have h2 := mass_cauchy (w := fun _ : Z.I => mesh n) (fun _ => hm.le) hO0 hO1 fun i => O i * |d i|
    have h3 (i : Z.I) : O i * O i = O i := by simp only [O]; split_ifs <;> norm_num
    have h4 : (∑ i, mesh n * O i * |(O i * |d i|)|) = ∑ i, mesh n * O i * |d i| :=
      Finset.sum_congr rfl fun i _ => by
        rw [abs_mul, abs_abs, abs_of_nonneg (hO0 i)]
        linear_combination mesh n * |d i| * h3 i
    have h5 : (∑ i, mesh n * (O i * |d i|)^2) = ∑ i, mesh n * O i * d i^2 :=
      Finset.sum_congr rfl fun i _ => by
        rw [mul_pow, sq_abs]
        linear_combination mesh n * d i^2 * h3 i
    rw [h4, h5] at h2
    have h6 : mesh n * √(∑ i, mesh n * O i) = √(∑ i, O i * mesh n^3) := by
      rw [show (∑ i, O i * mesh n^3) = mesh n^2 * ∑ i, mesh n * O i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
        sqrt_mul (sq_nonneg _), sqrt_sq hm.le]
    calc _ ≤ mesh n * (√(∑ i, mesh n * O i) * √(∑ i, mesh n * O i * d i^2)) :=
          mul_le_mul_of_nonneg_left h2 hm.le
      _ = √(∑ i, O i * mesh n^3) * √(∑ i, mesh n * O i * d i^2) := by rw [← mul_assoc, h6]
      _ ≤ √(C'*κ) * √(2*Z.G.energy u) := mul_le_mul (sqrt_le_sqrt hcount)
          (sqrt_le_sqrt henergy) (sqrt_nonneg _) (sqrt_nonneg _)
      _ = √(2*C') * √κ * √(Z.G.energy u) := by
          rw [sqrt_mul (abs_nonneg C), sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
            sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Z.size_energy u) (by positivity)
  have hmean : (∑ i, O i * mesh n^3 * |u (Z.twin i)|) ≤ C' * (√κ * Z.size u) := by
    have h2 := Z.twin_sum fun i => O i * mesh n^3 * |u i|
    simp only [hOt] at h2
    rw [h2]
    have h3 := mass_cauchy hw hO0 hO1 u
    calc _ ≤ ∑ i, C' * (Z.G.w i * O i * |u i|) := Finset.sum_le_sum fun i _ => by
          have h4 := (Z.lower i).trans (mul_le_mul_of_nonneg_right hC (hw i))
          have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (hO0 i) (abs_nonneg (u i)))
          linarith
      _ = C' * ∑ i, Z.G.w i * O i * |u i| := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul (sqrt_le_sqrt hmass)
          (Z.size_mass u) (sqrt_nonneg _) (sqrt_nonneg _))) (abs_nonneg C)
  have t1 : |mesh n * ∑ i, d i * m i| ≤ 6*K*(√(2*C') * √κ * Z.size u) := by
    rw [abs_mul, abs_of_pos hm]
    calc _ ≤ mesh n * ∑ i, 6*K*(mesh n * O i * |d i|) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => ?_)) hm.le
          rw [abs_mul]
          have := mul_le_mul_of_nonneg_left (hm1 i) (abs_nonneg (d i))
          linarith
      _ = 6*K*(mesh n * ∑ i, mesh n * O i * |d i|) := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hjump (by positivity)
  have t2 : |mesh n * ∑ i, u (Z.twin i) * (m i + m (Z.twin i))| ≤ 6*K*(C' * (√κ * Z.size u)) := by
    rw [abs_mul, abs_of_pos hm]
    calc _ ≤ mesh n * ∑ i, |u (Z.twin i)| * (O i * (6*K*mesh n^2)) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => ?_)) hm.le
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hm2 i) (abs_nonneg _)
      _ = 6*K*∑ i, O i * mesh n^3 * |u (Z.twin i)| := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmean (by positivity)
  have hkr : √κ = ε/(J+1) := sqrt_sq (by positivity)
  have hsz := Z.size_nn u
  have hfin : J*√κ ≤ ε := by
    rw [hkr, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [show (∑ i, u i * Z.miss (fun _ => 1) χ.f Y i) = ∑ i, u i * m i from rfl, hsum,
    show mesh n * (((∑ i, d i * m i) + ∑ i, u (Z.twin i) * (m i + m (Z.twin i)))/2) =
      (mesh n * (∑ i, d i * m i) + mesh n * ∑ i, u (Z.twin i) * (m i + m (Z.twin i)))/2 by ring,
    abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have t3 := (abs_add_le (mesh n * ∑ i, d i * m i)
    (mesh n * ∑ i, u (Z.twin i) * (m i + m (Z.twin i)))).trans (add_le_add t1 t2)
  have t4 : 6*K*(√(2*C') * √κ * Z.size u) + 6*K*(C' * (√κ * Z.size u)) = J*√κ*Z.size u := by
    unfold J; ring
  have t5 := mul_le_mul_of_nonneg_right hfin hsz
  have t6 : 0 ≤ ε*Z.size u := by positivity
  linarith

end Ordered.Charts.Physical
end
