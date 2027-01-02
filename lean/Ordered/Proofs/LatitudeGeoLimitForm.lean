-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoLimitGraph

/-! The Dirichlet form against a sampled test. Up to the missing edges at the two spheres it is the pairing with the metric Laplacian of the test, with an error controlled by the mass near the spheres. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable {P : Physical} {v : E} {a : Motion.Axes v} {F : Factor P}

namespace Folded
variable {n : ℕ} {C : ℝ} (Z : P.Folded a F n C)

def sample (χ : ℝ → ℝ) (Y : Angular) (i : Z.I) : ℝ := P.wave (Z.copy i) χ Y (Z.pos i)
def cut (ξ : ℝ → ℝ) (i : Z.I) : ℝ := ξ (P.heightTime (Z.copy i) ‖Z.pos i‖)

/-- The full row with all six neighbours, and the part of it outside the shell. -/
def full (ξ χ : ℝ → ℝ) (Y : Angular) (i : Z.I) : ℝ :=
  ∑ s, P.edge F (Z.copy i) ξ χ Y (Z.pos i) (Z.pos i + hop n s)
def miss (ξ χ : ℝ → ℝ) (Y : Angular) (i : Z.I) : ℝ :=
  ∑ s, if Z.pos i + hop n s ∈ P.shell then 0
    else P.edge F (Z.copy i) ξ χ Y (Z.pos i) (Z.pos i + hop n s)

def size (u : Z.I → ℝ) : ℝ := √(Z.G.L2sq u + Z.G.energy u)

theorem size_nn (u : Z.I → ℝ) : 0 ≤ Z.size u := sqrt_nonneg _

theorem size_energy (u : Z.I → ℝ) : √(Z.G.energy u) ≤ Z.size u :=
  sqrt_le_sqrt (le_add_of_nonneg_left (Z.valid.mass_nn fun _ => sq_nonneg _))

theorem size_mass (u : Z.I → ℝ) : √(∑ i, Z.G.w i * u i^2) ≤ Z.size u :=
  sqrt_le_sqrt (le_add_of_nonneg_right (Z.valid.energy_nn u))

theorem cut_row (ξ χ : ℝ → ℝ) (Y : Angular) (i : Z.I) :
    ∑ j, Z.inner i j * ((Z.cut ξ i + Z.cut ξ j)/2) * (Z.sample χ Y i - Z.sample χ Y j) =
      mesh n * (Z.full ξ χ Y i - Z.miss ξ χ Y i) := by
  have h1 (j : Z.I) : Z.inner i j * ((Z.cut ξ i + Z.cut ξ j)/2) *
      (Z.sample χ Y i - Z.sample χ Y j) = Z.inner i j *
      ((Z.cut ξ i + ξ (P.heightTime (Z.copy i) ‖Z.pos j‖))/2 *
        (Z.sample χ Y i - P.wave (Z.copy i) χ Y (Z.pos j))) := by
    unfold inner
    split_ifs with h
    · rw [mul_assoc, cut, cut, sample, sample, h]
    · simp
  simp only [h1]
  rw [Z.inner_sum i fun y => (Z.cut ξ i + ξ (P.heightTime (Z.copy i) ‖y‖))/2 *
    (Z.sample χ Y i - P.wave (Z.copy i) χ Y y), full, miss, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · simp only [edge, cut, sample]; ring
  · simp

theorem mesh_weight (D : Z.I → ℝ) (hD : ∀ i, 0 ≤ D i) :
    ∑ i, D i * mesh n^3 ≤ C * ∑ i, Z.G.w i * D i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_left (Z.lower i) (hD i)
  linarith

def flag (ρ : ℝ) (i : Z.I) : ℝ := if Z.pos i ∈ P.rim ρ then 1 else 0
theorem flag_nn (ρ : ℝ) (i : Z.I) : 0 ≤ Z.flag ρ i := by unfold flag; split_ifs <;> norm_num
theorem flag_le (ρ : ℝ) (i : Z.I) : Z.flag ρ i ≤ 1 := by unfold flag; split_ifs <;> norm_num

/-- Cut edges inside the copies carry little energy of the test. -/
theorem inner_energy {ξ χ : ℝ → ℝ} (Y : Angular) {ρ M L : ℝ} (hM : 0 ≤ M)
    (hξ : ∀ t, 0 ≤ ξ t) (h1 : ∀ i, Z.pos i ∉ P.rim ρ → Z.cut ξ i = 1)
    (hq : ∀ b, ∀ z ∈ P.shell, P.conformal F b z ≤ M)
    (hL : ∀ i s, |P.wave (Z.copy i) χ Y (Z.pos i) -
      P.wave (Z.copy i) χ Y (Z.pos i + hop n s)| ≤ L * mesh n) :
    ∑ i, ∑ j, Z.inner i j * (1 - (Z.cut ξ i + Z.cut ξ j)/2) *
      (Z.sample χ Y i - Z.sample χ Y j)^2/2 ≤ 3*M*L^2*C * P.rimMass a F (ρ + 2*mesh n) := by
  have hm := mesh_pos n
  let ψ := Z.sample χ Y
  let S (i : Z.I) := ∑ j, Z.inner i j * (ψ i - ψ j)^2
  have hS (i : Z.I) : S i ≤ 6*M*L^2 * mesh n^3 := by
    have e1 (j : Z.I) : Z.inner i j * (ψ i - ψ j)^2 = Z.inner i j *
        (ψ i - P.wave (Z.copy i) χ Y (Z.pos j))^2 := by
      unfold inner
      split_ifs with h
      · simp only [ψ, sample, h]
      · simp
    simp only [S, e1]
    rw [Z.inner_sum i fun y => (ψ i - P.wave (Z.copy i) χ Y y)^2]
    have e2 (s : Dir) : (if Z.pos i + hop n s ∈ P.shell then
        mesh n * √(P.conformal F (Z.copy i) (Z.pos i) *
          P.conformal F (Z.copy i) (Z.pos i + hop n s)) *
        (ψ i - P.wave (Z.copy i) χ Y (Z.pos i + hop n s))^2 else 0) ≤ mesh n * M * (L*mesh n)^2 := by
      split_ifs with h
      · have q1 := hq (Z.copy i) _ (Z.pos_shell i)
        have q2 := hq (Z.copy i) _ h
        have p2 := (factor_pos (F := F) (Z.copy i) (collar_ne P.radius_pos h)).le
        have q3 : √(P.conformal F (Z.copy i) (Z.pos i) *
            P.conformal F (Z.copy i) (Z.pos i + hop n s)) ≤ M := by
          apply sqrt_le_iff.mpr ⟨hM, ?_⟩
          rw [sq]; exact mul_le_mul q1 q2 p2 hM
        have q4 : (ψ i - P.wave (Z.copy i) χ Y (Z.pos i + hop n s))^2 ≤ (L*mesh n)^2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hL i s) 2
        exact mul_le_mul (mul_le_mul_of_nonneg_left q3 hm.le) q4 (sq_nonneg _) (by positivity)
      · positivity
    refine (Finset.sum_le_sum fun s _ => e2 s).trans (le_of_eq ?_)
    simp [Finset.sum_const, Fintype.card_prod]
    ring
  have hsw : (∑ i, ∑ j, Z.inner i j * (1 - Z.cut ξ j) * (ψ i - ψ j)^2) =
      ∑ i, ∑ j, Z.inner i j * (1 - Z.cut ξ i) * (ψ i - ψ j)^2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Z.inner_symm i j]; ring
  have hr : (∑ i, ∑ j, Z.inner i j * (1 - Z.cut ξ i) * (ψ i - ψ j)^2) =
      ∑ i, (1 - Z.cut ξ i) * S i := Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have he : (∑ i, ∑ j, Z.inner i j * (1 - (Z.cut ξ i + Z.cut ξ j)/2) * (ψ i - ψ j)^2/2) =
      ((∑ i, ∑ j, Z.inner i j * (1 - Z.cut ξ i) * (ψ i - ψ j)^2) +
        ∑ i, ∑ j, Z.inner i j * (1 - Z.cut ξ j) * (ψ i - ψ j)^2)/4 := by
    simp only [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change (∑ i, ∑ j, Z.inner i j * (1 - (Z.cut ξ i + Z.cut ξ j)/2) * (ψ i - ψ j)^2/2) ≤ _
  rw [he, hsw, hr]
  have hS0 (i : Z.I) : 0 ≤ S i := Finset.sum_nonneg fun j _ =>
    mul_nonneg (Z.inner_nn i j) (sq_nonneg _)
  have hb : (∑ i, (1 - Z.cut ξ i) * S i) ≤ 6*M*L^2 * ∑ i, Z.flag ρ i * mesh n^3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : Z.pos i ∈ P.rim ρ
    · rw [flag, if_pos h, one_mul]
      refine (mul_le_of_le_one_left (hS0 i) ?_).trans (hS i)
      have := hξ (P.heightTime (Z.copy i) ‖Z.pos i‖)
      change 0 ≤ Z.cut ξ i at this
      linarith
    · rw [h1 i h, sub_self, zero_mul, flag, if_neg h]; simp
  have hc := Z.mesh_weight _ (Z.flag_nn ρ)
  have hs := Z.rim_sum ρ
  have hC := Z.C_pos
  have h6 : 0 ≤ 6*M*L^2 := by positivity
  have := mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hs hC.le)) h6
  linarith

/-- Edges between the copies carry little energy of the test. -/
theorem outer_energy {χ : ℝ → ℝ} (Y : Angular) {K : ℝ}
    (hK : ∀ i, Z.Outer i → |Z.sample χ Y i - Z.sample χ Y (Z.twin i)| ≤ K*mesh n) :
    ∑ i, ∑ j, Z.outer i j * (Z.sample χ Y i - Z.sample χ Y j)^2/2 ≤
      K^2*C * P.rimMass a F (4*mesh n) := by
  have hm := mesh_pos n
  let ψ := Z.sample χ Y
  have h1 (i : Z.I) : (∑ j, Z.outer i j * (ψ i - ψ j)^2/2) ≤
      K^2 * (Z.flag (2*mesh n) i * mesh n^3) := by
    have e1 : (∑ j, Z.outer i j * (ψ i - ψ j)^2/2) =
        (∑ j, Z.outer i j * (ψ i - ψ j)^2)/2 := by rw [Finset.sum_div]
    rw [e1, Z.outer_sum i fun j => (ψ i - ψ j)^2]
    split_ifs with h
    · rw [flag, if_pos (Z.outer_close h).1, one_mul]
      have h2 : (ψ i - ψ (Z.twin i))^2 ≤ (K*mesh n)^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK i h) 2
      nlinarith [mul_le_mul_of_nonneg_left h2 hm.le, mul_nonneg hm.le (sq_nonneg (K*mesh n))]
    · rw [zero_div]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (Z.flag_nn _ i) (pow_nonneg hm.le 3))
  have hc := Z.mesh_weight _ (Z.flag_nn (2*mesh n))
  have hs := Z.rim_sum (2*mesh n)
  rw [show 2*mesh n + 2*mesh n = 4*mesh n by ring] at hs
  calc _ ≤ ∑ i, K^2 * (Z.flag (2*mesh n) i * mesh n^3) := Finset.sum_le_sum fun i _ => h1 i
    _ = K^2 * ∑ i, Z.flag (2*mesh n) i * mesh n^3 := by rw [Finset.mul_sum]
    _ ≤ K^2 * (C * P.rimMass a F (4*mesh n)) := mul_le_mul_of_nonneg_left
        (hc.trans (mul_le_mul_of_nonneg_left hs Z.C_pos.le)) (sq_nonneg _)
    _ = _ := by ring

/-- Split the form into the cut part, the rest inside the copies and the edges between them. -/
theorem form_split (ξ χ : ℝ → ℝ) (Y : Angular) (u : Z.I → ℝ) :
    Z.G.form u (Z.sample χ Y) + mesh n * ∑ i, u i * Z.miss ξ χ Y i =
      mesh n * (∑ i, u i * Z.full ξ χ Y i) +
      (∑ i, ∑ j, Z.inner i j * (1 - (Z.cut ξ i + Z.cut ξ j)/2) * (u i - u j) *
        (Z.sample χ Y i - Z.sample χ Y j)/2) +
      ∑ i, ∑ j, Z.outer i j * (u i - u j) * (Z.sample χ Y i - Z.sample χ Y j)/2 := by
  let ψ := Z.sample χ Y
  have h1 := form_parts (b := fun i j => Z.inner i j * ((Z.cut ξ i + Z.cut ξ j)/2))
    (fun i j => by rw [Z.inner_symm]; ring) u ψ
  simp only [ψ, Z.cut_row] at h1
  have h2 : (∑ i, u i * (mesh n * (Z.full ξ χ Y i - Z.miss ξ χ Y i))) =
      mesh n * (∑ i, u i * Z.full ξ χ Y i) - mesh n * ∑ i, u i * Z.miss ξ χ Y i := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2] at h1
  have h3 : Z.G.form u ψ = (∑ i, ∑ j, Z.inner i j * ((Z.cut ξ i + Z.cut ξ j)/2) * (u i - u j) *
      (ψ i - ψ j)/2) + (∑ i, ∑ j, Z.inner i j * (1 - (Z.cut ξ i + Z.cut ξ j)/2) * (u i - u j) *
      (ψ i - ψ j)/2) + ∑ i, ∑ j, Z.outer i j * (u i - u j) * (ψ i - ψ j)/2 := by
    unfold Mesh.form
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [Z.split]; ring
  change Z.G.form u ψ + _ = _
  rw [h3, h1]
  ring

end Folded

theorem step_cases (n : ℕ) (s : Dir) : ∃ h : ℝ, |h| = mesh n ∧ hop n s = h • axis s.1 := by
  have := (mesh_pos n).le
  refine ⟨if s.2 then mesh n else -mesh n, ?_, rfl⟩
  split_ifs
  · exact abs_of_nonneg this
  · rw [abs_neg, abs_of_nonneg this]

theorem step_sum (n : ℕ) (g : E → ℝ) (z : E) :
    ∑ s, g (z + hop n s) = ∑ k, (g (z + mesh n • axis k) + g (z - mesh n • axis k)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool]
  simp [hop, sub_eq_add_neg]

theorem shell_bound {φ : Bool → E → ℝ} (hφ : ∀ b, ContinuousOn (φ b) {0}ᶜ) :
    ∃ M, 0 ≤ M ∧ ∀ b, ∀ z ∈ P.shell, |φ b z| ≤ M := by
  choose M hM using fun b => (collar_compact P.R (5*P.R)).exists_bound_of_continuousOn
    ((hφ b).mono (collar_ne P.radius_pos))
  refine ⟨|M false| + |M true|, by positivity, fun b z hz => (hM b z hz).trans ?_⟩
  cases b
  · linarith [le_abs_self (M false), abs_nonneg (M true)]
  · linarith [le_abs_self (M true), abs_nonneg (M false)]

theorem source_cont (b : Bool) (χ : Twice) (Y : Angular) :
    ContinuousOn (P.source F b χ Y) {0}ᶜ := by
  have hu := F.continuous
  have hv : Continuous F.v := continuous_iff_continuousAt.mpr fun t => (F.second t).continuousAt
  have hf : Continuous F.f := hu.pow 2
  have h0 := χ.cont₀
  have h1 := χ.cont₁
  have h2 := χ.cont
  have hR := P.radius_pos
  have h : Continuous fun t => -(2 * (F.u t * F.v t) * χ.f₁ t + F.f t * χ.f₂ t) / F.f t^3 +
      Y.κ * χ.f t / (P.R^2 * F.f t^2) := by
    refine Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)
      (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)
    · exact (pow_pos (F.positive t) 3).ne'
    · have := F.positive t; positivity
  exact Y.smooth.continuousOn.mul (h.comp_continuousOn (time_cont b))

variable (a) in
/-- The form against a test, for all functions of bounded energy at once. -/
theorem form_limit (χ : Twice) (hχ : Function.Periodic χ.f P.period) (Y : Angular) (C : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ ξ : Twice, (∀ t, 0 ≤ ξ.f t ∧ ξ.f t ≤ 1) → (∀ t, ξ.f₁ t * χ.f₁ t = 0) →
      ∀ ρ > 0, (∀ b, ∀ z ∈ P.shell, z ∉ P.rim ρ → ξ.f (P.heightTime b ‖z‖) = 1) →
      ∀ ε > 0, ∃ δ > 0, ∀ n, mesh n < δ → ∀ (Z : P.Folded a F n C) (u : Z.I → ℝ),
        |Z.G.form u (Z.sample χ.f Y) + mesh n * (∑ i, u i * Z.miss ξ.f χ.f Y i) -
          Z.G.pair u (fun i => P.source F (Z.copy i) χ Y (Z.pos i))| ≤
          (K * √(P.rimMass a F (2*ρ)) + ε) * Z.size u := by
  have hR := P.radius_pos
  obtain ⟨M,hM0,hM⟩ := shell_bound (P := P) (conformal_cont (F := F))
  obtain ⟨H,hH0,hH⟩ := shell_bound (P := P) (φ := fun _ => Y.H) fun _ => Y.smooth.continuousOn
  obtain ⟨A,hA0,hA⟩ := shell_bound (P := P) fun b => source_cont (F := F) b χ Y
  choose L hL0 hL using fun b => step_bound (wave_smooth (P := P) b χ Y) (r := P.R) (s := 5*P.R) hR
  obtain ⟨B,hB0,hB⟩ := fold_bounds χ hχ
  let L' := L false + L true
  have hL' (b : Bool) : L b ≤ L' := by
    cases b
    · exact le_add_of_nonneg_right (hL0 true)
    · exact le_add_of_nonneg_left (hL0 false)
  have hL'0 : 0 ≤ L' := add_nonneg (hL0 _) (hL0 _)
  let C' := |C|
  let V := (P.coordMeasure F).real univ
  let K := √(3*M*L'^2*C') + √((B*H)^2*C') + A*(C'*M^3+1)
  have hC' : 0 ≤ C' := abs_nonneg C
  refine ⟨K, by positivity, fun ξ hξ hξχ ρ hρ hone ε hε => ?_⟩
  let η := ε/(C'*√V*(1+A)+1)
  have hη : 0 < η := by positivity
  have hηε : η*(C'*√V*(1+A)) ≤ ε := by
    have : η*(C'*√V*(1+A)+1) = ε := by unfold η; field_simp
    nlinarith
  obtain ⟨d1,hd1,hrow⟩ := row_uniform F ξ χ Y hξχ hη
  obtain ⟨d2,hd2,hcell⟩ := cell_weight (P := P) (a := a) (F := F) hη
  refine ⟨min (min d1 d2) (min (ρ/4) (P.R/8)),
    lt_min (lt_min hd1 hd2) (lt_min (by positivity) (by positivity)), fun n hn Z u => ?_⟩
  simp only [lt_min_iff] at hn
  obtain ⟨⟨n1,n2⟩,n3,n4⟩ := hn
  have hm := mesh_pos n
  have hm3 : 0 < mesh n^3 := pow_pos hm 3
  have hCe : C ≤ C' := le_abs_self C
  let Λ := P.rimMass a F (2*ρ)
  have hΛ : 0 ≤ Λ := P.rimMass_nn a F _
  have hone' (i : Z.I) (hi : Z.pos i ∉ P.rim ρ) : Z.cut ξ.f i = 1 := hone _ _ (Z.pos_shell i) hi
  -- the two pieces of small energy
  have e1 := form_cauchy (b := fun i j => Z.inner i j * (1 - (Z.cut ξ.f i + Z.cut ξ.f j)/2))
    (c := Z.G.c) (fun i j => mul_nonneg (Z.inner_nn i j) (by
      have h1 := (hξ (P.heightTime (Z.copy i) ‖Z.pos i‖)).2
      have h2 := (hξ (P.heightTime (Z.copy j) ‖Z.pos j‖)).2
      unfold Folded.cut; linarith)) (fun i j => (mul_le_of_le_one_right (Z.inner_nn i j) (by
      have h1 := (hξ (P.heightTime (Z.copy i) ‖Z.pos i‖)).1
      have h2 := (hξ (P.heightTime (Z.copy j) ‖Z.pos j‖)).1
      unfold Folded.cut; linarith)).trans (Z.inner_le i j)) u (Z.sample χ.f Y)
  have e2 := form_cauchy (b := Z.outer) (c := Z.G.c) Z.outer_nn Z.outer_le u (Z.sample χ.f Y)
  have b1 := Z.inner_energy (ξ := ξ.f) (χ := χ.f) Y (ρ := ρ) (L := L') hM0 (fun t => (hξ t).1) hone'
    (fun b z hz => (le_abs_self _).trans (hM b z hz)) fun i s => by
      obtain ⟨h,hh,hs⟩ := step_cases n s
      rw [hs, abs_sub_comm]
      refine (hL (Z.copy i) h (by rw [hh]; linarith) s.1 _ (Z.pos_shell i)).trans ?_
      rw [hh]; exact mul_le_mul_of_nonneg_right (hL' _) hm.le
  have b2 := Z.outer_energy (χ := χ.f) Y (K := B*H) fun i hi => by
    have h1 := (hB (mesh n) hm.le n4.le _ (Z.outer_close hi).2).1
    have h2 := hH (Z.copy i) _ (Z.pos_shell i)
    simp only [Folded.sample, wave, Z.twin_pos, Z.twin_copy, ← sub_mul]
    rw [abs_mul, mul_right_comm]
    refine mul_le_mul ?_ h2 (abs_nonneg _) (by positivity)
    cases Z.copy i
    · exact h1
    · rw [abs_sub_comm]; exact h1
  have r1 : P.rimMass a F (ρ + 2*mesh n) ≤ Λ := P.rimMass_mono a F (by linarith)
  have r2 : P.rimMass a F (4*mesh n) ≤ Λ := P.rimMass_mono a F (by linarith)
  have hsz := Z.size_nn u
  have k1 := e1.trans (mul_le_mul (Z.size_energy u) (sqrt_le_sqrt (b1.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hCe (by positivity)) r1 (P.rimMass_nn a F _)
      (by positivity)))) (sqrt_nonneg _) hsz)
  have k2 := e2.trans (mul_le_mul (Z.size_energy u) (sqrt_le_sqrt (b2.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hCe (by positivity)) r2 (P.rimMass_nn a F _)
      (by positivity)))) (sqrt_nonneg _) hsz)
  rw [sqrt_mul (by positivity)] at k1 k2
  -- the masses
  have hw (i : Z.I) : 0 ≤ Z.G.w i := (Z.valid.pos i).le
  have mall : (∑ i, Z.G.w i * |u i|) ≤ √V * Z.size u := by
    have h1 := mass_cauchy hw (D := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) u
    have h2 : (∑ i, Z.G.w i * 1) = V := by
      rw [← Z.sum_cells]; simp [V]
    rw [h2] at h1
    simp only [mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Z.size_mass u) (sqrt_nonneg _))
  have mrim : (∑ i, Z.G.w i * Z.flag ρ i * |u i|) ≤ √Λ * Z.size u :=
    (mass_cauchy hw (Z.flag_nn ρ) (Z.flag_le ρ) u).trans (mul_le_mul
      (sqrt_le_sqrt ((Z.rim_sum ρ).trans r1)) (Z.size_mass u) (sqrt_nonneg _) (sqrt_nonneg _))
  -- one vertex
  let g (i : Z.I) := P.source F (Z.copy i) χ Y (Z.pos i)
  have hv (i : Z.I) : |mesh n * (u i * Z.full ξ.f χ.f Y i) - Z.G.w i * u i * g i| ≤
      η*C'*(1+A) * (Z.G.w i * |u i|) + A*(C'*M^3+1) * (Z.G.w i * Z.flag ρ i * |u i|) := by
    let q := P.conformal F (Z.copy i) (Z.pos i)^3
    have hq0 : 0 ≤ q := pow_nonneg (factor_pos _ (Z.pos_ne i)).le 3
    have hq1 : q ≤ M^3 := pow_le_pow_left₀ (factor_pos _ (Z.pos_ne i)).le
      ((le_abs_self _).trans (hM _ _ (Z.pos_shell i))) 3
    have hg : |g i| ≤ A := hA _ _ (Z.pos_shell i)
    have hc0 : 0 ≤ Z.cut ξ.f i := (hξ _).1
    have hc1 : Z.cut ξ.f i ≤ 1 := (hξ _).2
    have hlow : mesh n^3 ≤ C' * Z.G.w i :=
      (Z.lower i).trans (mul_le_mul_of_nonneg_right hCe (hw i))
    have f1 : |Z.full ξ.f χ.f Y i - mesh n^2 * (Z.cut ξ.f i * q * g i)| ≤ η*mesh n^2 := by
      have := hrow (mesh n) ⟨hm,n1⟩ (Z.copy i) _ (Z.pos_shell i)
      rw [← step_sum n (P.edge F (Z.copy i) ξ.f χ.f Y (Z.pos i))] at this
      exact this
    have f2 : |mesh n * Z.full ξ.f χ.f Y i - mesh n^3 * (Z.cut ξ.f i * q * g i)| ≤
        η*C' * Z.G.w i := by
      rw [show mesh n * Z.full ξ.f χ.f Y i - mesh n^3 * (Z.cut ξ.f i * q * g i) =
        mesh n * (Z.full ξ.f χ.f Y i - mesh n^2 * (Z.cut ξ.f i * q * g i)) by ring,
        abs_mul, abs_of_pos hm]
      calc _ ≤ mesh n * (η*mesh n^2) := mul_le_mul_of_nonneg_left f1 hm.le
        _ = η * mesh n^3 := by ring
        _ ≤ η * (C' * Z.G.w i) := mul_le_mul_of_nonneg_left hlow hη.le
        _ = _ := by ring
    have f3 : |mesh n^3 * (Z.cut ξ.f i * q) - Z.G.w i| ≤
        η*C' * Z.G.w i + (C'*M^3+1) * (Z.G.w i * Z.flag ρ i) := by
      by_cases hi : Z.pos i ∈ P.rim ρ
      · have h1 : Z.flag ρ i = 1 := by unfold Folded.flag; rw [if_pos hi]
        have h2 : mesh n^3 * (Z.cut ξ.f i * q) ≤ C' * Z.G.w i * M^3 :=
          mul_le_mul hlow ((mul_le_of_le_one_left hq0 hc1).trans hq1) (by positivity)
            (mul_nonneg hC' (hw i))
        have h3 : 0 ≤ mesh n^3 * (Z.cut ξ.f i * q) := by positivity
        have h4 : 0 ≤ η*C' * Z.G.w i := mul_nonneg (by positivity) (hw i)
        have h5 : 0 ≤ C' * Z.G.w i * M^3 := mul_nonneg (mul_nonneg hC' (hw i)) (by positivity)
        rw [h1, abs_le]
        constructor <;> nlinarith [hw i]
      · have h1 : Z.flag ρ i = 0 := by unfold Folded.flag; rw [if_neg hi]
        rw [h1, hone' i hi, one_mul, mul_zero, mul_zero, add_zero, abs_sub_comm]
        have h2 := hcell n n2 C Z i fun h => hi (P.rim_mono (by linarith) h)
        refine h2.trans ?_
        calc _ ≤ η * (C' * Z.G.w i) := mul_le_mul_of_nonneg_left hlow hη.le
          _ = _ := by ring
    have hsp : mesh n * (u i * Z.full ξ.f χ.f Y i) - Z.G.w i * u i * g i =
        u i * (mesh n * Z.full ξ.f χ.f Y i - mesh n^3 * (Z.cut ξ.f i * q * g i)) +
        u i * ((mesh n^3 * (Z.cut ξ.f i * q) - Z.G.w i) * g i) := by ring
    rw [hsp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul (_ - _) (g i)]
    have g1 := mul_le_mul_of_nonneg_left f2 (abs_nonneg (u i))
    have hf0 : 0 ≤ η*C' * Z.G.w i + (C'*M^3+1) * (Z.G.w i * Z.flag ρ i) :=
      (abs_nonneg _).trans f3
    have g2 := mul_le_mul_of_nonneg_left (mul_le_mul f3 hg (abs_nonneg _) hf0) (abs_nonneg (u i))
    refine (add_le_add g1 g2).trans (le_of_eq ?_)
    ring
  have hsum : |mesh n * (∑ i, u i * Z.full ξ.f χ.f Y i) - Z.G.pair u g| ≤
      η*C'*(1+A) * (√V * Z.size u) + A*(C'*M^3+1) * (√Λ * Z.size u) := by
    rw [Mesh.pair, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hv i).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left mall (by positivity))
      (mul_le_mul_of_nonneg_left mrim (by positivity))
  rw [Z.form_split ξ.f χ.f Y u]
  have hfin : (∀ x y z w : ℝ, |x + y + z - w| ≤ |x - w| + |y| + |z|) := fun x y z w => by
    rw [show x + y + z - w = (x-w) + y + z by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  refine (hfin _ _ _ _).trans ?_
  have hlast := mul_le_mul_of_nonneg_right hηε hsz
  calc _ ≤ (η*C'*(1+A) * (√V * Z.size u) + A*(C'*M^3+1) * (√Λ * Z.size u)) +
        Z.size u * (√(3*M*L'^2*C') * √Λ) + Z.size u * (√((B*H)^2*C') * √Λ) :=
        add_le_add (add_le_add hsum k1) k2
    _ = K*√Λ * Z.size u + η*(C'*√V*(1+A)) * Z.size u := by unfold K; ring
    _ ≤ _ := by rw [add_mul]; linarith

end Ordered.Charts.Physical
end
