-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoWeakClock
public import Ordered.Proofs.LatitudeGeoWeakTotal

/-! The operator one plus the ring Laplacian on separated zonal tests. It is bounded uniformly for comparable meshes, and converges at every point off the poles. -/
@[expose] public section
noncomputable section
open Polynomial Real Set Filter
open scoped Topology ContDiff
namespace Ordered.Charts.Zonal
open Latitude RingHeat

variable (P : Physical) {F : Factor P}

/-- The two quantities to be compared at one cell. -/
def discrete (F : Factor P) (χ : ℝ → ℝ) (A B C : ℝ) (p : ℝ[X]) (n m N : ℕ) [NeZero m] [NeZero N]
    (z : Ring n m N) :=
  (P.ringModel F n m N).mesh.op (fun z => χ (P.instant z.1) *
    p.eval (arcHeight A B C (midAngle z.2.1) (z.2.2.val * (2*π/m)))) z

def model (F : Factor P) (χ : ℝ → ℝ) (κ A B C : ℝ) (p : ℝ[X]) (y : Coordinates) :=
  clockPart P F χ κ y.1 * p.eval (arcHeight A B C (y.2.1/P.R) y.2.2)

theorem center_mid {n m N : ℕ} (hn : 0 < n) (z : Ring n m N) :
    (center P z).2.1/P.R = midAngle z.2.1 := by
  have := P.radius_pos.ne'
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (z.2.1.val * width P.R n + width P.R n/2)/P.R = _
  unfold width midAngle angle
  push_cast
  field_simp
  ring

theorem ring_error (hu : ∀ t, 1 ≤ F.u t) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ)
    (pχ : Function.Periodic χ P.period) {A B C : ℝ} (h1 : A^2 + B^2 + C^2 = 1)
    {p : ℝ[X]} {k : ℕ} (hp : Eigen p k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε > 0, ∃ N₀ : ℕ, ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → N₀ ≤ N →
      ∀ z : Ring n m N, |discrete P F χ A B C p n m N z -
        model P F χ (rate k) A B C p (center P z)| ≤
        K * (|shape n - 1| + (π/n + 2*π/m)/sin (midAngle z.2.1)) + ε := by
  have hTp := P.period_pos
  have pw : Function.Periodic (fun s => F.u s * χ s) P.period := F.periodic.mul pχ
  obtain ⟨X,hX⟩ := periodic_bounded hTp pχ hχ.continuous
  obtain ⟨W,hW⟩ := periodic_bounded hTp pw (F.continuous.mul hχ.continuous)
  obtain ⟨M,hM⟩ := poly_bound p
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hX 0)
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simp))
  obtain ⟨Ks,hKs,hs⟩ := sphere_zonal P.hR A B C h1 p
  refine ⟨W*Ks, by positivity, fun ε hε => ?_⟩
  let η := ε/(M*(1+X)+1)
  have hη : 0 < η := by positivity
  have hηε : M*(1+X)*η ≤ ε := by
    have : η * (M*(1+X)+1) = ε := by simp only [η]; field_simp
    nlinarith
  obtain ⟨d1,hd1,b1⟩ := differences hTp pw (bent_first P hχ) (bent_second P hχ)
    (bent_cont P hχ) hη
  obtain ⟨d2,hd2,b2⟩ := differences hTp F.periodic F.first F.second F.cont hη
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (P.period/min d1 d2)
  refine ⟨N₀, fun n m N _ _ hn hN z => ?_⟩
  obtain ⟨t,i,j⟩ := z
  have hd : 0 < min d1 d2 := lt_min hd1 hd2
  have hN0 : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hstep : P.period/N < min d1 d2 := by
    rw [div_lt_iff₀ hN0, mul_comm, ← div_lt_iff₀ hd]
    exact hN₀.trans_le (by exact_mod_cast hN)
  have hstep0 : 0 < P.period/N := div_pos hTp hN0
  let s := P.instant t
  have c1 := (b1 (P.period/N) ⟨hstep0, hstep.trans_le (min_le_left _ _)⟩ s).1
  have c2 := (b2 (P.period/N) ⟨hstep0, hstep.trans_le (min_le_right _ _)⟩ s).1
  have c3 := hs n m hn i j
  have hR := P.radius_pos
  have hp' : (legendre p).eval (arcHeight A B C (midAngle i) (j.val * (2*π/m))) =
      -(rate k) * p.eval (arcHeight A B C (midAngle i) (j.val * (2*π/m))) := by
    rw [hp, eval_smul, smul_eq_mul]
  rw [hp'] at c3
  have hm : model P F χ (rate k) A B C p (center P (t,i,j)) =
      clockPart P F χ (rate k) s * p.eval (arcHeight A B C (midAngle i) (j.val * (2*π/m))) := by
    unfold model
    rw [center_mid P (by omega)]
    rfl
  rw [hm, clock_eq P hχ]
  unfold discrete
  change |χ s * p.eval (arcHeight A B C (midAngle i) (j.val * (2*π/m))) +
    (P.ringModel F n m N).mesh.lap (fun z => χ (P.instant z.1) *
      (fun x : Latitude.Sites n m => p.eval (arcHeight A B C (midAngle x.1)
        (x.2.val * (2*π/m)))) z.2) (t,i,j) - _| ≤ _
  rw [ring_lap P F pχ (fun x : Latitude.Sites n m => p.eval (arcHeight A B C (midAngle x.1)
    (x.2.val * (2*π/m)))) t (i,j)]
  change |(2*(F.u s * χ s) - F.u (s + P.period/N) * χ (s + P.period/N) -
    F.u (s - P.period/N) * χ (s - P.period/N))/(P.period/N)^2 + bent P F χ s| ≤ η at c1
  have hx := hX s
  have hw : |F.u s * χ s| ≤ W := hW s
  have hU := hM _ (height_bound h1 (midAngle i) (j.val * (2*π/m)))
  have hu1 := hu s
  have hu0 := F.pos s
  simp only [bend]
  rw [show P.instant t = s from rfl]
  set L := (sphere P.R n m).lap (fun x : Latitude.Sites n m =>
    p.eval (arcHeight A B C (midAngle x.1) (x.2.val * (2*π/m)))) (i,j)
  set U := p.eval (arcHeight A B C (midAngle i) (j.val * (2*π/m)))
  set D1 := (2*(F.u s * χ s) - F.u (s + P.period/N) * χ (s + P.period/N) -
    F.u (s - P.period/N) * χ (s - P.period/N))/(P.period/N)^2
  set D2 := (2*F.u s - F.u (s + P.period/N) - F.u (s - P.period/N))/(P.period/N)^2
  set E := Ks * (|shape n - 1| + (π/n + 2*π/m)/sin (midAngle i))
  have key : χ s * U + (F.u s * χ s * L + U * (D1 - χ s * D2))/F.u s^5 -
      (χ s - (bent P F χ s - χ s * F.w s)/F.u s^5 + rate k * χ s/(P.R^2 * F.u s^4)) * U =
      ((F.u s * χ s) * (L + -(rate k) * U/P.R^2) + U * ((D1 + bent P F χ s) -
        χ s * (D2 + F.w s)))/F.u s^5 := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (pow_pos hu0 5)]
  refine (div_le_self (abs_nonneg _) (one_le_pow₀ hu1)).trans ((abs_add_le _ _).trans ?_)
  have a1 : |(F.u s * χ s) * (L + -(rate k) * U/P.R^2)| ≤ W * E := by
    rw [abs_mul]; exact mul_le_mul hw c3 (abs_nonneg _) hW0
  have a2 : |U * ((D1 + bent P F χ s) - χ s * (D2 + F.w s))| ≤ M * ((1+X)*η) := by
    rw [abs_mul]
    refine mul_le_mul hU ?_ (abs_nonneg _) hM0
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul hx c2 (abs_nonneg _) hX0]
  calc _ ≤ W*E + M*((1+X)*η) := add_le_add a1 a2
    _ ≤ W*E + ε := by linarith
    _ = _ := by simp only [E]; ring

variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem model_cont {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ) (κ A B C : ℝ) (p : ℝ[X]) :
    Continuous (model P F χ κ A B C p) := by
  have h1 := clock_cont P (F := F) hχ κ
  have h2 : Continuous fun y : Coordinates => arcHeight A B C (y.2.1/P.R) y.2.2 := by
    unfold arcHeight; fun_prop
  exact (h1.comp continuous_fst).mul (p.continuous.comp h2)

/-- Uniform bound along the diagonal family of meshes. -/
theorem discrete_bound {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ)
    (pχ : Function.Periodic χ P.period) {A B C : ℝ} (h1 : A^2 + B^2 + C^2 = 1)
    {p : ℝ[X]} {k : ℕ} (hp : Eigen p k) :
    ∃ M : ℝ, ∀ᶠ r : ℕ in atTop, ∀ z, |discrete P (P.smoothFactor ℓ hℓ hT) χ A B C p
      (r+2) (r+2) (r+2) z| ≤ M := by
  let F := P.smoothFactor ℓ hℓ hT
  obtain ⟨K,hK,h⟩ := ring_error P (F := F) (fun t => (P.root_bounds hℓ hT t).1) hχ pχ h1 hp
  obtain ⟨N₀,hN⟩ := h 1 one_pos
  obtain ⟨X,hX⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 P.period)
    (clock_cont P (F := F) hχ (rate k)).continuousOn
  obtain ⟨M,hM⟩ := poly_bound p
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simp))
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl, P.period_pos.le⟩)
  have hsh := (shape_limit.comp (tendsto_add_atTop_nat 2)).eventually (Metric.ball_mem_nhds 1 one_pos)
  refine ⟨K*(1 + 3*π) + 1 + X*M, ?_⟩
  filter_upwards [hsh, eventually_ge_atTop N₀] with r hr hr'
  intro z
  have h2 := hN (r+2) (r+2) (r+2) (by omega) (by omega) z
  have h3 : |model P F χ (rate k) A B C p (center P z)| ≤ X*M := by
    unfold model
    rw [abs_mul]
    exact mul_le_mul (hX _ (P.instant_mem _)) (hM _ (height_bound h1 _ _)) (abs_nonneg _) hX0
  have h4 : |shape (r+2) - 1| ≤ 1 := (Real.dist_eq _ _ ▸ (Metric.mem_ball.mp hr)).le
  have hn0 : (0:ℝ) < ((r+2:ℕ):ℝ) := by positivity
  have h5 := mid_sin (show 2 ≤ r+2 by omega) z.2.1
  have h6 : (π/((r+2:ℕ):ℝ) + 2*π/((r+2:ℕ):ℝ))/sin (midAngle z.2.1) ≤ 3*π := by
    have hp := pi_pos
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h5)]
    calc _ = 3*π*(1/((r+2:ℕ):ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  have h7 := abs_sub_abs_le_abs_sub (discrete P F χ A B C p (r+2) (r+2) (r+2) z)
    (model P F χ (rate k) A B C p (center P z))
  have h8 := mul_le_mul_of_nonneg_left (add_le_add h4 h6) hK
  linarith

theorem center_diag (x : Coordinates) :
    Tendsto (fun r : ℕ => center P (P.label (r+2) (r+2) (r+2) x)) atTop (𝓝 (base P x)) := by
  have hn : Tendsto (fun r : ℕ => r+2) atTop atTop := tendsto_add_atTop_nat 2
  refine (AxisCells.center_limit P.period_pos hn x.1).prodMk_nhds (Tendsto.prodMk_nhds ?_
    (AxisCells.center_limit (T := 2*π) (by positivity) hn x.2.2))
  have hw : Tendsto (fun r : ℕ => P.latLength / ((r+2:ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat P.latLength).comp hn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun r => band_close P.latLength_pos _ _) hw

/-- Pointwise convergence off the poles. -/
theorem discrete_limit {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ)
    (pχ : Function.Periodic χ P.period) {A B C : ℝ} (h1 : A^2 + B^2 + C^2 = 1)
    {p : ℝ[X]} {k : ℕ} (hp : Eigen p k) {x : Coordinates} (hx : 0 < (base P x).2.1) :
    Tendsto (fun r : ℕ => discrete P (P.smoothFactor ℓ hℓ hT) χ A B C p (r+2) (r+2) (r+2)
      (P.label (r+2) (r+2) (r+2) x)) atTop
      (𝓝 (model P (P.smoothFactor ℓ hℓ hT) χ (rate k) A B C p (base P x))) := by
  let F := P.smoothFactor ℓ hℓ hT
  let y := base P x
  have hR := P.radius_pos
  obtain ⟨K,hK,h⟩ := ring_error P (F := F) (fun t => (P.root_bounds hℓ hT t).1) hχ pχ h1 hp
  have hc : Tendsto (fun r : ℕ => center P (P.label (r+2) (r+2) (r+2) x)) atTop (𝓝 y) :=
    center_diag P x
  have hm : Tendsto (fun r : ℕ => model P F χ (rate k) A B C p
      (center P (P.label (r+2) (r+2) (r+2) x))) atTop (𝓝 (model P F χ (rate k) A B C p y)) :=
    ((model_cont P (F := F) hχ (rate k) A B C p).tendsto y).comp hc
  have hy : y.2.1/P.R ∈ Ioo 0 π := by
    refine ⟨div_pos hx hR, (div_lt_iff₀ hR).mpr ?_⟩
    exact (AxisCells.rep_mem P.latLength_pos x.2.1).2
  have hS : 0 < sin (y.2.1/P.R) := sin_pos_of_mem_Ioo hy
  have hs : Tendsto (fun r : ℕ => sin (midAngle (P.label (r+2) (r+2) (r+2) x).2.1)) atTop
      (𝓝 (sin (y.2.1/P.R))) := by
    have g1 : Tendsto (fun r : ℕ => sin ((center P (P.label (r+2) (r+2) (r+2) x)).2.1/P.R)) atTop
        (𝓝 (sin (y.2.1/P.R))) := by
      have : Continuous fun z : Coordinates => sin (z.2.1/P.R) := by fun_prop
      exact (this.tendsto y).comp hc
    refine g1.congr fun r => ?_
    rw [center_mid P (by omega)]
  have hn : Tendsto (fun r : ℕ => π/((r+2:ℕ):ℝ) + 2*π/((r+2:ℕ):ℝ)) atTop (𝓝 0) := by
    have a1 := (tendsto_const_div_atTop_nhds_zero_nat π).comp (tendsto_add_atTop_nat 2)
    have a2 := (tendsto_const_div_atTop_nhds_zero_nat (2*π)).comp (tendsto_add_atTop_nat 2)
    simpa using a1.add a2
  have hsh : Tendsto (fun r : ℕ => |shape (r+2) - 1|) atTop (𝓝 0) := by
    have := ((shape_limit.comp (tendsto_add_atTop_nat 2)).sub_const 1).abs
    simpa using this
  have he : Tendsto (fun r : ℕ => K * (|shape (r+2) - 1| + (π/((r+2:ℕ):ℝ) + 2*π/((r+2:ℕ):ℝ))/
      sin (midAngle (P.label (r+2) (r+2) (r+2) x).2.1))) atTop (𝓝 0) := by
    have := (hsh.add (hn.div hs hS.ne')).const_mul K
    simpa using this
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₀,hN⟩ := h (ε/4) (by positivity)
  filter_upwards [eventually_ge_atTop N₀, he.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
    Metric.tendsto_nhds.mp hm (ε/4) (by positivity)] with r a1 a2 a3
  have b1 := hN (r+2) (r+2) (r+2) (by omega) (by omega) (P.label (r+2) (r+2) (r+2) x)
  rw [← Real.dist_eq] at b1
  refine (dist_triangle _ (model P F χ (rate k) A B C p
    (center P (P.label (r+2) (r+2) (r+2) x))) _).trans_lt ?_
  linarith

end Ordered.Charts.Zonal
end
