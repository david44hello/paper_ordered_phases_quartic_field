-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatProduct
public import Ordered.Proofs.ChartsFamilies

/-!
# Space-time heat in the two conventions
The short-time
estimate only requires a lower bound on the period. In particular it
applies to the two annuli on the long physical time circle.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology Ordered.Thermal

namespace Ordered.Charts

namespace Mesh

variable {ι : Type*} [Fintype ι] {G : Mesh ι}

/-- Convert the squared estimate at time 2t to Thermal's real exponent. -/
theorem Valid.nash_kernel (h : G.Valid) {C : ℝ} (hc : 0 < C) (hn : G.Nash C)
    {s : ℝ} (hs : 0 < s) (i j : ι) :
    G.kernel s i j ≤ 8 * sqrt C * (1 + s ^ (-(3:ℝ)/2)) := by
  have hh : min (s/2) 1 ^ 3 * G.kernel s i j ^ 2 ≤ 8*C := by
    have h1 := h.heat_bound hc.le hn (half_pos hs) i j
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h1
    exact h1
  rcases le_total (s/2) 1 with hlo | hhi
  · rw [min_eq_left hlo] at hh
    have he : (s ^ (-(3:ℝ)/2)) ^ 2 = (s ^ (3:ℕ))⁻¹ := by
      rw [← Real.rpow_mul_natCast hs.le, show (-(3:ℝ)/2) * ↑(2:ℕ) = -((3:ℕ) : ℝ) by norm_num,
        Real.rpow_neg hs.le, Real.rpow_natCast]
    rw [mul_add]
    refine le_trans (b := 8 * sqrt C * s ^ (-(3:ℝ)/2)) ?_ (le_add_of_nonneg_left (by positivity))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, he, sq_sqrt hc.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  · rw [min_eq_right hhi] at hh
    rw [mul_add, mul_one]
    refine le_trans (b := 8 * sqrt C) ?_ (le_add_of_nonneg_right (by positivity))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt hc.le]
    linarith

theorem Valid.markov [DecidableEq ι] (h : G.Valid) {C : ℝ} (hc : 0 < C) (hn : G.Nash C) :
    MarkovHeatSemigroup G.w G.matrix G.kernel (8 * sqrt C) where
  hω := h.pos
  hL := h.graph
  hA₀ := by positivity
  p_zero := G.kernel_zero
  nonneg _ ht := h.kernel_nn ht
  symm t _ := h.kernel_symm t
  markov t _ := h.kernel_mass t
  semi s _ t _ := h.kernel_semi s t
  hasDeriv := h.kernel_deriv
  heat_bound _ hs := h.nash_kernel hc hn hs

end Mesh

namespace Latitude

variable {n m N : ℕ} [NeZero m] [NeZero N] {R ε : ℝ}

/-- The actual product used by Thermal with the latitude weights and
both Laplacians fixed. No heat-kernel premises. -/
theorem thermal_product (hR : 1 ≤ R) (hn : 2 ≤ n) (hN : 2 ≤ N)
    (hε : 0 < ε) (hp : 1 ≤ N*ε) (hu : N*ε ≤ 4) (m : ℕ) [NeZero m] :
    MarkovHeatSemigroup
      (prodWeight N ε (fun x : Sites n m => 2*π/m * latitudeCellWeight R n x.1))
      (prodLapMat N ε (sphere R n m).matrix)
      (prodHeat (CircleHeat.mesh N ε).kernel (sphere R n m).kernel)
      (4 * 60 * spatialConstant) :=
  prodHeat_is_MarkovHeatSemigroup (CircleHeat.periodic hε hN hp hu) (thermal_spatial hR hn m)

theorem markov_product (hR : 1 ≤ R) (hn : 2 ≤ n) (hN : 2 ≤ N)
    (hε : 0 < ε) (hp : 1 ≤ N*ε) (hu : N*ε ≤ 4) (m : ℕ) [NeZero m] :
    let G := (sphere R n m).periodic N ε
    MarkovHeatSemigroup G.w G.matrix G.kernel (4 * 60 * spatialConstant) := by
  have h := sphere_valid (zero_lt_one.trans_le hR) n m
  dsimp only
  rw [h.thermal_matrix N hε, h.kernel_product N hε]
  exact prodHeat_is_MarkovHeatSemigroup (CircleHeat.periodic hε hN hp hu) (spatial hR hn m)

def productConstant := 20 * spatialConstant

theorem spatial_pos : 0 < spatialConstant := by unfold spatialConstant; positivity
theorem product_pos : 0 < productConstant := mul_pos (by norm_num) spatial_pos

/-- The short-time input of `Mesh.Valid.heat_change` for any period ≥ 1. -/
theorem product_short (hR : 1 ≤ R) (hn : 2 ≤ n) (hε : 0 < ε) (hp : 1 ≤ N*ε)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (x y : ZMod N × Sites n m) :
    ((sphere R n m).periodic N ε).kernel (t^2) x y ≤ productConstant / t^3 := by
  have h := sphere_valid (zero_lt_one.trans_le hR) n m
  have hs := sq_pos_of_pos ht.1
  have h1 := CircleHeat.kernel_sup hε hp hs x.1 y.1
  have h2 := (heat hR hn m hs x.2 y.2)
  rw [h.kernel_product N hε, prodHeat]
  rw [Real.sqrt_sq ht.1.le] at h1
  have hc := spatial_pos
  have hp' := ht.1
  have hu : t^2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
  have htime : 5 * (1 + t⁻¹) ≤ 10/t := by field_simp; linarith [ht.2]
  have hspace : spatialConstant * (1 + (t^2)⁻¹) ≤ 2*spatialConstant/t^2 := by
    field_simp
    linarith
  refine (mul_le_mul (h1.trans htime) (h2.2.trans hspace) h2.1 (by positivity)).trans_eq ?_
  unfold productConstant
  field_simp
  ring

theorem product_nash (hR : 1 ≤ R) (hn : 2 ≤ n) (m : ℕ) [NeZero m]
    (hε : 0 < ε) (hp : 1 ≤ N*ε) :
    ((sphere R n m).periodic N ε).Nash (32 * productConstant^2) :=
  ((sphere_valid (zero_lt_one.trans_le hR) n m).periodic N hε).nash_of_heat product_pos.le
    (fun _ ht i j => product_short hR hn hε hp ht i j)

end Latitude

namespace Physical

variable (P : Physical)

theorem period_lower : 1 ≤ P.period := by
  have hl : 4/5 ≤ log 5 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ)⁻¹)
    rw [log_inv] at he
    linarith
  unfold period
  nlinarith [P.hR]

theorem height_bounds (ℓ : ℝ) {t : ℝ} (ht : t ∈ Ico 0 P.period) :
    0 ≤ P.height ℓ t ∧ P.height ℓ t ≤ P.period := by
  have hu := ht.2.le
  have hn := ht.1
  have hb : 0 ≤ P.blend ℓ t := smoothTransition.nonneg _
  have hb' : P.blend ℓ t ≤ 1 := smoothTransition.le_one _
  have hv : 0 ≤ t + (P.period - 2*t) * P.blend ℓ t := by
    linarith [mul_nonneg hn (sub_nonneg.mpr hb'), mul_nonneg (sub_nonneg.mpr hu) hb]
  have hv' : t + (P.period - 2*t) * P.blend ℓ t ≤ P.period := by
    linarith [mul_nonneg hn hb, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb')]
  have he : 0 ≤ gate ℓ t := smoothTransition.nonneg _
  have he' : 0 ≤ gate ℓ (P.period-t) := smoothTransition.nonneg _
  exact ⟨mul_nonneg (mul_nonneg he he') hv,
    (mul_le_of_le_one_left hv ((mul_le_of_le_one_left he'
      (show gate ℓ t ≤ 1 from smoothTransition.le_one _)).trans
      (smoothTransition.le_one _))).trans hv'⟩

theorem smooth_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) (t : ℝ) :
    1 ≤ (P.smoothFactor ℓ hℓ hT).f t ∧ (P.smoothFactor ℓ hℓ hT).f t ≤ 25 := by
  have hr := P.radius_pos
  have hb := P.height_bounds ℓ (toIcoMod_mem_Ico' P.period_pos t)
  change 1 ≤ P.smoothRoot ℓ t ^ 2 ∧ P.smoothRoot ℓ t ^ 2 ≤ 25
  rw [smoothRoot, exp_half, sq_sqrt (exp_pos _).le]
  refine ⟨one_le_exp_iff.mpr (div_nonneg hb.1 hr.le), ?_⟩
  refine (exp_le_exp.mpr (div_le_div_of_nonneg_right hb.2 hr.le)).trans_eq ?_
  rw [period, show 2 * (P.R * log 5) / P.R = log 5 + log 5 by field_simp; ring,
    exp_add, exp_log (by norm_num)]
  norm_num

def chartNash := ((25:ℝ)^3)^5 * (32 * Latitude.productConstant^2)

theorem chart_nash {n m N : ℕ} [NeZero m] [NeZero N] (hn : 2 ≤ n)
    (f : ZMod N × Latitude.Sites n m → ℝ)
    (hf : ∀ i, 1 ≤ f i ∧ f i ≤ 25) : ((P.ring n m N).change f).Nash chartNash := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hp : 1 ≤ N * (P.period / N) := by
    rw [mul_div_cancel₀ _ hN.ne']; exact P.period_lower
  have hh := Latitude.product_nash P.hR hn m (div_pos P.period_pos hN) hp
  have hc := (P.ring_valid n m N).nash_change (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) ≤ 25) hf (by positivity) hh
  simpa only [one_pow, min_self, mul_one, div_one, chartNash] using hc

/-- A numerical bound independent of radius, cell count, smoothing width
and both periodic mesh counts. -/
theorem chart_heat {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
    {n : ℕ} (hn : 2 ≤ n) (m N : ℕ) [NeZero m] [NeZero N] :
    let G := (P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).mesh
    MarkovHeatSemigroup G.w G.matrix G.kernel (8 * sqrt chartNash) := by
  let F := P.smoothFactor ℓ hℓ hT
  let f := fun x : ZMod N × Latitude.Sites n m => F.f (P.instant x.1)
  have hf : ∀ i, 1 ≤ f i ∧ f i ≤ 25 := fun i => P.smooth_bounds hℓ hT _
  have hc : 0 < chartNash := by
    have h := Latitude.product_pos
    unfold chartNash; positivity
  exact ((P.ring_valid n m N).change (fun i => zero_lt_one.trans_le (hf i).1)).markov hc
    (P.chart_nash hn f hf)

end Physical

end Ordered.Charts
