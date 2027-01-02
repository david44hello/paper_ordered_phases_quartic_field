-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoWeakRing
public import Ordered.Proofs.LatitudeGeoWeakPeriodic
public import Ordered.Proofs.LatitudeGeoChart
public import Ordered.Proofs.LatitudeHeat

/-! The resolvent of the ring limit satisfies the weak equation on all zonal tests. The discrete identity is exact, and all factors other than the resolvent kernel are bounded. -/
@[expose] public section
noncomputable section
open Polynomial Real Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace Ordered.Charts.Zonal
open Latitude RingHeat

/-- Integration against a square integrable factor maps product L² to L². -/
theorem row_mem {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Y}
    {ρ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] {f : Y × X → ℝ} {g : X → ℝ}
    (hf : MemLp f 2 (μ.prod ρ)) (hg : MemLp g 2 ρ) :
    MemLp (fun y => ∫ x, f (y,x) * g x ∂ρ) 2 μ := by
  have hm : AEStronglyMeasurable (fun y => ∫ x, f (y,x) * g x ∂ρ) μ :=
    (hf.aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd)).integral_prod_right'
  have h2 := hf.integrable_sq
  rw [memLp_two_iff_integrable_sq hm]
  refine Integrable.mono' (h2.integral_prod_left.mul_const (∫ x, g x^2 ∂ρ)) (hm.pow 2) ?_
  filter_upwards [((integrable_prod_iff h2.aestronglyMeasurable).mp h2).1,
    hf.aestronglyMeasurable.prodMk_left] with y h3 h4
  have h5 := PeriodicWeak.cauchy ((memLp_two_iff_integrable_sq h4).mpr h3) hg
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h5 2).trans_eq ?_
  rw [mul_pow, sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

theorem strong_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : ℕ → X → ℝ}
    {v : X → ℝ} (h : Strong μ 1 u v) :
    Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, v x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h.one_integral
  rw [← integral_sub (memLp_one_iff_integrable.mp (h.mem n)) (memLp_one_iff_integrable.mp h.limit)]
  exact norm_integral_le_integral_norm _

theorem strong_const {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} {g : X → ℝ}
    (hm : Measurable g) (hg : MemLp g p μ) : Strong μ p (fun _ => g) g :=
  ⟨fun _ => hm, fun _ => hg, hg, by simp⟩

/-- The kernel inverts the shifted Laplacian in the second index. -/
theorem kernel_inverts {ι : Type*} [Fintype ι] {G : Mesh ι} (h : G.Valid) (x : ι → ℝ) (j : ι) :
    ∑ i, G.w i * (G.op x i * h.C i j) = x j := by
  have h1 := h.represent (G.op x) j
  have h2 : h.iso.symm (G.op x) = x := h.iso.symm_apply_apply x
  rw [h2] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.C_symm i j]
  ring

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

/-- The test itself, in physical coordinates. -/
def sample (χ : ℝ → ℝ) (A B C : ℝ) (p : ℝ[X]) (y : Coordinates) :=
  χ y.1 * p.eval (arcHeight A B C (y.2.1/P.R) y.2.2)

theorem sample_cont {χ : ℝ → ℝ} (hχ : Continuous χ) (A B C : ℝ) (p : ℝ[X]) :
    Continuous (sample P χ A B C p) := by
  have h2 : Continuous fun y : Coordinates => arcHeight A B C (y.2.1/P.R) y.2.2 := by
    unfold arcHeight; fun_prop
  exact (hχ.comp continuous_fst).mul (p.continuous.comp h2)

/-- Almost every point is off the first pole. -/
theorem off_pole : ∀ᵐ x ∂vol P hℓ hT, 0 < (base P x).2.1 := by
  filter_upwards [ae_axes P hℓ hT (weighted_generic _ _ 1 one_pos) (weighted_generic _ _ 1 one_pos)
    (weighted_generic _ _ 1 one_pos)] with x hx
  have h := hx.2.1 0
  rw [div_one, Nat.cast_zero] at h
  exact lt_of_le_of_ne (AxisCells.rep_mem P.latLength_pos x.2.1).1 (Ne.symm h)

theorem equation_measurable (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT))
    (hS : P.RingLimit hℓ hT S) {g : Coordinates → ℝ} (gm : Measurable g)
    (hg : MemLp g 2 (vol P hℓ hT)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ)
    (pχ : Function.Periodic χ P.period) {A B C : ℝ} (h1 : A^2 + B^2 + C^2 = 1)
    {p : ℝ[X]} {k : ℕ} (hp : Eigen p k) :
    ∫ x, (∫ y, P.resolvent S (x,y) * g y ∂vol P hℓ hT) *
      model P (P.smoothFactor ℓ hℓ hT) χ (rate k) A B C p (base P x) ∂vol P hℓ hT =
    ∫ y, g y * sample P χ A B C p (base P y) ∂vol P hℓ hT := by
  let F := P.smoothFactor ℓ hℓ hT
  let ν := vol P hℓ hT
  obtain ⟨M,hM⟩ := discrete_bound P hℓ hT hχ pχ h1 hp
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp hM
  let n (r : ℕ) := (r+r₀)+2
  have hn : Tendsto n atTop atTop :=
    (tendsto_add_atTop_nat 2).comp (tendsto_add_atTop_nat r₀)
  have hn2 (r : ℕ) : 2 ≤ n r := by simp only [n]; omega
  let R (r : ℕ) := P.ringModel F (n r) (n r) (n r)
  let Q (r : ℕ) := P.partition hℓ hT (n r) (n r) (n r)
  let G := P.resolvent S
  have hC : Strong (ν.prod ν) 2 (Cells.kernel Q fun r => (R r).C) G :=
    (P.physical_rows hℓ hT hn2 hn S.kernel S.half (hS n n n hn2 hn hn hn) S.measurable).1
  let h (r : ℕ) (z : Ring (n r) (n r) (n r)) := discrete P F χ A B C p (n r) (n r) (n r) z
  let a (r : ℕ) (x : Coordinates × Coordinates) :=
    (Q r).density ((Q r).site x.1) * h r ((Q r).site x.1)
  let T (x : Coordinates) := model P F χ (rate k) A B C p (base P x)
  have am (r : ℕ) : Measurable (a r) :=
    ((Q r).step fun i => (Q r).density i * h r i).comp measurable_fst
  have hdens (r : ℕ) (i : Ring (n r) (n r) (n r)) : |(Q r).density i| ≤ 25^3 := by
    have hb := P.partition_bounds hℓ hT i
    rw [abs_of_nonneg (by linarith [hb.1])]
    exact hb.2
  have ab (r : ℕ) (x : Coordinates × Coordinates) : |a r x| ≤ 25^3 * M := by
    simp only [a]
    rw [abs_mul]
    exact mul_le_mul (hdens r _) (hr₀ (r+r₀) (by omega) _) (abs_nonneg _) (by norm_num)
  have hlim : Converges (ν.prod ν) a fun x => T x.1 := by
    apply Converges.ae am
    filter_upwards [Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν) |>.ae
      (off_pole P hℓ hT)] with x hx
    have g1 := P.partition_density hℓ hT (n' := n) (m' := n) hn x.1
    have g2 := (discrete_limit P hℓ hT hχ pχ h1 hp hx).comp (tendsto_add_atTop_nat r₀)
    have g3 := g1.mul g2
    rw [one_mul] at g3
    exact g3
  have hgs : Strong (ν.prod ν) 2 (fun _ x => g x.2) fun x => g x.2 :=
    strong_const (gm.comp measurable_snd) (hg.comp_snd ν)
  have hI := (hC.prod hgs).weight hlim fun r => ae_of_all _ (ab r)
  have l1 := strong_integral hI
  have hlimI := memLp_one_iff_integrable.mp hI.limit
  have e1 : ∫ z, T z.1 * (G z * g z.2) ∂ν.prod ν =
      ∫ x, (∫ y, G (x,y) * g y ∂ν) * T x ∂ν := by
    rw [integral_prod _ hlimI]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [integral_const_mul, mul_comm]
  have e2 (r : ℕ) : ∫ z, a r z * (Cells.kernel Q (fun r => (R r).C) r z * g z.2) ∂ν.prod ν =
      ∫ y, g y * sample P χ A B C p (center P (P.label (n r) (n r) (n r) y)) ∂ν := by
    rw [integral_prod_symm _ (memLp_one_iff_integrable.mp (hI.mem r))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    let j := (Q r).site y
    have g1 := (Q r).sum_eq fun i => h r i * (R r).ok.C i j
    have g2 := kernel_inverts (R r).ok (fun z : Ring (n r) (n r) (n r) => χ (P.instant z.1) *
      p.eval (arcHeight A B C (midAngle z.2.1) (z.2.2.val * (2*π/n r)))) j
    have g3 : sample P χ A B C p (center P j) = χ (P.instant j.1) *
        p.eval (arcHeight A B C (midAngle j.2.1) (j.2.2.val * (2*π/n r))) := by
      unfold sample
      rw [center_mid P (by have := hn2 r; omega)]
      rfl
    change ∫ x, a r (x,y) * ((R r).ok.C ((Q r).site x) j * g y) ∂ν =
      g y * sample P χ A B C p (center P j)
    rw [g3, ← g2]
    refine Eq.trans ?_ (congrArg (g y * ·) g1)
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [a]
    ring
  have l2 : Tendsto (fun r => ∫ y, g y *
      sample P χ A B C p (center P (P.label (n r) (n r) (n r) y)) ∂ν) atTop
      (𝓝 (∫ y, g y * sample P χ A B C p (base P y) ∂ν)) := by
    obtain ⟨X,hX⟩ := periodic_bounded P.period_pos pχ hχ.continuous
    obtain ⟨M',hM'⟩ := poly_bound p
    have hX0 : 0 ≤ X := (abs_nonneg _).trans (hX 0)
    have hsb (y : Coordinates) : |sample P χ A B C p y| ≤ X*M' := by
      unfold sample
      rw [abs_mul]
      exact mul_le_mul (hX _) (hM' _ (height_bound h1 _ _)) (abs_nonneg _) hX0
    refine tendsto_integral_of_dominated_convergence (fun y => |g y| * (X*M')) (fun r => ?_)
      ((hg.integrable one_le_two).abs.mul_const _) (fun r => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => ?_)
    · exact (gm.mul ((Q r).step fun i => sample P χ A B C p (center P i))).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hsb _) (norm_nonneg _)
    · have g1 := ((sample_cont P hχ.continuous A B C p).tendsto (base P y)).comp
        ((center_diag P y).comp (tendsto_add_atTop_nat r₀))
      exact g1.const_mul (g y)
  rw [e1] at l1
  exact tendsto_nhds_unique (l1.congr e2) l2

theorem equation (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT))
    (hS : P.RingLimit hℓ hT S) {g : Coordinates → ℝ}
    (hg : MemLp g 2 (vol P hℓ hT)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ)
    (pχ : Function.Periodic χ P.period) {A B C : ℝ} (h1 : A^2 + B^2 + C^2 = 1)
    {p : ℝ[X]} {k : ℕ} (hp : Eigen p k) :
    ∫ x, (∫ y, P.resolvent S (x,y) * g y ∂vol P hℓ hT) *
      model P (P.smoothFactor ℓ hℓ hT) χ (rate k) A B C p (base P x) ∂vol P hℓ hT =
    ∫ y, g y * sample P χ A B C p (base P y) ∂vol P hℓ hT := by
  let g' := hg.aestronglyMeasurable.mk g
  have he : g =ᵐ[vol P hℓ hT] g' := hg.aestronglyMeasurable.ae_eq_mk
  have h2 := equation_measurable P hℓ hT S hS (g := g')
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable (hg.ae_eq he) hχ pχ h1 hp
  have e1 (x : Coordinates) : ∫ y, P.resolvent S (x,y) * g y ∂vol P hℓ hT =
      ∫ y, P.resolvent S (x,y) * g' y ∂vol P hℓ hT :=
    integral_congr_ae (he.mono fun y hy => by dsimp only; rw [hy])
  simp only [e1]
  rw [h2]
  exact integral_congr_ae (he.mono fun y hy => by dsimp only; rw [hy])

/-- The resolvent kernel is square integrable. -/
theorem resolvent_mem (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hS : P.RingLimit hℓ hT S) :
    MemLp (P.resolvent S) 2 ((vol P hℓ hT).prod (vol P hℓ hT)) := by
  let n (r : ℕ) := r+2
  have hn : Tendsto n atTop atTop := tendsto_add_atTop_nat 2
  have hn2 (r : ℕ) : 2 ≤ n r := by simp only [n]; omega
  exact (P.physical_rows hℓ hT hn2 hn S.kernel S.half (hS n n n hn2 hn hn hn) S.measurable).1.limit

end Ordered.Charts.Zonal
end
