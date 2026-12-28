-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatDense
public import Ordered.Proofs.LatitudeRingHeatScaled

/-! Norm convergence of the ring resolvents at a large spectral parameter. The limit is found on separated tests, by induction on the degree in the polar coordinate. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal RealInnerProductSpace
namespace Ordered.Charts.RingHeat
open Latitude AxisCells

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

open Classical in
/-- Class of a function, zero when it is not square integrable. -/
def cls (F : Coordinates → ℝ) : Space (vol P hℓ hT) :=
  if h : MemLp F 2 (vol P hℓ hT) then h.toLp F else 0

theorem cls_ae {F : Coordinates → ℝ} (h : MemLp F 2 (vol P hℓ hT)) :
    ⇑(cls P hℓ hT F) =ᵐ[vol P hℓ hT] F := by
  rw [cls, dite_eq_left h]
  exact h.coeFn_toLp

theorem bounded_mem {F : Coordinates → ℝ} (hF : Continuous F) {B : ℝ} (hb : ∀ y, |F y| ≤ B) :
    MemLp F 2 (vol P hℓ hT) :=
  MemLp.of_bound hF.aestronglyMeasurable B (ae_of_all _ hb)

theorem base_interior {x : Coordinates} (hx : x ∈ interior P) : base P x = x := by
  obtain ⟨h1,h2,h3⟩ := hx
  unfold base
  rw [rep_eq (Ioo_subset_Ico_self h1), rep_eq (Ioo_subset_Ico_self h2),
    rep_eq (Ioo_subset_Ico_self h3)]

/-- Samples at the cell centers converge strongly. -/
theorem sample_tendsto {F : Coordinates → ℝ} (hF : Continuous F) {B : ℝ} (hb : ∀ y, |F y| ≤ B) :
    Tendsto (fun p => up (ringCells P hℓ hT p) (fun i => F (center P i))) fine
      (𝓝 (cls P hℓ hT F)) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hm := bounded_mem P hℓ hT hF hb
  let f (p : Counts) (x : Coordinates) :=
    √((ringCells P hℓ hT p).density (siteAt P p x)) * F (center P (siteAt P p x)) - F x
  have hfm (p : Counts) : Measurable (f p) :=
    ((step_meas (ringCells P hℓ hT p) (fun i => F (center P i))).sub hF.measurable)
  have hfb (p : Counts) (x : Coordinates) : |f p x| ≤ 25^3*B + B := by
    have h1 := (P.partition_bounds hℓ hT (n := p.1.1) (m := p.1.2.1) (N := p.1.2.2)
      (siteAt P p x)).2
    have h2 : √((ringCells P hℓ hT p).density (siteAt P p x)) ≤ 25^3 :=
      (sqrt_le_sqrt h1).trans (sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    refine (abs_sub _ _).trans (add_le_add ?_ (hb x))
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul h2 (hb _) (abs_nonneg _) (by norm_num)
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := vol P hℓ hT)
    (l := fine) (F := fun p x => f p x ^ 2) (f := fun _ => 0) (fun _ => (25^3*B+B)^2)
    (Eventually.of_forall fun p => ((hfm p).pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun p => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfb p x) 2)
    (integrable_const _) (by
      filter_upwards [ae_interior P hℓ hT] with x hx
      have h1 := (density_tendsto P hℓ hT x).sqrt
      have h2 := (hF.tendsto (base P x)).comp (center_tendsto P x)
      rw [base_interior P hx] at h2
      have h3 := ((h1.mul h2).sub_const (F x)).pow 2
      simpa using h3)
  rw [integral_zero] at hd
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (p : Counts) : ‖up (ringCells P hℓ hT p) (fun i => F (center P i)) -
      cls P hℓ hT F‖ = √(∫ x, f p x^2 ∂vol P hℓ hT) := by
    rw [← sqrt_sq (norm_nonneg _), Heat.Kernel.sq_norm]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (up (ringCells P hℓ hT p) (fun i => F (center P i)))
      (cls P hℓ hT F), lift_ae (ringCells P hℓ hT p) (fun i => F (center P i)),
      cls_ae P hℓ hT hm] with x a b c
    rw [a, Pi.sub_apply, up_apply, b, c]
    rfl
  simp only [he]
  simpa using hd.sqrt

/-- The polar weight is integrable, uniformly in the mesh. -/
theorem polar_mass (p : Counts) : ∑ x, (ringMesh P hℓ hT p).w x * (1/sin (midAngle x.2.1)) ≤
    25^3 * (P.period * (2*π) * (P.latLength * P.R)) := by
  have hR := P.radius_pos
  have hs (i : Fin p.1.1) : 0 < sin (midAngle i) := by
    have := radius_pos hR p.2.1 i
    change 0 < P.R * sin (midAngle i) at this
    exact pos_of_mul_pos_right this hR.le
  have hd := P.dt_pos p.1.2.2
  have hl := longitude_pos p.1.2.1
  have hc := chord_pos hR p.2.1
  calc _ ≤ ∑ x : Ring p.1.1 p.1.2.1 p.1.2.2,
        25^3 * (P.dt p.1.2.2 * longitude p.1.2.1 * (chord P.R p.1.1 * P.R)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hf := P.smooth_bounds hℓ hT (P.instant x.1)
        have e1 : (ringMesh P hℓ hT p).w x = (P.smoothFactor ℓ hℓ hT).f (P.instant x.1)^3 *
            (P.dt p.1.2.2 * (longitude p.1.2.1 * weight P.R x.2.1)) := rfl
        have e2 : weight P.R x.2.1 = chord P.R p.1.1 * (P.R * sin (midAngle x.2.1)) :=
          weight_eq _ _
        have := (hs x.2.1).ne'
        rw [e1, e2]
        calc _ = (P.smoothFactor ℓ hℓ hT).f (P.instant x.1)^3 *
              (P.dt p.1.2.2 * longitude p.1.2.1 * (chord P.R p.1.1 * P.R)) := by field_simp
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact pow_le_pow_left₀ (by linarith [hf.1]) hf.2 3
    _ = 25^3 * ((p.1.2.2 * P.dt p.1.2.2) * (p.1.2.1 * longitude p.1.2.1) *
        ((p.1.1 * chord P.R p.1.1) * P.R)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card,
          ZMod.card, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := by
        have hm : (p.1.2.1:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
        have hn : (p.1.1:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
        have h1 : (p.1.2.1:ℝ) * longitude p.1.2.1 = 2*π := by unfold longitude; field_simp
        have h2 : (p.1.1:ℝ) * width P.R p.1.1 = P.latLength := by
          unfold width Physical.latLength; field_simp
        rw [P.full_period, h1]
        have h3 := mul_le_mul_of_nonneg_left (chord_width hR p.2.1) (Nat.cast_nonneg (α := ℝ) p.1.1)
        rw [h2] at h3
        have := P.period_pos
        gcongr

variable {q : ℝ} (hq : 1 ≤ q)

abbrev res (p : Counts) := solveOp (slowSite P hℓ hT q p) (slowValid P hℓ hT hq p)

/-- Consistency and stability give strong convergence. -/
theorem stable {F Φ : Coordinates → ℝ} (hF : Continuous F) (hΦ : Continuous Φ) {A B : ℝ}
    (hA : ∀ y, |F y| ≤ A) (hB : ∀ y, |Φ y| ≤ B)
    (hc : ∀ ε > 0, ∀ᶠ p : Counts in fine, ∀ x : Ring p.1.1 p.1.2.1 p.1.2.2,
      |(slowMesh P hℓ hT q p).op (fun z => F (center P z)) x - Φ (center P x)| ≤
        ε / sin (midAngle x.2.1)) :
    Tendsto (fun p => res P hℓ hT hq p (cls P hℓ hT Φ)) fine (𝓝 (cls P hℓ hT F)) := by
  obtain ⟨S,hS,hr⟩ := slow_rows P hℓ hT hq
  let Z := 25^3 * (P.period * (2*π) * (P.latLength * P.R))
  have hZ : 0 < Z := by
    have := P.period_pos; have := P.latLength_pos; have := P.radius_pos
    unfold Z; positivity
  have h1 := sample_tendsto P hℓ hT hF hA
  have h2 := sample_tendsto P hℓ hT hΦ hB
  refine h1.congr_dist ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε/(4*√S*Z)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hc η hη, (Metric.tendsto_nhds.mp h2) (ε/2) (half_pos hε)] with p a1 a2
  let Q := slowSite P hℓ hT q p
  let h := slowValid P hℓ hT hq p
  let u : Ring p.1.1 p.1.2.1 p.1.2.2 → ℝ := fun z => F (center P z)
  let φ : Ring p.1.1 p.1.2.1 p.1.2.2 → ℝ := fun z => Φ (center P z)
  have e1 : res P hℓ hT hq p (cls P hℓ hT Φ) - up Q u =
      up Q (solve h (down Q (cls P hℓ hT Φ - up Q φ))) +
        up Q (solve h (φ - (slowMesh P hℓ hT q p).op u)) := by
    rw [← map_add, ← map_add, map_sub, down_up Q h, sub_add_sub_cancel, map_sub, map_sub,
      solve_op]
    rfl
  have e2 : ‖up Q (solve h (down Q (cls P hℓ hT Φ - up Q φ)))‖ ≤ ‖cls P hℓ hT Φ - up Q φ‖ :=
    ((solveOp Q h).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (solveOp_norm Q h))
  have e3 : ‖up Q (solve h (φ - (slowMesh P hℓ hT q p).op u))‖ ≤ ε/4 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [up_norm Q h]
    refine (solve_one_two h (hr p) _).trans ?_
    have l1 : (slowMesh P hℓ hT q p).L1 (φ - (slowMesh P hℓ hT q p).op u) ≤ η*Z := by
      calc _ ≤ ∑ x, (ringMesh P hℓ hT p).w x * (η * (1/sin (midAngle x.2.1))) := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
              ((ringValid P hℓ hT p).pos x).le
            change |φ x - (slowMesh P hℓ hT q p).op u x| ≤ _
            rw [abs_sub_comm, mul_one_div]
            exact a1 x
        _ = η * ∑ x, (ringMesh P hℓ hT p).w x * (1/sin (midAngle x.2.1)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (polar_mass P hℓ hT p) hη.le
    have l0 : 0 ≤ (slowMesh P hℓ hT q p).L1 (φ - (slowMesh P hℓ hT q p).op u) :=
      h.mass_nn fun _ => abs_nonneg _
    calc _ ≤ S*(η*Z)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0 l1 2) hS.le
      _ = (√S*(η*Z))^2 := by rw [mul_pow (√S), sq_sqrt hS.le]
      _ = _ := by
        congr 1
        unfold η
        have := (sqrt_pos.mpr hS).ne'
        field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  change ‖res P hℓ hT hq p (cls P hℓ hT Φ) - up Q u‖ < ε
  rw [e1]
  rw [dist_comm, dist_eq_norm] at a2
  change ‖cls P hℓ hT Φ - up Q φ‖ < ε/2 at a2
  linarith [norm_add_le (up Q (solve h (down Q (cls P hℓ hT Φ - up Q φ))))
    (up Q (solve h (φ - (slowMesh P hℓ hT q p).op u)))]

end Ordered.Charts.RingHeat
end
