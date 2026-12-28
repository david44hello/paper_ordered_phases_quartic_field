-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarLimit
public import Ordered.Proofs.ProfileBuiltZone

/-! The two limits in the coordinates of the two graphs. The common resolvent has regular values against the line kernel and against the flat kernel, with one exclusion in chord distance. The two limiting densities differ by the chart shift, and the integral over the box is the integral over one period. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField FiniteParts.Flux Charts

section Values
variable (P : Charts.Physical) {v : E} (e : Motion.Axes v)
    (S : P.HeatFamily (factor P)) (K : Resolution P.R)

/-- The points at chord distance more than η. -/
def apart (η : ℝ) (x : Coordinates) : Set Coordinates := {y | η < chord (P.lift e x) (P.lift e y)}

/-- The fourth row of the common resolvent outside the exclusion. -/
def common4 (η : ℝ) (x : Coordinates) : ℝ :=
  ∫ y in apart P e η x, P.resolvent S (x,y) ^ 4 ∂P.coordMeasure (factor P)

/-- The triangle row of the common resolvent with three separated vertices. -/
def commonTri (η : ℝ) (x : Coordinates) : ℝ :=
  ∫ q in {q : Coordinates × Coordinates | q.1 ∈ apart P e η x ∧ q.2 ∈ apart P e η x ∧
      q.2 ∈ apart P e η q.1},
    P.resolvent S (x,q.1) ^ 2 * P.resolvent S (q.1,q.2) ^ 2 * P.resolvent S (q.2,x) ^ 2
      ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))

/-- The regular values of the common resolvent against the line kernel, on the set A. -/
structure RingValues (A : Set Coordinates) (d H T : Coordinates → ℝ) : Prop where
  diag : Physical.HasDiagonal (P.coordMeasure (factor P)) univ
    (fun x => P.resolvent S x - P.ringPair e (factor P) K x.1 x.2) d
  fourth : ∀ᵐ x ∂P.coordMeasure (factor P), x ∈ A →
    Tendsto (fun η => common4 P e S η x - line4 K η/P.profile (P.clock x) - 4*d x*line3 K η)
      (𝓝[>] 0) (𝓝 (H x))
  triangle : ∀ᵐ x ∂P.coordMeasure (factor P), x ∈ A →
    Tendsto (fun η => lineTri K η - commonTri P e S η x) (𝓝[>] 0) (𝓝 (T x))

/-- The regular values against the flat kernel, with the same exclusion of the common kernel. -/
structure FlatValues (A : Set Coordinates) (d H T : Coordinates → ℝ) : Prop where
  diag : ∀ s, Physical.HasDiagonal (P.coordMeasure (factor P)) (P.zoneOf (1/4) s)
    (fun x => P.resolvent S x - P.flatPair e x.1 x.2) d
  fourth : ∀ᵐ x ∂P.coordMeasure (factor P), x ∈ A →
    Tendsto (fun η => common4 P e S η x - yuk4 (P.profile (P.clock x)*η) -
      4*d x*yuk3 (P.profile (P.clock x)*η)) (𝓝[>] 0) (𝓝 (H x))
  triangle : ∀ᵐ x ∂P.coordMeasure (factor P), x ∈ A →
    Tendsto (fun η => yukTri (P.profile (P.clock x)*η) - commonTri P e S η x) (𝓝[>] 0) (𝓝 (T x))

end Values

/-- The points at which the test profile differs from the base. -/
def busy (P : Charts.Physical) {b : ℝ} (hb : 0 < b) : Set Coordinates :=
  {x | (ramp P.R hb).χ (P.clock x) ≠ 0}

/-- The changed times lie away from the two turning points, where the smooth factor is exact. -/
theorem busy_factor (P : Charts.Physical) {b : ℝ} (hb : 0 < b) (hb' : 4 ≤ b) {t : ℝ}
    (ht : t ∈ Icc 0 P.period) (h : (ramp P.R hb).χ t ≠ 0) : (factor P).f t = P.profile t := by
  have hg : b < gap P.R t := by
    by_contra! h'
    exact h (max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hb.le)))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hg
  obtain ⟨h2,h3⟩ := lt_min_iff.mp h2
  rw [abs_of_nonneg ht.1] at h1
  rw [show Collars.period P.R = P.period from rfl,abs_of_nonpos (by linarith [ht.2])] at h3
  have hh : P.period = 2*halfTime P.R := rfl
  have hw : width < 4 := by norm_num [width]
  refine P.smooth_exact width_pos (width_small P) ?_
  rcases le_total t (halfTime P.R) with h | h
  · rw [abs_of_nonpos (by linarith)] at h2
    exact Or.inl ⟨by linarith,by linarith⟩
  · rw [abs_of_nonneg (by linarith)] at h2
    exact Or.inr ⟨by linarith,by linarith⟩

/-- The changed times have height more than 1/4 from both spheres. -/
theorem busy_range (P : Charts.Physical) {b : ℝ} (hb : 0 < b) (hb' : 4 ≤ b) (hR : 8 ≤ P.R)
    {t : ℝ} (ht : t ∈ Icc 0 P.period) (hx : (ramp P.R hb).χ t ≠ 0) :
    P.R * P.profile t ∈ P.zoneRadii (1/4) := by
  have hr := P.radius_pos
  have hg : b < gap P.R t := by
    by_contra! h
    refine hx (max_eq_left ((min_le_right _ _).trans ?_))
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hb.le
  have hh : P.period = 2*halfTime P.R := rfl
  have hl : halfTime P.R = P.R*log 5 := rfl
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hg
  obtain ⟨h2,h3⟩ := lt_min_iff.mp h2
  rw [abs_of_nonneg ht.1] at h1
  rw [show Collars.period P.R = P.period from rfl,abs_of_nonpos (by linarith [ht.2])] at h3
  let u := min t (P.period-t)
  have hu : 4 < u := lt_min (by linarith) (by linarith)
  have hu' : u < halfTime P.R - 4 := by
    rcases le_total t (halfTime P.R) with h | h
    · rw [abs_of_nonpos (by linarith)] at h2
      exact (min_le_left _ _).trans_lt (by linarith)
    · rw [abs_of_nonneg (by linarith)] at h2
      exact (min_le_right _ _).trans_lt (by linarith)
  have hp : P.profile t = exp (u/P.R) := rfl
  change P.R * P.profile t ∈ Ioo (P.R+1/4) (5*P.R-1/4)
  rw [hp]
  constructor
  · have h := mul_le_mul_of_nonneg_left (add_one_le_exp (u/P.R)) hr.le
    rw [mul_add,mul_div_cancel₀ _ hr.ne'] at h
    linarith
  · let w := (halfTime P.R - u)/P.R
    have hw : 4/P.R < w := div_lt_div_of_pos_right (by linarith) hr
    have he : exp (u/P.R) = 5/exp w := by
      rw [eq_div_iff (exp_pos _).ne',← exp_add]
      have : u/P.R + w = log 5 := by
        simp only [w]
        rw [← add_div,add_sub_cancel,hl,mul_div_cancel_left₀ _ hr.ne']
      rw [this,exp_log (by norm_num)]
    have h1 : 1 + 4/P.R < exp w := by linarith [add_one_le_exp w]
    have h2 : 0 < 1+4/P.R := by positivity
    have h3 : 5/exp w < 5/(1+4/P.R) := div_lt_div_of_pos_left (by norm_num) h2 h1
    have h4 : P.R*(5/(1+4/P.R)) ≤ 5*P.R - 1/4 := by
      have e : P.R*(5/(1+4/P.R)) = 5*P.R^2/(P.R+4) := by field_simp
      rw [e,div_le_iff₀ (by linarith)]
      nlinarith
    rw [he]
    exact (mul_lt_mul_of_pos_left h3 hr).trans_le h4

/-- The changed points have distance more than 1/4 from both spheres. -/
theorem busy_zone (P : Charts.Physical) {b : ℝ} (hb : 0 < b) (hb' : 4 ≤ b) (hR : 8 ≤ P.R)
    {x : Coordinates} (hx : x ∈ busy P hb) : x ∈ P.zoneOf (1/4) (P.arc x) :=
  ⟨busy_range P hb hb' hR (Ico_subset_Icc_self (AxisCells.rep_mem P.period_pos _)) hx,rfl⟩

section Density
variable {R lam mu b : ℝ} {B : Budget} (J : Kernel R B) (hl : 0 < lam) (hb : 0 < b) (x : ℝ)

/-- The two densities at time t for one profile value a. -/
def ringTerm (mu t a d H T : ℝ) : ℝ :=
  amount (lam*a/profile R t) (exactChartB R lam mu J.K.BR1 J.K.JR1 (profile R t) a) d H T
def flatTerm (lam mu R t a d H T : ℝ) : ℝ :=
  amount (lam*(a/profile R t)) (dFlat lam mu (a/profile R t)/2) d H T

/-- Test minus base in the metric volume, on the ring graph and on the folded graph. -/
def ringDensity (mu : ℝ) (d H T : Coordinates → ℝ) (y : Coordinates) : ℝ :=
  let t := (metric J hl mu).clock y
  ringTerm (lam := lam) J mu t ((ramp R hb).patch x t) (d y) (H y) (T y) -
    ringTerm (lam := lam) J mu t (profile R t) (d y) (H y) (T y)
def flatDensity (mu : ℝ) (d H T : Coordinates → ℝ) (y : Coordinates) : ℝ :=
  let t := (metric J hl mu).clock y
  flatTerm lam mu R t ((ramp R hb).patch x t) (d y) (H y) (T y) -
    flatTerm lam mu R t (profile R t) (d y) (H y) (T y)

variable (hb' : 4 ≤ b) (hR : 8 ≤ R) {x} (hx : x ∈ Icc (1:ℝ) 5) {K : Resolution R}
    (hJ : ScalarBase J.K K) {v : E} (e : Motion.Axes v) {L : Lattices lam mu}
    (hL : FlatRows L.h L.tri)
include hb' hR hx hJ hL

/-- The two limits differ by the chart shift at almost every point. -/
theorem scalar_identity {S : (metric J hl mu).HeatFamily (factor (metric J hl mu))}
    (hS : (metric J hl mu).RingLimit width_pos (width_small _) S) {d H T d' H' T' : Coordinates → ℝ}
    (h : RingValues (metric J hl mu) e S K (busy (metric J hl mu) hb) d H T)
    (h' : FlatValues (metric J hl mu) e S (busy (metric J hl mu) hb) d' H' T') :
    ∀ᵐ y ∂(metric J hl mu).coordMeasure (factor (metric J hl mu)),
      ringDensity J hl hb x mu d H T y - flatDensity J hl hb x mu d' H' T' y =
        chartShift L J.K (profile R ((metric J hl mu).clock y))
            ((ramp R hb).patch x ((metric J hl mu).clock y)) -
          chartShift L J.K (profile R ((metric J hl mu).clock y))
            (profile R ((metric J hl mu).clock y)) := by
  let P := metric J hl mu
  have hm (s : Bool) := P.diagonal_match_zone e width_pos (width_small P) s S K width_zone hS
    (show P.B₁ = K.B from hJ.diag) h.diag (h'.diag s)
  filter_upwards [hm true,hm false,h.fourth,h.triangle,h'.fourth,h'.triangle]
    with y m₁ m₀ h₄ h₃ h₄' h₃'
  set t := P.clock y with ht
  have hr : 0 < R := P.radius_pos
  have hm' : t ∈ Icc 0 (period R) := Ico_subset_Icc_self (AxisCells.rep_mem P.period_pos _)
  have hp := zero_lt_one.trans_le (profile_mem hr hm').1
  have ha := zero_lt_one.trans_le ((ramp R hb).patch_mem hr hx hm').1
  by_cases hy : y ∈ busy P hb
  · have hz := busy_zone P hb hb' hR hy
    have hd : d' y = d y - K.B/profile R t - (1/profile R t-1)/(4*π) := by
      have hd : d' y = d y - P.B (P.profile t) / P.profile t := by
        cases hs : P.arc y <;> rw [hs] at hz
        · exact m₀ hz
        · exact m₁ hz
      rw [hd,Charts.Physical.B,show P.B₁ = K.B from hJ.diag]
      change _ - (K.B + (1-profile R t)/(4*π))/profile R t = _
      field_simp
      ring
    have key (a : ℝ) (ha : 0 < a) := scalar_point (lam := lam) (mu := mu) hL hJ hp ha hd
      (h₄ hy) (h₄' hy) (h₃ hy) (h₃' hy)
    rw [← key _ ha,← key _ hp]
    simp only [ringDensity,flatDensity,ringTerm,flatTerm]
    change _ - _ - (_ - _) = _
    ring
  · have hz : (ramp R hb).χ t = 0 := not_not.mp hy
    have he : (ramp R hb).patch x t = profile R t := by rw [Mask.patch,hz,zero_mul,add_zero]
    change ringTerm J mu t ((ramp R hb).patch x t) (d y) (H y) (T y) -
      ringTerm J mu t (profile R t) (d y) (H y) (T y) -
      (flatTerm lam mu R t ((ramp R hb).patch x t) (d' y) (H' y) (T' y) -
        flatTerm lam mu R t (profile R t) (d' y) (H' y) (T' y)) =
      chartShift L J.K (profile R t) ((ramp R hb).patch x t) - chartShift L J.K (profile R t) (profile R t)
    rw [he]
    simp only [sub_self]

omit hb' hR hx hJ hL in
/-- The integral of a function of the time over the box. -/
theorem scalar_clock (e₀ : Motion.Axes v) {φ : ℝ → ℝ} (hφ : IntegrableOn (fun t => (factor (metric J hl mu)).f t^3 * φ t)
    (Ioc 0 (period R))) :
    (∫ y, φ ((metric J hl mu).clock y) ∂(metric J hl mu).coordMeasure (factor (metric J hl mu))) =
      ∫ t in Ioc 0 (period R), area R * ((factor (metric J hl mu)).f t^3 * φ t) := by
  let P := metric J hl mu
  have hr : 0 < R := P.radius_pos
  let F := factor P
  let g : ℝ → ℝ := fun t => F.f t^3 * φ t
  have hφ' : IntegrableOn g (Ico 0 P.period) := (integrableOn_Ico_iff_integrableOn_Ioo).mpr
    ((integrableOn_Ioc_iff_integrableOn_Ioo).mp hφ)
  have hs : (FiniteParts.sphereMeasure R).real univ = area R := by
    rw [FiniteParts.sphereMeasure,dite_eq_left hr,measureReal_ennreal_smul_apply,
      map_measureReal_apply (FiniteParts.unitSphereToSphere R hr).continuous.measurable .univ,
      preimage_univ,FiniteParts.unitSphereMeasure_real_univ,ENNReal.toReal_ofReal (sq_nonneg R)]
    unfold area
    ring
  have hi : IntegrableOn (fun q : Cyl R => g q.1) P.box (FiniteParts.cylMeasure R) := by
    unfold IntegrableOn FiniteParts.cylMeasure Charts.Physical.box
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    exact hφ'.comp_fst _
  have h := P.lift_integral e₀ F hi
  have he : (fun y => g (P.lift e₀ y).1 / F.f (P.clock y)^3) = fun y => φ (P.clock y) := by
    funext y
    have := F.positive (P.clock y)
    change F.f (P.clock y)^3 * φ (P.clock y) / F.f (P.clock y)^3 = _
    field_simp
  rw [he] at h
  refine h.trans ?_
  unfold FiniteParts.cylMeasure Charts.Physical.box
  rw [← Measure.prod_restrict,Measure.restrict_univ,integral_fun_fst,hs,smul_eq_mul,
    integral_const_mul,integral_Ico_eq_integral_Ioc]
  rfl

end Density

end Ordered.Profile.Built
end
