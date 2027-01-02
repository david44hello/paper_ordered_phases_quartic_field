-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PressureThermal
public import Ordered.Proofs.ThermalRectangles

/-!
# Area bounds from rectangular trace comparisons and flat scaling

Rectangular pressure uses the actual time and transverse kernels with the infinite-volume subtractions.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

open Ordered.Pressure

/-- A transfer spectrum on a transverse slice. The largest eigenvalue is
listed first. The short-period bound is on a common root of this transfer. -/
structure Stretch (n : ℕ) (Z Z' cost : ℝ) where
  steps : ℕ
  positive : 0 < steps
  doubleTrace : ℝ
  thermal : ThermalSpectrum steps Z doubleTrace cost
  largest : ∀ i, thermal.values i ≤ thermal.values 0
  extended : HasSum (fun i => (thermal.values i ^ steps) ^ n) Z'

/-- The two inequalities preceding (fpres:size), including countably
many eigenvalues. -/
theorem Stretch.loss {n : ℕ} {Z Z' cost : ℝ} (h : Stretch n Z Z' cost) (hn : 0 < n) :
    Real.log Z - Real.log Z' / n ∈ Icc 0 cost := by
  let x := fun i => h.thermal.values i ^ h.steps
  have hx : ∀ i, 0 ≤ x i := fun i => pow_nonneg (h.thermal.nonneg i) _
  have h₀ : 0 < x 0 := pow_pos h.thermal.head_pos _
  have hmax (i) : x i ≤ x 0 := pow_le_pow_left₀ (h.thermal.nonneg i) (h.largest i) _
  have hz : HasSum x Z := h.thermal.traceL
  have hz₂ : HasSum (fun i => x i ^ 2) h.doubleTrace := by
    simpa only [x, ← pow_mul, mul_comm h.steps 2] using h.thermal.traceT
  have hz' : HasSum (fun i => x i ^ n) Z' := h.extended
  have hle (i) := le_hasSum hz i (fun j _ => hx j)
  have hZ := h₀.trans_le (hle 0)
  have hpow := le_hasSum hz' 0 (fun j _ => pow_nonneg (hx j) _)
  have hZ' := (pow_pos h₀ n).trans_le hpow
  have hZ₂ := (pow_pos h₀ 2).trans_le (le_hasSum hz₂ 0 (fun j _ => pow_nonneg (hx j) _))
  have hn' : 0 < (n : ℝ) := by positivity
  have hu : Z' ≤ Z ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    apply hasSum_le _ hz' (hz.mul_left _)
    intro i
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx i) (hle i) _) (hx i)
  have hd : h.doubleTrace ≤ x 0 * Z := by
    refine hasSum_le (fun i => ?_) hz₂ (hz.mul_left _)
    exact (sq (x i)).le.trans (mul_le_mul_of_nonneg_right (hmax i) (hx i))
  have htop := Real.log_le_log hZ' hu
  have hbot := Real.log_le_log (pow_pos h₀ n) hpow
  have htwo := Real.log_le_log hZ₂ hd
  rw [Real.log_pow] at htop hbot
  rw [Real.log_mul h₀.ne' hZ.ne'] at htwo
  constructor
  · rw [sub_nonneg, div_le_iff₀ hn']
    linarith
  · have hl : Real.log (x 0) ≤ Real.log Z' / n := by
      rw [le_div_iff₀ hn']
      linarith
    linarith [(h.thermal.bound h.positive).2]

/-- Bare traces for the test and unit profiles. A local scalar per volume
can be common to the two sizes, with no size bound whatsoever. -/
structure Rectangle (n : ℕ) (B C u v : ℝ) where
  P : Thermal.Box
  m : ℕ
  length : B = ((2*(m+1):ℕ):ℝ)*P.ε
  A : ℝ
  area : A = P.area
  z : ℝ
  z' : ℝ
  w : ℝ
  w' : ℝ
  scalar : ℝ
  test : Thermal.Box.Witness P n m z z' (C * A)
  base : Thermal.Box.Witness P n m w w' (C * A)
  before : u = (Real.log z - Real.log w) / (A * B) + scalar
  after : v = (Real.log z' - Real.log w') / (A * (n * B)) + scalar

theorem Rectangle.bound {n : ℕ} {B C u v : ℝ} (h : Rectangle n B C u v)
    (hn : 0 < n) (hB : 0 < B) : |u - v| ≤ C / B := by
  have hA : 0 < h.A := h.P.positive.trans_eq h.area.symm
  have ht := h.test.loss hn
  have hb := h.base.loss hn
  simp only [h.before, h.after]
  apply (mul_le_mul_iff_right₀ (mul_pos hA hB)).mp
  conv_lhs => rw [← abs_of_pos (mul_pos hA hB), ← abs_mul]
  have he : (h.A * B) * ((Real.log h.z - Real.log h.w) / (h.A * B) + h.scalar -
      ((Real.log h.z' - Real.log h.w') / (h.A * (n * B)) + h.scalar)) =
      (Real.log h.z - Real.log h.z' / n) - (Real.log h.w - Real.log h.w' / n) := by
    field_simp
    ring
  rw [abs_of_pos (mul_pos hA hB), he, show h.A * B * (C / B) = C * h.A by field_simp]
  exact abs_sub_le_iff.mpr ⟨by linarith [ht.2, hb.1], by linarith [hb.2, ht.1]⟩

def Multiples (P : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ H, 2 ≤ H → ∀ n : ℕ, 0 < n → |P H - P (n * H)| ≤ C / H

/-- Stretch each side in turn at a common mesh and then remove the mesh.
Intermediate rectangular pressures need no limits. -/
theorem multiples_of_rectangles {P : ℝ → ℝ} {C : ℝ}
    (h : ∀ H, 2 ≤ H → ∀ n : ℕ, 0 < n →
      ∃ u v w z : ℕ → ℝ, Tendsto u atTop (𝓝 (P H)) ∧
        Tendsto z atTop (𝓝 (P (n * H))) ∧
        ∀ᶠ i in atTop, Nonempty (Rectangle n H C (u i) (v i)) ∧
          Nonempty (Rectangle n H C (v i) (w i)) ∧ Nonempty (Rectangle n H C (w i) (z i))) :
    Multiples P (3 * C) := by
  intro H hH n hn
  obtain ⟨u,v,w,z,hu,hz,hrect⟩ := h H hH n hn
  have hp : 0 < H := by linarith
  apply le_of_tendsto (hu.sub hz).abs
  filter_upwards [hrect] with i hi
  obtain ⟨⟨a⟩,⟨b⟩,⟨c⟩⟩ := hi
  rw [mul_div_assoc]
  linarith [abs_sub_le (u i) (v i) (z i), abs_sub_le (v i) (w i) (z i),
    a.bound hn hp, b.bound hn hp, c.bound hn hp]

/-- The bulk pressure is obtained by taking integer sides to infinity. -/
def bulkLimit (P : ℝ → ℝ) := limUnder atTop (fun n : ℕ => P n)

theorem Multiples.integer_limit {P : ℝ → ℝ} {C : ℝ} (h : Multiples P C) :
    Tendsto (fun n : ℕ => P n) atTop (𝓝 (bulkLimit P)) := by
  have hc : CauchySeq (fun n : ℕ => P n) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨k,hk⟩ := eventually_atTop.1
      ((eventually_ge_atTop (2 : ℕ)).and (ht.eventually (gt_mem_nhds (half_pos hε))))
    refine ⟨k, fun i hi j hj => ?_⟩
    obtain ⟨hi',hu⟩ := hk i hi
    obtain ⟨hj',hv⟩ := hk j hj
    have ha := h i (by exact_mod_cast hi') j (by omega)
    have hb := h j (by exact_mod_cast hj') i (by omega)
    rw [mul_comm] at hb
    rw [Real.dist_eq]
    linarith [abs_sub_le (P i) (P (j*i)) (P j), abs_sub_comm (P (j*i)) (P j)]
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hc
  rwa [bulkLimit, hl.limUnder_eq]

/-- Extend the rate to arbitrary real sides using approximants ceil(n H)/n.
The upper rounding keeps even the endpoint H = 2 in the permitted range. -/
theorem Multiples.size {P : ℝ → ℝ} {C H : ℝ} (h : Multiples P C)
    (hH : 2 ≤ H) (hc : ContinuousAt P H) :
    |P H - bulkLimit P| ≤ C / H := by
  have hp : 0 < H := by linarith
  let a := fun n : ℕ => ⌈H * n⌉₊
  let b := fun n : ℕ => (a n : ℝ) / n
  have hb : Tendsto b atTop (𝓝 H) :=
    (tendsto_nat_ceil_mul_div_atTop hp.le).comp tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hp)
  apply le_of_tendsto_of_tendsto ((hc.tendsto.comp hb).sub (h.integer_limit.comp ha)).abs
    (tendsto_const_nhds.div hb hp.ne')
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by positivity
  have hbn : H ≤ b n := (le_div_iff₀ hn').mpr (Nat.le_ceil _)
  have he := h (b n) (hH.trans hbn) n hn
  rw [show (n : ℝ) * b n = a n by unfold b; field_simp] at he
  exact he

/-- The compact interval covers the test, the base and their ratio. -/
def ratios : Set ℝ := Icc (1/5) 5

theorem in_ratios {x : ℝ} (h : x ∈ Icc (1 : ℝ) 5) : x ∈ ratios :=
  ⟨by linarith [h.1], h.2⟩

theorem div_ratios {a p : ℝ} (ha : a ∈ Icc (1 : ℝ) 5) (hp : p ∈ Icc (1 : ℝ) 5) :
    a / p ∈ ratios := by
  have hpos : 0 < p := by linarith [hp.1]
  exact ⟨(le_div_iff₀ hpos).mpr (by linarith [ha.1,hp.2]),
    (div_le_iff₀ hpos).mpr (by linarith [ha.2,hp.1])⟩

/-- Finite-volume data. The scale identity at finite H comes from the
change of prescription. Its left side only compares two parameters. -/
structure Flat where
  P : ℝ → ℝ → ℝ
  S : ℝ → ℝ → ℝ
  C : ℝ
  nonneg : 0 ≤ C
  normalized : ∀ H : ℝ, 2 ≤ H → P H 1 = 0
  parameter : ∀ H : ℝ, 2 ≤ H → ContinuousOn (P H) ratios
  side : ∀ a ∈ ratios, ∀ H : ℝ, 2 ≤ H → ContinuousAt (fun t => P t a) H
  multiples : ∀ a ∈ ratios, Multiples (fun t => P t a) C
  scale : ∀ p ∈ Icc (1 : ℝ) 5, ∀ a ∈ Icc (1 : ℝ) 5, ∀ H : ℝ, 0 < H →
    P (H / p) a - P (H / p) p = p ^ 3 * (P H (a / p) - P H 1 + (S p a - S p p))

namespace Flat

variable (F : Flat)

def bulk (a : ℝ) := bulkLimit (fun H => F.P H a)

theorem size {a H : ℝ} (ha : a ∈ ratios) (hH : 2 ≤ H) :
    |F.P H a - F.bulk a| ≤ F.C / H :=
  (F.multiples a ha).size hH (F.side a ha H hH)

theorem uniform : TendstoUniformlyOn F.P F.bulk atTop ratios := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun H : ℝ => F.C / H) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop (2 : ℝ), ht.eventually (gt_mem_nhds hε)] with H hH he a ha
  rw [dist_comm, Real.dist_eq]
  exact (F.size ha hH).trans_lt he

theorem cont : ContinuousOn F.bulk ratios :=
  F.uniform.continuousOn ((eventually_ge_atTop (2 : ℝ)).mono F.parameter).frequently

theorem unit : F.bulk 1 = 0 := by
  have h := F.uniform.tendsto_at (in_ratios (show (1 : ℝ) ∈ Icc 1 5 by norm_num))
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
    (((eventually_ge_atTop (2 : ℝ)).mono F.normalized).mono fun _ he => he.symm))

/-- (fpres:scale) in the form that acts directly on physical volume. -/
theorem bulk_scale {a p : ℝ} (ha : a ∈ Icc (1 : ℝ) 5) (hp : p ∈ Icc (1 : ℝ) 5) :
    F.bulk a - F.bulk p =
      p ^ 3 * (F.bulk (a / p) - F.bulk 1 + (F.S p a - F.S p p)) := by
  have hp' : 0 < p := by linarith [hp.1]
  have ht : Tendsto (fun H : ℝ => H / p) atTop atTop := tendsto_id.atTop_div_const hp'
  have hl := ((F.uniform.tendsto_at (in_ratios ha)).comp ht).sub
    ((F.uniform.tendsto_at (in_ratios hp)).comp ht)
  have hr := (((F.uniform.tendsto_at (div_ratios ha hp)).sub
    (F.uniform.tendsto_at (in_ratios (show (1 : ℝ) ∈ Icc 1 5 by norm_num)))).add_const
      (F.S p a - F.S p p)).const_mul (p ^ 3)
  exact tendsto_nhds_unique (hl.congr' ((eventually_gt_atTop (0 : ℝ)).mono
    (fun H hH => F.scale p hp a ha H hH))) hr

end Flat

end Ordered.Collars
