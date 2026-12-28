-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltDyadicSites

/-! Differences of the rows of the torus and of the lattice. The summands lie below integrable functions of space, so that the limit of small mesh is an integral which depends on the side only. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology Classical
namespace Ordered.Profile.Built.Dyadic
open Thermal Rectangular
open Flat (X Z cell SiteBound major)

variable {ε : ℕ → ℝ}

/-! Two forms of dominated convergence for lattice sums. -/

theorem one_limit {f : ℕ → Z → ℝ} {φ : X → ℝ} {c : ℝ} (he : ∀ i, 0 < ε i)
    (hb : ∀ i z r, 0 < r → r ≤ ε i + ‖Flat.pos (ε i) z‖ → |f i z| ≤ c*major r)
    (hφ : ∀ᵐ v : X, Tendsto (fun i => f i (cell (ε i) v)) atTop (𝓝 (φ v))) :
    Tendsto (fun i => ε i^3 * ∑' z, f i z) atTop (𝓝 (∫ v, φ v)) := by
  have hm (i) : AEStronglyMeasurable (fun v => f i (cell (ε i) v)) (volume : Measure X) :=
    ((Measurable.of_discrete (f := f i)).comp (Flat.cell_measurable _)).aestronglyMeasurable
  have h0 : ∀ᵐ v : X, v ≠ 0 := by
    have h : volume ({0} : Set X) = 0 := measure_singleton 0
    exact measure_eq_zero_iff_ae_notMem.mp h
  have hB (i) : ∀ᵐ v : X, ‖f i (cell (ε i) v)‖ ≤ c*major ‖v‖ := by
    filter_upwards [h0] with v hv
    exact hb i _ _ (norm_pos_iff.mpr hv) (Flat.radius_le (Flat.cell_near (he i) v))
  have hi := Flat.major_integrable.const_mul c
  have hs (i) : ε i^3 * ∑' z, f i z = ∫ v, f i (cell (ε i) v) :=
    Flat.cell_sum (Flat.cell_measurable _) (Flat.cell_volume (he i)) (hi.mono' (hm i) (hB i))
  simp_rw [hs]
  exact tendsto_integral_of_dominated_convergence _ hm hi hB hφ

theorem two_limit {f : ℕ → Z × Z → ℝ} {φ M : X × X → ℝ} (he : ∀ i, 0 < ε i)
    (hM : Integrable M ((volume : Measure X).prod volume))
    (hb : ∀ i, ∀ᵐ p ∂((volume : Measure X).prod volume), |f i (cell (ε i) p.1,cell (ε i) p.2)| ≤ M p)
    (hφ : ∀ᵐ p ∂((volume : Measure X).prod volume),
      Tendsto (fun i => f i (cell (ε i) p.1,cell (ε i) p.2)) atTop (𝓝 (φ p))) :
    Tendsto (fun i => ε i^6 * ∑' z, f i z) atTop (𝓝 (∫ p, φ p ∂((volume : Measure X).prod volume))) := by
  have hc (i) : Measurable (fun p : X × X => (cell (ε i) p.1,cell (ε i) p.2)) :=
    ((Flat.cell_measurable _).comp measurable_fst).prodMk ((Flat.cell_measurable _).comp measurable_snd)
  have hm (i) : AEStronglyMeasurable (fun p : X × X => f i (cell (ε i) p.1,cell (ε i) p.2))
      ((volume : Measure X).prod volume) :=
    ((Measurable.of_discrete (f := f i)).comp (hc i)).aestronglyMeasurable
  have hs (i) : ε i^6 * ∑' z, f i z = ∫ p, f i (cell (ε i) p.1,cell (ε i) p.2)
      ∂((volume : Measure X).prod volume) :=
    Flat.cell_sum (hc i) (Flat.pair_volume (he i)) (hM.mono' (hm i) (hb i))
  simp_rw [hs]
  exact tendsto_integral_of_dominated_convergence _ hm hM hb hφ

/-! Points at which all limits exist. -/

def Good (H : ℝ) (v : X) : Prop := Regular H v ∧ ∀ n : Z, v ≠ fun d => n d*H

theorem Good.ne_zero {H : ℝ} {v : X} (h : Good H v) : v ≠ 0 := by
  have := h.2 0
  intro h0
  exact this (by rw [h0]; funext d; simp)

theorem good_ae (H : ℝ) : ∀ᵐ v : X, Good H v := by
  refine regular_ae.and (ae_all_iff.mpr fun n => ?_)
  have h : volume ({fun d => n d*H} : Set X) = 0 := measure_singleton _
  exact measure_eq_zero_iff_ae_notMem.mp h

theorem good_pair (H : ℝ) : ∀ᵐ p ∂((volume : Measure X).prod volume),
    Good H p.1 ∧ Good H p.2 ∧ Good H (p.2-p.1) := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure X)) (ν := (volume : Measure X))).ae (good_ae H)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure X)) (ν := (volume : Measure X))).ae (good_ae H)
  have h3 := ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure X)) (ν := (volume : Measure X))).comp
    (measurePreserving_prod_neg_add (volume : Measure X) (volume : Measure X)).quasiMeasurePreserving).ae (good_ae H)
  filter_upwards [h1,h2,h3] with p a b c
  refine ⟨a,b,?_⟩
  simpa only [Function.comp_apply,neg_add_eq_sub] using c

def perPoint {H : ℝ} (hH : 1 ≤ H) (v : X) : ℝ :=
  if h : Regular H v then (per_limit hH h).choose else 0
def innerPoint {H : ℝ} (hH : 1 ≤ H) (v : X) : ℝ :=
  if h : Regular H v then (inner_limit hH h).choose else 0

section Points
variable {H : ℝ} (hH : 1 ≤ H) {N : ℕ → ℕ} [∀ i, NeZero (N i)] (h : Refining H N ε)
include h

theorem per_point {v : X} (hv : Good H v) {z : ℕ → Z}
    (hz : Tendsto (fun i => Flat.pos (ε i) (z i)) atTop (𝓝 v)) :
    Tendsto (fun i => per (N i) (ε i) (z i)) atTop (𝓝 (perPoint hH v)) := by
  rw [perPoint,dif_pos hv.1]
  exact (per_limit hH hv.1).choose_spec h hz hv.2

theorem inner_point {v : X} (hv : Good H v) {z : ℕ → Z}
    (hz : Tendsto (fun i => Flat.pos (ε i) (z i)) atTop (𝓝 v)) :
    Tendsto (fun i => inner (N i) (ε i) (z i)) atTop (𝓝 (innerPoint hH v)) := by
  rw [innerPoint,dif_pos hv.1]
  exact (inner_limit hH hv.1).choose_spec h hz hv.2

omit [∀ i, NeZero (N i)] in
theorem lat_point {v : X} (hv : Good H v) {z : ℕ → Z}
    (hz : Tendsto (fun i => Flat.pos (ε i) (z i)) atTop (𝓝 v)) :
    Tendsto (fun i => lat (ε i) (z i)) atTop (𝓝 (Flat.field 1 v)) :=
  Flat.kernel_limit (q := fun _ => 1) (Eventually.of_forall fun i => (h.sides i).2.1) h.limit
    one_pos tendsto_const_nhds hz hv.ne_zero

omit [∀ i, NeZero (N i)] in
theorem cell_point (v : X) : Tendsto (fun i => Flat.pos (ε i) (cell (ε i) v)) atTop (𝓝 v) :=
  Flat.near_limit h.limit (Eventually.of_forall fun i => Flat.cell_near (h.sides i).2.1 v)

omit [∀ i, NeZero (N i)] in
theorem pair_point (v w : X) :
    Tendsto (fun i => Flat.pos (ε i) (cell (ε i) w - cell (ε i) v)) atTop (𝓝 (w-v)) :=
  Flat.near_limit h.limit (Eventually.of_forall fun i => Flat.pair_near (h.sides i).2.1 v w)

include hH in
theorem corner_point : Tendsto (fun i => gap (ε i) (0 : Cell (N i) (N i) (N i))) atTop
    (𝓝 (gapLimit H 0)) := by
  have hz : Tendsto (fun i => Flat.pos (ε i) (0 : Z)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun i => by funext d; simp [Flat.pos]
  have hc := (central_limit hH (v := 0) (fun d => by simp; linarith) h hz).2
  exact hc.congr fun i => by congr 1; simp [cls]

end Points

/-! The cube and the fourth row. -/

theorem cube_bound {C R e m d r : ℝ} (h : SiteBound C R e m d) (hr : 0 < r) (hR : r ≤ R) :
    |e^3-m^3| ≤ 3*C^3*major r := by
  have hR0 := hr.trans_le hR
  have hC := h.nonneg
  have he := h.e0
  have hm := h.m0
  have key : |e^3-m^3| ≤ 3*C^3*major R := by
    rcases le_or_gt R 1 with h1 | h1
    · obtain ⟨-,-,a2,-⟩ := Flat.major_small hR0 h1
      have b1 := SiteBound.square_near he hR0 h.e1
      have b2 := SiteBound.square_near hm hR0 h.m1
      have b3 : e*m ≤ C^2*(R^2)⁻¹ := by nlinarith [sq_nonneg (e-m)]
      have e1 : e^3-m^3 = (e-m)*(e^2+e*m+m^2) := by ring
      rw [e1,abs_mul,abs_of_nonneg (by positivity : 0 ≤ e^2+e*m+m^2)]
      calc
        _ ≤ C*(3*(C^2*(R^2)⁻¹)) := mul_le_mul h.gap (by linarith) (by positivity) hC
        _ = 3*C^3*(R^2)⁻¹ := by ring
        _ ≤ _ := by gcongr
    · obtain ⟨a1,a2⟩ := SiteBound.far he hC h1 h.e2
      obtain ⟨b1,b2⟩ := SiteBound.far hm hC h1 h.m2
      rw [Flat.major_large h1]
      have hP : 0 ≤ C^3*(R^4)⁻¹ := by positivity
      have c1 : e^3 ≤ C^3*(R^4)⁻¹ := by
        calc
          _ = e^2*e := by ring
          _ ≤ C^2*(R^4)⁻¹*C := by gcongr
          _ = _ := by ring
      have c2 : m^3 ≤ C^3*(R^4)⁻¹ := by
        calc
          _ = m^2*m := by ring
          _ ≤ C^2*(R^4)⁻¹*C := by gcongr
          _ = _ := by ring
      have c3 : 0 ≤ e^3 := by positivity
      have c4 : 0 ≤ m^3 := by positivity
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact key.trans (mul_le_mul_of_nonneg_left (Flat.major_anti hr hR) (by positivity))

theorem lat_summable {e : ℝ} (he : 0 < e) (n : ℕ) : Summable fun z => lat e z^(n+1) := by
  have hs := Flat.kernel_summable one_pos he
  have h0 := Flat.kernel_nonneg 1 he
  refine .of_nonneg_of_le (fun z => pow_nonneg (h0 z) _) (fun z => ?_)
    (hs.mul_left ((∑' z, lat e z)^n))
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 z) (hs.le_tsum z fun _ _ => h0 _) n) (h0 z)

theorem rows_limit {H : ℝ} (hH : 1 ≤ H) : ∃ c₃ c₄ : ℝ, ∀ {N : ℕ → ℕ} [∀ i, NeZero (N i)] {ε : ℕ → ℝ},
    Refining H N ε →
    Tendsto (fun i => ε i^3 * ∑ x : Cell (N i) (N i) (N i), periodic (ε i) x^3 -
      ε i^3 * ∑' z, lat (ε i) z^3) atTop (𝓝 c₃) ∧
    Tendsto (fun i => ε i^3 * ∑ x : Cell (N i) (N i) (N i), periodic (ε i) x^4 -
      ε i^3 * ∑' z, lat (ε i) z^4 - 4*gap (ε i) (0 : Cell (N i) (N i) (N i)) *
        (ε i^3 * ∑' z, lat (ε i) z^3)) atTop (𝓝 c₄) := by
  obtain ⟨C,hC⟩ := site_bound hH
  refine ⟨∫ v, (innerPoint hH v^3 - Flat.field 1 v^3),
    ∫ v, (innerPoint hH v^4 - Flat.field 1 v^4 - 4*gapLimit H 0*Flat.field 1 v^3),
    fun {N} _ {ε} h => ?_⟩
  have he := fun i => (h.sides i).2.1
  have hS (i) := hC (N i) (ε i) (h.sides i)
  have s3 (i) := box_sum (N := N i) (fun x => x^3) (by norm_num) (ε i)
  have s4 (i) := box_sum (N := N i) (fun x => x^4) (by norm_num) (ε i)
  have l3 (i) : Summable fun z => lat (ε i) z^3 := lat_summable (he i) 2
  have l4 (i) : Summable fun z => lat (ε i) z^4 := lat_summable (he i) 3
  constructor
  · have ht := one_limit (ε := ε) (c := 3*C^3) (f := fun i z => inner (N i) (ε i) z^3 - lat (ε i) z^3)
      (φ := fun v => innerPoint hH v^3 - Flat.field 1 v^3) he
      (fun i z r hr hR => cube_bound (hS i z).1 hr hR) (by
        filter_upwards [good_ae H] with v hv
        exact ((inner_point hH h hv (cell_point h v)).pow 3).sub ((lat_point h hv (cell_point h v)).pow 3))
    refine ht.congr fun i => ?_
    rw [(s3 i).summable.tsum_sub (l3 i),(s3 i).tsum_eq,mul_sub]
  · have ht := one_limit (ε := ε) (c := 15*C^4) (f := fun i z => inner (N i) (ε i) z^4 - lat (ε i) z^4 -
        4*gap (ε i) (0 : Cell (N i) (N i) (N i))*lat (ε i) z^3)
      (φ := fun v => innerPoint hH v^4 - Flat.field 1 v^4 - 4*gapLimit H 0*Flat.field 1 v^3) he
      (fun i z r hr hR => (hS i z).1.fourth hr hR) (by
        filter_upwards [good_ae H] with v hv
        have hl := lat_point h hv (cell_point h v)
        exact (((inner_point hH h hv (cell_point h v)).pow 4).sub (hl.pow 4)).sub
          (((corner_point hH h).const_mul 4).mul (hl.pow 3)))
    refine ht.congr fun i => ?_
    rw [((s4 i).summable.sub (l4 i)).tsum_sub ((l3 i).mul_left _),(s4 i).summable.tsum_sub (l4 i),
      (s4 i).tsum_eq,tsum_mul_left]
    ring

/-! The triangle row. -/

def shiftMajor (a : X) (p : X × X) : ℝ := major ‖p.1‖ * major ‖p.2 - p.1 + a‖ +
  major ‖p.1‖ * major ‖p.2‖ + major ‖p.2 - p.1 + a‖ * major ‖p.2‖

theorem shift_nonneg (a : X) (p : X × X) : 0 ≤ shiftMajor a p := by
  have h (v : X) := Flat.major_nonneg (norm_nonneg v)
  unfold shiftMajor
  have := h p.1; have := h p.2; have := h (p.2-p.1+a)
  positivity

theorem shift_integrable (a : X) : Integrable (shiftMajor a) ((volume : Measure X).prod volume) := by
  have h := Flat.major_integrable
  have h1 : Integrable (fun p : X × X => major ‖p.1‖ * major ‖p.2‖) (volume.prod volume) := h.mul_prod h
  have ha : Integrable (fun x : X => major ‖x + a‖) := h.comp_add_right a
  have hb : Integrable (fun x : X => major ‖-x + a‖) := ha.comp_neg
  have h2 : Integrable (fun p : X × X => major ‖p.2‖ * major ‖p.1 - p.2 + a‖) (volume.prod volume) := by
    simpa using h.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) ha
  have h3 : Integrable (fun p : X × X => major ‖p.1‖ * major ‖p.2 - p.1 + a‖) (volume.prod volume) :=
    h2.swap
  have h4 : Integrable (fun p : X × X => major ‖p.2‖ * major ‖-(p.1 - p.2) + a‖) (volume.prod volume) := by
    simpa using h.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hb
  have h5 : Integrable (fun p : X × X => major ‖p.2 - p.1 + a‖ * major ‖p.2‖) (volume.prod volume) :=
    h4.congr (ae_of_all _ fun p => by simp only [neg_sub]; rw [mul_comm])
  exact (h3.add h1).add h5

def neighbours : Finset Z := Fintype.piFinset fun _ => Finset.Icc (-1) 1

def boxMajor (H : ℝ) (p : X × X) : ℝ := ∑ n ∈ neighbours, shiftMajor (fun d => n d*H) p

theorem zero_mem : (0:Z) ∈ neighbours := by simp [neighbours]

theorem shift_le (H : ℝ) (p : X × X) {n : Z} (hn : n ∈ neighbours) :
    shiftMajor (fun d => n d*H) p ≤ boxMajor H p :=
  Finset.single_le_sum (f := fun n : Z => shiftMajor (fun d => n d*H) p)
    (fun _ _ => shift_nonneg _ _) hn

theorem shift_zero (H : ℝ) (p : X × X) : shiftMajor (fun d => (0:Z) d*H) p = shiftMajor 0 p := by
  congr 1; funext d; simp

/-- Bring a difference of two central sites back to the box. -/
theorem return_central {N : ℕ} {z y : Z} (hz : Central N z) (hy : Central N y) :
    ∃ n ∈ neighbours, Central N (fun d => (y-z) d + n d*N) := by
  have h (d : Fin 3) : ∃ k ∈ Finset.Icc (-1:ℤ) 1, -(N:ℤ) < ((y-z) d + k*N)*2 ∧ ((y-z) d + k*N)*2 ≤ N := by
    obtain ⟨a,b⟩ := hz d
    obtain ⟨a',b'⟩ := hy d
    simp only [Pi.sub_apply,Finset.mem_Icc]
    by_cases h1 : (N:ℤ) < (y d - z d)*2
    · exact ⟨-1,by norm_num,by omega,by omega⟩
    · by_cases h2 : (y d - z d)*2 ≤ -N
      · exact ⟨1,by norm_num,by omega,by omega⟩
      · exact ⟨0,by norm_num,by omega,by omega⟩
  choose n hn hc using h
  exact ⟨n,Fintype.mem_piFinset.mpr hn,hc⟩

def tri (N : ℕ) [NeZero N] (e : ℝ) (p : Z × Z) : ℝ := lat e p.1^2*lat e (p.2-p.1)^2*lat e p.2^2 -
  inner N e p.1^2*per N e (p.2-p.1)^2*inner N e p.2^2

theorem tri_bound {H C : ℝ} {N : ℕ} [NeZero N] {e : ℝ} (hs : side H N e)
    (hC : ∀ z : Z, SiteBound C (e + ‖Flat.pos e z‖) (inner N e z) (lat e z) (gap e (0 : Cell N N N)) ∧
      SiteBound C (e + ‖Flat.pos e z‖) (inner N e z) (inner N e z) 0 ∧
      (H/4 ≤ e + ‖Flat.pos e z‖ → SiteBound C (e + ‖Flat.pos e z‖) 0 (inner N e z) 0))
    {p : X × X} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) (h3 : ∀ n : Z, p.2-p.1 ≠ fun d => n d*H) :
    |tri N e (cell e p.1,cell e p.2)| ≤ 6*(2*C^2)^3*boxMajor H p := by
  have he := hs.2.1
  let z := cell e p.1
  let y := cell e p.2
  have r1 : ‖p.1‖ ≤ e + ‖Flat.pos e z‖ := Flat.radius_le (Flat.cell_near he p.1)
  have r2 : ‖p.2‖ ≤ e + ‖Flat.pos e y‖ := Flat.radius_le (Flat.cell_near he p.2)
  have r3 : ‖p.2-p.1‖ ≤ e + ‖Flat.pos e (y-z)‖ := Flat.radius_le (Flat.pair_near he p.1 p.2)
  have p1 := norm_pos_iff.mpr h1
  have p2 := norm_pos_iff.mpr h2
  have p3 : 0 < ‖p.2-p.1‖ := norm_pos_iff.mpr fun h0 => h3 0 (by rw [h0]; funext d; simp)
  have hK : 0 ≤ (2*C^2)^3 := by positivity
  have hM0 : shiftMajor 0 p ≤ boxMajor H p := by
    rw [← shift_zero H]; exact shift_le H p zero_mem
  have hB : 0 ≤ boxMajor H p := (shift_nonneg 0 p).trans hM0
  have t := Flat.triangle_bound (hC z).1 (hC (y-z)).1 (hC y).1 p1 p3 p2 r1 r3 r2
  have hq : major ‖p.1‖ * major ‖p.2-p.1‖ + major ‖p.1‖ * major ‖p.2‖ + major ‖p.2-p.1‖ * major ‖p.2‖ =
      shiftMajor 0 p := by simp [shiftMajor]
  rw [hq] at t
  have t' := t.trans (mul_le_mul_of_nonneg_left hM0 (by positivity : 0 ≤ 3*(2*C^2)^3))
  change |lat e z^2*lat e (y-z)^2*lat e y^2 - inner N e z^2*per N e (y-z)^2*inner N e y^2| ≤ _
  by_cases hw : Central N (y-z)
  · have hi : inner N e (y-z) = per N e (y-z) := ite_eq_left hw
    rw [hi] at t'
    refine t'.trans ?_
    have : 0 ≤ (2*C^2)^3*boxMajor H p := mul_nonneg hK hB
    linarith
  · have hi : inner N e (y-z) = 0 := ite_eq_right hw
    rw [hi] at t'
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul,sub_zero] at t'
    have hP : |inner N e z^2*per N e (y-z)^2*inner N e y^2| ≤ 3*(2*C^2)^3*boxMajor H p := by
      have hR : 0 ≤ 3*(2*C^2)^3*boxMajor H p := by positivity
      by_cases hz : Central N z
      swap
      · rw [show inner N e z = 0 from ite_eq_right hz]; simpa using hR
      by_cases hy : Central N y
      swap
      · rw [show inner N e y = 0 from ite_eq_right hy]; simpa using hR
      obtain ⟨n,hn,hc⟩ := return_central hz hy
      let w : Z := fun d => (y-z) d + n d*N
      have hpw : per N e (y-z) = inner N e w := by
        rw [inner_central hc,← per_central hc,per_shift]
      have r4 : ‖p.2-p.1 + fun d => n d*H‖ ≤ e + ‖Flat.pos e w‖ := by
        refine Flat.radius_le ?_
        have hd : (p.2-p.1 + fun d => (n d:ℝ)*H) - Flat.pos e w = (p.2-p.1) - Flat.pos e (y-z) := by
          funext d
          change p.2 d - p.1 d + (n d:ℝ)*H - Flat.pos e (fun d => (y-z) d + n d*N) d =
            p.2 d - p.1 d - Flat.pos e (y-z) d
          rw [pos_shift,hs.2.2]; ring
        rw [hd]
        exact Flat.pair_near he p.1 p.2
      have p4 : 0 < ‖p.2-p.1 + fun d => (n d:ℝ)*H‖ := norm_pos_iff.mpr fun h0 => h3 (-n) (by
        funext d
        have := congrFun h0 d
        simp only [Pi.add_apply,Pi.zero_apply] at this
        simp only [Pi.neg_apply]; push_cast; linarith)
      have hf : H/4 ≤ e + ‖Flat.pos e z‖ ∨ H/4 ≤ e + ‖Flat.pos e y‖ := by
        have a1 := outer_norm he hw
        rw [hs.2.2] at a1
        have a2 : Flat.pos e (y-z) = Flat.pos e y - Flat.pos e z := by
          funext d
          change ((y d - z d : ℤ):ℝ)*e = (y d:ℝ)*e - (z d:ℝ)*e
          push_cast; ring
        have a3 := norm_sub_le (Flat.pos e y) (Flat.pos e z)
        rw [← a2] at a3
        by_contra! hn
        linarith [hn.1,hn.2]
      rw [hpw]
      have hs' : shiftMajor (fun d => (n d:ℝ)*H) p ≤ boxMajor H p := shift_le H p hn
      have fin {x : ℝ} (hx : |x| ≤ 3*(2*C^2)^3*shiftMajor (fun d => (n d:ℝ)*H) p) :
          |x| ≤ 3*(2*C^2)^3*boxMajor H p :=
        hx.trans (mul_le_mul_of_nonneg_left hs' (by positivity))
      apply fin
      rcases hf with hf | hf
      · have := Flat.triangle_bound ((hC z).2.2 hf) (hC w).2.1 (hC y).2.1 p1 p4 p2 r1 r4 r2
        simpa [shiftMajor] using this
      · have := Flat.triangle_bound (hC z).2.1 (hC w).2.1 ((hC y).2.2 hf) p1 p4 p2 r1 r4 r2
        simpa [shiftMajor] using this
    refine (abs_sub _ _).trans ((add_le_add t' hP).trans_eq ?_)
    ring

theorem tri_sum {N : ℕ} [NeZero N] {e : ℝ} (he : 0 < e) : ∑' p, tri N e p =
    (∑' z, ∑' y, lat e z^2*lat e (y-z)^2*lat e y^2) -
      ∑ x : Cell N N N, ∑ y : Cell N N N, periodic e x^2*periodic e (y-x)^2*periodic e y^2 := by
  have h0 := Flat.kernel_nonneg 1 he
  have hs := Flat.kernel_summable one_pos he
  have hq := lat_summable he 1
  let M := ∑' z, lat e z
  have hM (z) : lat e z ≤ M := hs.le_tsum z fun _ _ => h0 _
  have h1 : Summable fun p : Z × Z => lat e p.1^2*lat e (p.2-p.1)^2*lat e p.2^2 := by
    refine .of_nonneg_of_le (fun p => ?_) (fun p => ?_)
      ((hq.mul_of_nonneg hq (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)).mul_left (M^2))
    · positivity
    · have := pow_le_pow_left₀ (h0 (p.2-p.1)) (hM (p.2-p.1)) 2
      calc
        _ = lat e (p.2-p.1)^2*(lat e p.1^2*lat e p.2^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  let R (x : Cell N N N × Cell N N N) : Z × Z := (rep x.1,rep x.2)
  have hR : Function.Injective R := fun x y h => by
    have a := congrArg (fun q => cls N q.1) h
    have b := congrArg (fun q => cls N q.2) h
    simp only [R,cls_rep] at a b
    exact Prod.ext a b
  have h2 : HasSum (fun p : Z × Z => inner N e p.1^2*per N e (p.2-p.1)^2*inner N e p.2^2)
      (∑ x : Cell N N N × Cell N N N, periodic e x.1^2*periodic e (x.2-x.1)^2*periodic e x.2^2) := by
    refine (hR.hasSum_iff ?_).mp ?_
    · intro p hp
      by_cases a : Central N p.1
      · have b : ¬ Central N p.2 := fun b => hp ⟨(cls N p.1,cls N p.2),Prod.ext (rep_cls a) (rep_cls b)⟩
        rw [show inner N e p.2 = 0 from ite_eq_right b]; ring
      · rw [show inner N e p.1 = 0 from ite_eq_right a]; ring
    · refine (hasSum_fintype _).congr_fun fun x => ?_
      have hd : cls N (rep x.2 - rep x.1) = x.2 - x.1 := by simp [cls,rep]; rfl
      simp only [Function.comp_apply,R,inner,rep_central,ite_true,per,cls_rep,hd]
  unfold tri
  rw [h1.tsum_sub h2.summable,h2.tsum_eq,h1.tsum_prod,Fintype.sum_prod_type]

theorem triangle_limit {H : ℝ} (hH : 1 ≤ H) : ∃ t : ℝ, ∀ {N : ℕ → ℕ} [∀ i, NeZero (N i)] {ε : ℕ → ℝ},
    Refining H N ε →
    Tendsto (fun i => ε i^6 * (∑' z, ∑' y, lat (ε i) z^2*lat (ε i) (y-z)^2*lat (ε i) y^2) -
      ε i^6 * ∑ x : Cell (N i) (N i) (N i), ∑ y : Cell (N i) (N i) (N i),
        periodic (ε i) x^2*periodic (ε i) (y-x)^2*periodic (ε i) y^2) atTop (𝓝 t) := by
  obtain ⟨C,hC⟩ := site_bound hH
  let φ (p : X × X) := Flat.field 1 p.1^2*Flat.field 1 (p.2-p.1)^2*Flat.field 1 p.2^2 -
    innerPoint hH p.1^2*perPoint hH (p.2-p.1)^2*innerPoint hH p.2^2
  refine ⟨∫ p, φ p ∂((volume : Measure X).prod volume),fun {N} _ {ε} h => ?_⟩
  have he := fun i => (h.sides i).2.1
  have hM : Integrable (fun p => 6*(2*C^2)^3*boxMajor H p) ((volume : Measure X).prod volume) :=
    (integrable_finsetSum _ fun n _ => shift_integrable _).const_mul _
  have ht := two_limit (ε := ε) (f := fun i => tri (N i) (ε i)) (φ := φ) he hM (fun i => by
      filter_upwards [good_pair H] with p hp
      exact tri_bound (h.sides i) (hC (N i) (ε i) (h.sides i)) hp.1.ne_zero hp.2.1.ne_zero hp.2.2.2)
    (by
      filter_upwards [good_pair H] with p hp
      have a := cell_point h p.1
      have b := cell_point h p.2
      have c := pair_point h p.1 p.2
      exact ((((lat_point h hp.1 a).pow 2).mul ((lat_point h hp.2.2 c).pow 2)).mul
        ((lat_point h hp.2.1 b).pow 2)).sub ((((inner_point hH h hp.1 a).pow 2).mul
          ((per_point hH h hp.2.2 c).pow 2)).mul ((inner_point hH h hp.2.1 b).pow 2)))
  refine ht.congr fun i => ?_
  rw [tri_sum (he i),mul_sub]

end Ordered.Profile.Built.Dyadic
end
