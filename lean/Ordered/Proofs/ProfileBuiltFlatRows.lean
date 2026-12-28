-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlatRowsLimit

/-! The fourth row and the triangle row of the infinite cubic lattice have continuum limits when the mass changes from 1/p to one, and the limits are continuous in p. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built.Flat

def fourthTerm (q ε : ℝ) (z : Z) : ℝ :=
  kernel 1 ε z^4 - kernel q ε z^4 - 4*delta q ε 0*kernel q ε z^3

def fourthSum (ε q : ℝ) : ℝ := ε^3 * ∑' z, fourthTerm q ε z

def fourthLimit (q : ℝ) : ℝ := ∫ x : X, (field 1 x^4 - field q x^4 - 4*corner q*field q x^3)

def triTerm (q ε : ℝ) (p : Z × Z) : ℝ :=
  kernel q ε p.1^2*kernel q ε (p.2-p.1)^2*kernel q ε p.2^2 -
    kernel 1 ε p.1^2*kernel 1 ε (p.2-p.1)^2*kernel 1 ε p.2^2

def triSum (ε q : ℝ) : ℝ := ε^6 * ∑' p : Z × Z, triTerm q ε p

def triLimit (q : ℝ) : ℝ := ∫ p : X × X, (field q p.1^2*field q (p.2-p.1)^2*field q p.2^2 -
    field 1 p.1^2*field 1 (p.2-p.1)^2*field 1 p.2^2) ∂(volume : Measure X).prod volume

theorem ae_nonzero : ∀ᵐ x : X, x ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton _)

theorem ae_pair : ∀ᵐ p : X × X ∂(volume : Measure X).prod volume, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 - p.1 ≠ 0 := by
  have h1 := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure X)) (ν := (volume : Measure X))
    |>.ae ae_nonzero
  have h2 := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure X)) (ν := (volume : Measure X))
    |>.ae ae_nonzero
  have h3 := (quasiMeasurePreserving_sub_of_right_invariant (volume : Measure X) (volume : Measure X)).ae
    ae_nonzero
  filter_upwards [h1,h2,h3] with p a b c
  exact ⟨a,b,fun h => c (by rw [← neg_sub,h,neg_zero])⟩

theorem fourth_bound {C q ε : ℝ} (he : 0 < ε)
    (h : ∀ z : Z, SiteBound C (ε + ‖pos ε z‖) (kernel 1 ε z) (kernel q ε z) (delta q ε 0)) :
    ∀ᵐ x : X, ‖fourthTerm q ε (cell ε x)‖ ≤ 15*C^4*major ‖x‖ := by
  filter_upwards [ae_nonzero] with x hx
  exact (h (cell ε x)).fourth (norm_pos_iff.mpr hx) (radius_le (cell_near he x))

theorem tri_bound {C q ε : ℝ} (he : 0 < ε)
    (h : ∀ z : Z, SiteBound C (ε + ‖pos ε z‖) (kernel 1 ε z) (kernel q ε z) (delta q ε 0)) :
    ∀ᵐ p : X × X ∂(volume : Measure X).prod volume,
      ‖triTerm q ε (cell ε p.1,cell ε p.2)‖ ≤ 3*(2*C^2)^3*pairMajor p := by
  filter_upwards [ae_pair] with p hp
  exact triangle_bound (h _) (h _) (h _) (norm_pos_iff.mpr hp.1) (norm_pos_iff.mpr hp.2.2)
    (norm_pos_iff.mpr hp.2.1) (radius_le (cell_near he p.1)) (radius_le (pair_near he p.1 p.2))
    (radius_le (cell_near he p.2))

theorem fourth_measurable (q ε : ℝ) : Measurable fun x : X => fourthTerm q ε (cell ε x) :=
  (Measurable.of_discrete (f := fourthTerm q ε)).comp (cell_measurable ε)

theorem pair_measurable (ε : ℝ) : Measurable fun p : X × X => (cell ε p.1,cell ε p.2) :=
  ((cell_measurable ε).comp measurable_fst).prodMk ((cell_measurable ε).comp measurable_snd)

theorem tri_measurable (q ε : ℝ) : Measurable fun p : X × X => triTerm q ε (cell ε p.1,cell ε p.2) :=
  (Measurable.of_discrete (f := triTerm q ε)).comp (pair_measurable ε)

section Joint
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ε q : ι → ℝ} {q₀ : ℝ}
    (he : ∀ᶠ i in l, 0 < ε i) (h0 : Tendsto ε l (𝓝 0)) (hq₀ : 0 < q₀) (hq : Tendsto q l (𝓝 q₀))

omit [l.IsCountablyGenerated] in
include he hq₀ hq in
theorem site_eventually : ∃ C : ℝ, ∀ᶠ i in l, 0 < ε i ∧ ∀ z : Z,
    SiteBound C (ε i + ‖pos (ε i) z‖) (kernel 1 (ε i) z) (kernel (q i) (ε i) z) (delta (q i) (ε i) 0) := by
  obtain ⟨C,hC⟩ := site_exists (κ := min (q₀/2) 1) (K := |1-q₀|+1) (lt_min (half_pos hq₀) one_pos)
    (min_le_right _ _)
  refine ⟨C,?_⟩
  have h1 : Tendsto (fun i => |1-q i|) l (𝓝 |1-q₀|) := (hq.const_sub 1).abs
  filter_upwards [he,hq.eventually (lt_mem_nhds (half_lt_self hq₀)),
    h1.eventually (gt_mem_nhds (lt_add_one _))] with i hi h2 h3
  exact ⟨hi,hC _ _ ((min_le_left _ _).trans h2.le) h3.le hi⟩

include he h0 hq₀ hq in
theorem fourth_joint : Tendsto (fun i => fourthSum (ε i) (q i)) l (𝓝 (fourthLimit q₀)) := by
  obtain ⟨C,hC⟩ := site_eventually he hq₀ hq
  have hM : Integrable (fun x : X => 15*C^4*major ‖x‖) := major_integrable.const_mul _
  have h : Tendsto (fun i => ∫ x : X, fourthTerm (q i) (ε i) (cell (ε i) x)) l
      (𝓝 (fourthLimit q₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun i => (fourth_measurable _ _).aestronglyMeasurable)
      (hC.mono fun i hi => fourth_bound hi.1 hi.2) hM ?_
    filter_upwards [ae_nonzero] with x hx
    have hz := near_limit h0 (he.mono fun i hi => cell_near hi x)
    have h1 := kernel_limit he h0 one_pos tendsto_const_nhds hz hx
    have h2 := kernel_limit he h0 hq₀ hq hz hx
    exact ((h1.pow 4).sub (h2.pow 4)).sub (((corner_limit he h0 hq₀ hq).const_mul 4).mul (h2.pow 3))
  refine h.congr' (hC.mono fun i hi => ?_)
  exact (cell_sum (cell_measurable _) (cell_volume hi.1)
    (hM.mono' (fourth_measurable _ _).aestronglyMeasurable (fourth_bound hi.1 hi.2))).symm

include he h0 hq₀ hq in
theorem tri_joint : Tendsto (fun i => triSum (ε i) (q i)) l (𝓝 (triLimit q₀)) := by
  obtain ⟨C,hC⟩ := site_eventually he hq₀ hq
  have hM : Integrable (fun p : X × X => 3*(2*C^2)^3*pairMajor p) (volume.prod volume) :=
    pair_integrable.const_mul _
  have h : Tendsto (fun i => ∫ p : X × X, triTerm (q i) (ε i) (cell (ε i) p.1,cell (ε i) p.2)
      ∂(volume : Measure X).prod volume) l (𝓝 (triLimit q₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun i => (tri_measurable _ _).aestronglyMeasurable)
      (hC.mono fun i hi => tri_bound hi.1 hi.2) hM ?_
    filter_upwards [ae_pair] with p hp
    have z1 := near_limit h0 (he.mono fun i hi => cell_near hi p.1)
    have z2 := near_limit h0 (he.mono fun i hi => cell_near hi p.2)
    have z3 := near_limit h0 (he.mono fun i hi => pair_near hi p.1 p.2)
    have e1 := kernel_limit he h0 one_pos tendsto_const_nhds z1 hp.1
    have e2 := kernel_limit he h0 one_pos tendsto_const_nhds z2 hp.2.1
    have e3 := kernel_limit he h0 one_pos tendsto_const_nhds z3 hp.2.2
    have m1 := kernel_limit he h0 hq₀ hq z1 hp.1
    have m2 := kernel_limit he h0 hq₀ hq z2 hp.2.1
    have m3 := kernel_limit he h0 hq₀ hq z3 hp.2.2
    exact (((m1.pow 2).mul (m3.pow 2)).mul (m2.pow 2)).sub (((e1.pow 2).mul (e3.pow 2)).mul (e2.pow 2))
  refine h.congr' (hC.mono fun i hi => ?_)
  exact (cell_sum (pair_measurable _) (pair_volume hi.1)
    (hM.mono' (tri_measurable _ _).aestronglyMeasurable (tri_bound hi.1 hi.2))).symm

end Joint

/-! The rows of the statement. -/

variable {q ε : ℝ}

theorem kernel_le_sum (hq : 0 < q) (he : 0 < ε) (z : Z) : kernel q ε z ≤ ∑' y, kernel q ε y :=
  (kernel_summable hq he).le_tsum z fun y _ => kernel_nonneg q he y

theorem power_summable (hq : 0 < q) (he : 0 < ε) (n : ℕ) : Summable fun z => kernel q ε z^(n+1) := by
  refine .of_nonneg_of_le (fun z => pow_nonneg (kernel_nonneg q he z) _) (fun z => ?_)
    ((kernel_summable hq he).mul_left ((∑' y, kernel q ε y)^n))
  have h := kernel_nonneg q he z
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h (kernel_le_sum hq he z) n) h

theorem tri_summable (hq : 0 < q) (he : 0 < ε) :
    Summable fun p : Z × Z => kernel q ε p.1^2*kernel q ε (p.2-p.1)^2*kernel q ε p.2^2 := by
  have h2 := power_summable hq he 1
  have h := (h2.mul_of_nonneg h2 (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)).mul_left
    ((∑' y, kernel q ε y)^2)
  refine .of_nonneg_of_le (fun p => by positivity) (fun p => ?_) h
  have h3 : kernel q ε (p.2-p.1)^2 ≤ (∑' y, kernel q ε y)^2 :=
    pow_le_pow_left₀ (kernel_nonneg q he _) (kernel_le_sum hq he _) 2
  calc
    _ = kernel q ε (p.2-p.1)^2*(kernel q ε p.1^2*kernel q ε p.2^2) := by ring
    _ ≤ (∑' y, kernel q ε y)^2*(kernel q ε p.1^2*kernel q ε p.2^2) := by gcongr

theorem fourth_rows (hq : 0 < q) (he : 0 < ε) :
    (rowsOf ε (kernel 1 ε)).h - (rowsOf ε (kernel q ε)).h -
      4*((rowsOf ε (kernel 1 ε)).γ - (rowsOf ε (kernel q ε)).γ)*(rowsOf ε (kernel q ε)).j =
      fourthSum ε q := by
  have h1 := power_summable one_pos he 3
  have h2 := power_summable hq he 3
  have h3 := (power_summable hq he 2).mul_left (4*delta q ε 0)
  unfold fourthSum fourthTerm
  rw [(h1.sub h2).tsum_sub h3,h1.tsum_sub h2,tsum_mul_left]
  simp only [rowsOf,delta]
  ring

theorem tri_rows (hq : 0 < q) (he : 0 < ε) :
    (rowsOf ε (kernel q ε)).tri - (rowsOf ε (kernel 1 ε)).tri = triSum ε q := by
  have h1 := tri_summable one_pos he
  have h2 := tri_summable hq he
  unfold triSum triTerm
  rw [h2.tsum_sub h1,h1.tsum_prod,h2.tsum_prod]
  simp only [rowsOf]
  ring

theorem flatRows : FlatRows (fun p => fourthLimit (p^(-2:ℤ))) (fun p => triLimit (p^(-2:ℤ))) := by
  intro p hp ε he h0 e m hE hM
  have hq : 0 < p^(-2:ℤ) := zpow_pos hp _
  have e1 (i : ℕ) : e i = kernel 1 (ε i) := massive_unique one_pos (he i) (hE i)
  have e2 (i : ℕ) : m i = kernel (p^(-2:ℤ)) (ε i) := massive_unique hq (he i) (hM i)
  have he' : ∀ᶠ i in atTop, 0 < ε i := Eventually.of_forall he
  constructor
  · refine (fourth_joint he' h0 hq tendsto_const_nhds).congr fun i => ?_
    rw [← fourth_rows hq (he i),← e1,← e2]
  · refine (tri_joint he' h0 hq tendsto_const_nhds).congr fun i => ?_
    rw [← tri_rows hq (he i),← e1,← e2]

theorem joint_inputs {p : ℝ} (hp : 0 < p) :
    (∀ᶠ u : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝 p, 0 < u.1) ∧
    Tendsto (fun u : ℝ × ℝ => u.1) (𝓝[>] 0 ×ˢ 𝓝 p) (𝓝 0) ∧
    Tendsto (fun u : ℝ × ℝ => u.2^(-2:ℤ)) (𝓝[>] 0 ×ˢ 𝓝 p) (𝓝 (p^(-2:ℤ))) :=
  ⟨tendsto_fst.eventually self_mem_nhdsWithin,tendsto_fst.mono_right nhdsWithin_le_nhds,
    (continuousAt_zpow₀ p (-2) (Or.inl hp.ne')).tendsto.comp tendsto_snd⟩

end Ordered.Profile.Built.Flat

namespace Ordered.Profile.Built

/-- The fourth row and the triangle row of the infinite cubic lattice have continuum limits which are continuous in the ratio of the masses. -/
theorem exists_flatRows : ∃ h tri : ℝ → ℝ, ContinuousOn h (Ioi 0) ∧ ContinuousOn tri (Ioi 0) ∧
    FlatRows h tri := by
  refine ⟨_,_,?_,?_,Flat.flatRows⟩
  · refine Flat.continuous_of_joint (F := fun e r => Flat.fourthSum e (r^(-2:ℤ))) fun p hp => ?_
    obtain ⟨h1,h2,h3⟩ := Flat.joint_inputs hp
    exact Flat.fourth_joint h1 h2 (zpow_pos hp _) h3
  · refine Flat.continuous_of_joint (F := fun e r => Flat.triSum e (r^(-2:ℤ))) fun p hp => ?_
    obtain ⟨h1,h2,h3⟩ := Flat.joint_inputs hp
    exact Flat.tri_joint h1 h2 (zpow_pos hp _) h3

end Ordered.Profile.Built
end
