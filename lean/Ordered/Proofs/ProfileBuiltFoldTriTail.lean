-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFoldTriCut
public import Ordered.Proofs.ProfileBuiltFlatRowsYukawa
public import Ordered.Proofs.ProfileBuiltDyadicSums

/-! The triangle row. The lattice triangle outside a box is bounded and converges to the flat triangle outside the same box. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Dyadic Singular Curvature
open Flat (X Z cell SiteBound major)

def foldTri_near (h r : ℝ) (z : Z) : Prop := ∑ k, (h*z k)^2 < r^2

/-- The lattice summand outside the box. -/
def foldTri_term (h r : ℝ) (p : Z × Z) : ℝ :=
  if foldTri_near h r p.1 ∧ foldTri_near h r p.2 then 0 else lat h p.1^2*lat h (p.2-p.1)^2*lat h p.2^2

def foldTri_tail (h r : ℝ) : ℝ := h^6*∑' p, foldTri_term h r p

theorem foldTri_site {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, ∀ h : ℝ, 0 < h → ∀ z : Z,
    SiteBound C (h + ‖Flat.pos h z‖) (lat h z) (lat h z) 0 ∧
    (r/2 ≤ h + ‖Flat.pos h z‖ → SiteBound C (h + ‖Flat.pos h z‖) 0 (lat h z) 0) := by
  let c1 := 2*(74*(2+(1:ℝ)⁻¹)*π)
  let c2 := 2*(74*∫ s in Ioi (0:ℝ), Flat.weight 1 s)
  have hc1 : 0 ≤ c1 := by have := pi_pos; positivity
  have hc2 : 0 ≤ c2 := by
    have : 0 ≤ ∫ s in Ioi (0:ℝ), Flat.weight 1 s :=
      setIntegral_nonneg measurableSet_Ioi fun s _ => Flat.weight_nonneg 1
    positivity
  let C := c1+c2
  have hC : 0 ≤ C := by positivity
  let t := r/2
  have ht : 0 < t := by positivity
  have hs : 0 < √t := Real.sqrt_pos.mpr ht
  let c := C + C/t + (C/t+C)/√t
  have q1 : C ≤ c := by unfold c; linarith [div_nonneg hC ht.le,div_nonneg (add_nonneg (div_nonneg hC ht.le) hC) hs.le]
  have q2 : C/t ≤ c := by unfold c; linarith [div_nonneg (add_nonneg (div_nonneg hC ht.le) hC) hs.le]
  have q3 : (C/t+C)/√t ≤ c := by unfold c; linarith [div_nonneg hC ht.le]
  refine ⟨c,fun h hh z => ?_⟩
  have m0 : 0 ≤ lat h z := Flat.kernel_nonneg 1 hh z
  have m1 : lat h z*(h + ‖Flat.pos h z‖) ≤ C := (Flat.kernel_near one_pos hh le_rfl z).trans (by change c1 ≤ c1+c2; linarith)
  have m2 : lat h z*(h + ‖Flat.pos h z‖)^2 ≤ C := (Flat.kernel_far one_pos hh le_rfl z).trans (by change c2 ≤ c1+c2; linarith)
  refine ⟨⟨m0,m0,m1.trans q1,m1.trans q1,m2.trans q1,m2.trans q1,?_,?_,?_⟩,fun hf => ?_⟩
  · rw [sub_self,abs_zero]; exact hC.trans q1
  · rw [abs_zero]; exact hC.trans q1
  · rw [sub_self,sub_self,abs_zero]; exact mul_nonneg (hC.trans q1) (Real.sqrt_nonneg _)
  · exact far_site ht hf le_rfl m0 (by rw [zero_mul]; exact hC) m1 (by rw [zero_mul]; exact hC) m2
      (by rw [abs_zero]; exact hC) q1 q2 q3

theorem foldTri_not_near {h r : ℝ} (hh : 0 < h) (hr : 0 < r) {z : Z} (hz : ¬foldTri_near h r z) :
    r/2 ≤ h + ‖Flat.pos h z‖ := by
  by_contra! hn
  have hk (k : Fin 3) : (h*z k)^2 ≤ (r/2)^2 := by
    have h1 := norm_le_pi_norm (Flat.pos h z) k
    change |(z k:ℝ)*h| ≤ _ at h1
    rw [← sq_abs,mul_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  refine hz ?_
  unfold foldTri_near
  rw [Fin.sum_univ_three]
  nlinarith [hk 0,hk 1,hk 2]

theorem foldTri_term_bound {r : ℝ} (hr : 0 < r) : ∃ c : ℝ, 0 ≤ c ∧ ∀ h : ℝ, 0 < h → ∀ p : X × X,
    p.1 ≠ 0 → p.2 ≠ 0 → p.2-p.1 ≠ 0 → |foldTri_term h r (cell h p.1,cell h p.2)| ≤ c*shiftMajor 0 p := by
  obtain ⟨C,hC⟩ := foldTri_site hr
  refine ⟨3*(2*C^2)^3,by positivity,fun h hh p h1 h2 h3 => ?_⟩
  have r1 := Flat.radius_le (Flat.cell_near hh p.1)
  have r2 := Flat.radius_le (Flat.cell_near hh p.2)
  have r3 := Flat.radius_le (Flat.pair_near hh p.1 p.2)
  have p1 := norm_pos_iff.mpr h1
  have p2 := norm_pos_iff.mpr h2
  have p3 := norm_pos_iff.mpr h3
  have hq : major ‖p.1‖ * major ‖p.2-p.1‖ + major ‖p.1‖ * major ‖p.2‖ + major ‖p.2-p.1‖ * major ‖p.2‖ =
      shiftMajor 0 p := by simp [shiftMajor]
  rw [← hq]
  unfold foldTri_term
  split_ifs with hn
  · rw [abs_zero,hq]; exact mul_nonneg (by positivity) (shift_nonneg 0 p)
  · rcases not_and_or.mp hn with hf | hf
    · have := Flat.triangle_bound ((hC h hh _).2 (foldTri_not_near hh hr hf)) (hC h hh _).1 (hC h hh _).1 p1 p3 p2 r1 r3 r2
      simpa using this
    · have := Flat.triangle_bound (hC h hh _).1 (hC h hh _).1 ((hC h hh _).2 (foldTri_not_near hh hr hf)) p1 p3 p2 r1 r3 r2
      simpa using this

theorem foldTri_good : ∀ᵐ p ∂((volume : Measure X).prod volume), p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2-p.1 ≠ 0 := by
  filter_upwards [good_pair 1] with p hp
  exact ⟨hp.1.ne_zero,hp.2.1.ne_zero,hp.2.2.ne_zero⟩

theorem foldTri_tail_bounded {r : ℝ} (hr : 0 < r) : ∃ T : ℝ, ∀ h : ℝ, 0 < h → |foldTri_tail h r| ≤ T := by
  obtain ⟨c,hc,hb⟩ := foldTri_term_bound hr
  have hM := (Dyadic.shift_integrable 0).const_mul c
  refine ⟨∫ p, c*shiftMajor 0 p ∂((volume : Measure X).prod volume),fun h hh => ?_⟩
  have hcm : Measurable (fun p : X × X => (cell h p.1,cell h p.2)) :=
    ((Flat.cell_measurable _).comp measurable_fst).prodMk ((Flat.cell_measurable _).comp measurable_snd)
  have hm : AEStronglyMeasurable (fun p : X × X => foldTri_term h r (cell h p.1,cell h p.2))
      ((volume : Measure X).prod volume) :=
    ((Measurable.of_discrete (f := foldTri_term h r)).comp hcm).aestronglyMeasurable
  have hB : ∀ᵐ p ∂((volume : Measure X).prod volume), ‖foldTri_term h r (cell h p.1,cell h p.2)‖ ≤ c*shiftMajor 0 p := by
    filter_upwards [foldTri_good] with p hp
    exact hb h hh p hp.1 hp.2.1 hp.2.2
  have hs : foldTri_tail h r = ∫ p, foldTri_term h r (cell h p.1,cell h p.2) ∂((volume : Measure X).prod volume) :=
    Flat.cell_sum hcm (Flat.pair_volume hh) (hM.mono' hm hB)
  rw [hs,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hM hB

/-- The limit summand in coordinates. -/
def foldTri_field (r : ℝ) (p : X × X) : ℝ := if Flat.len p.1 < r ∧ Flat.len p.2 < r then 0 else
  yukawaG (Flat.len p.1)^2*yukawaG (Flat.len (p.2-p.1))^2*yukawaG (Flat.len p.2)^2

theorem foldTri_len_norm (x : E) : Flat.len (fun k => x k) = ‖x‖ := by
  unfold Flat.len
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]

/-- The limit is the flat triangle outside the box. -/
theorem foldTri_field_int (r : ℝ) :
    ∫ p, foldTri_field r p ∂((volume : Measure X).prod volume) = foldTri_outer r := by
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hp : MeasurePreserving (Prod.map e e) ((volume : Measure E).prod volume) ((volume : Measure X).prod volume) :=
    he.prod he
  have hm : MeasurableSet {p : E × E | ¬(‖p.1‖ < r ∧ ‖p.2‖ < r)} := (foldTri_box_meas r).compl
  unfold foldTri_outer
  rw [← integral_indicator hm,← hp.integral_comp (e.prodCongr e).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have h1 : Flat.len (e p.1) = ‖p.1‖ := foldTri_len_norm p.1
  have h2 : Flat.len (e p.2) = ‖p.2‖ := foldTri_len_norm p.2
  have h3 : Flat.len (e p.2 - e p.1) = ‖p.2-p.1‖ := foldTri_len_norm (p.2-p.1)
  change foldTri_field r (e p.1,e p.2) = _
  unfold foldTri_field
  simp only [h1,h2,h3]
  by_cases h : ‖p.1‖ < r ∧ ‖p.2‖ < r
  · have k : p ∉ {p : E × E | ¬(‖p.1‖ < r ∧ ‖p.2‖ < r)} := fun h' => h' h
    rw [ite_eq_left h,indicator_of_notMem k]
  · have k : p ∈ {p : E × E | ¬(‖p.1‖ < r ∧ ‖p.2‖ < r)} := h
    rw [ite_eq_right h,indicator_of_mem k,norm_sub_rev]
    unfold euclideanTriangleIntegrand
    ring

theorem foldTri_len_ae (r : ℝ) : ∀ᵐ x : X, Flat.len x ≠ r := by
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have h : ∀ᵐ x : E, ‖x‖ ≠ r := by
    have h1 : volume (Metric.sphere (0:E) r) = 0 := Measure.addHaar_sphere volume _ _
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with x hx
    simpa using hx
  filter_upwards [he.quasiMeasurePreserving.ae h] with x hx
  rwa [← foldTri_len_norm] at hx

theorem foldTri_tail_limit {r : ℝ} (hr : 0 < r) {h : ℕ → ℝ} (hh : ∀ i, 0 < h i) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun i => foldTri_tail (h i) r) atTop (𝓝 (foldTri_outer r)) := by
  obtain ⟨c,hc,hb⟩ := foldTri_term_bound hr
  rw [← foldTri_field_int]
  have hl := foldTri_len_ae r
  have l1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure X)) (ν := (volume : Measure X))).ae hl
  have l2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure X)) (ν := (volume : Measure X))).ae hl
  refine two_limit (f := fun i => foldTri_term (h i) r) hh ((Dyadic.shift_integrable 0).const_mul c) (fun i => ?_) ?_
  · filter_upwards [foldTri_good] with p hp
    exact hb _ (hh i) p hp.1 hp.2.1 hp.2.2
  · filter_upwards [foldTri_good,l1,l2] with p hp a1 a2
    have he : ∀ᶠ i in atTop, 0 < h i := Eventually.of_forall hh
    have lim {z : ℕ → Z} {x : X} (hz : Tendsto (fun i => Flat.pos (h i) (z i)) atTop (𝓝 x)) (hx : x ≠ 0) :
        Tendsto (fun i => lat (h i) (z i)) atTop (𝓝 (yukawaG (Flat.len x))) := by
      have h1 := Flat.kernel_limit (q := fun _ => 1) he h0 one_pos tendsto_const_nhds hz hx
      have h2 := Flat.field_eq one_pos hx
      rw [one_pow] at h2
      rw [h2] at h1
      have h3 : Flat.yukawa 1 (Flat.len x) = yukawaG (Flat.len x) := by
        unfold Flat.yukawa yukawaG; rw [one_mul]
      rwa [h3] at h1
    have cp (x : X) : Tendsto (fun i => Flat.pos (h i) (cell (h i) x)) atTop (𝓝 x) :=
      Flat.near_limit h0 (Eventually.of_forall fun i => Flat.cell_near (hh i) x)
    have pp : Tendsto (fun i => Flat.pos (h i) (cell (h i) p.2 - cell (h i) p.1)) atTop (𝓝 (p.2-p.1)) :=
      Flat.near_limit h0 (Eventually.of_forall fun i => Flat.pair_near (hh i) p.1 p.2)
    have near {x : X} (hx : Flat.len x ≠ r) : ∀ᶠ i in atTop, (foldTri_near (h i) r (cell (h i) x) ↔ Flat.len x < r) := by
      have hs : Tendsto (fun i => ∑ k, (h i*(cell (h i) x k:ℝ))^2) atTop (𝓝 (Flat.len x^2)) := by
        rw [Flat.len_sq,← Fin.sum_univ_three (f := fun k => x k^2)]
        refine tendsto_finsetSum _ fun k _ => (((tendsto_pi_nhds.mp (cp x)) k).pow 2).congr fun i => ?_
        change ((cell (h i) x k:ℝ)*h i)^2 = _
        rw [mul_comm]
      have hn : 0 ≤ Flat.len x := Real.sqrt_nonneg _
      rcases lt_or_gt_of_ne hx with h1 | h1
      · filter_upwards [hs.eventually (gt_mem_nhds (pow_lt_pow_left₀ h1 hn two_ne_zero))] with i hi
        exact ⟨fun _ => h1,fun _ => hi⟩
      · filter_upwards [hs.eventually (lt_mem_nhds (pow_lt_pow_left₀ h1 hr.le two_ne_zero))] with i hi
        exact ⟨fun h' => absurd (show _ < _ from h') hi.not_gt,fun h' => absurd h' h1.not_gt⟩
    have hv := (((lim (cp p.1) hp.1).pow 2).mul ((lim pp hp.2.2).pow 2)).mul ((lim (cp p.2) hp.2.1).pow 2)
    unfold foldTri_field
    by_cases hc : Flat.len p.1 < r ∧ Flat.len p.2 < r
    · rw [ite_eq_left hc]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [near a1,near a2] with i n1 n2
      exact (ite_eq_left ⟨n1.mpr hc.1,n2.mpr hc.2⟩).symm
    · rw [ite_eq_right hc]
      refine hv.congr' ?_
      filter_upwards [near a1,near a2] with i n1 n2
      exact (ite_eq_right fun h' => hc ⟨n1.mp h'.1,n2.mp h'.2⟩).symm

/-- The lattice triangle is the finite sum in the box plus the tail. -/
theorem foldTri_split {h r : ℝ} (hh : 0 < h) (B : Finset Z) (hB : ∀ z, z ∈ B ↔ foldTri_near h r z) :
    h^6*(∑' z, ∑' y, lat h z^2*lat h (y-z)^2*lat h y^2) =
      ∑ z ∈ B, ∑ y ∈ B, h^6*(lat h z^2*lat h (y-z)^2*lat h y^2) + foldTri_tail h r := by
  have h0 := Flat.kernel_nonneg 1 hh
  have hs := Flat.kernel_summable one_pos hh
  have hq := lat_summable hh 1
  let M := ∑' z, lat h z
  have hM (z) : lat h z ≤ M := hs.le_tsum z fun _ _ => h0 _
  let f (p : Z × Z) := lat h p.1^2*lat h (p.2-p.1)^2*lat h p.2^2
  have h1 : Summable f := by
    refine .of_nonneg_of_le (fun p => ?_) (fun p => ?_)
      ((hq.mul_of_nonneg hq (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)).mul_left (M^2))
    · simp only [f]; positivity
    · have := pow_le_pow_left₀ (h0 (p.2-p.1)) (hM (p.2-p.1)) 2
      calc
        _ = lat h (p.2-p.1)^2*(lat h p.1^2*lat h p.2^2) := by simp only [f]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  have hin : HasSum (fun p : Z × Z => if p ∈ B ×ˢ B then f p else 0) (∑ p ∈ B ×ˢ B, f p) := by
    have : HasSum (fun p : Z × Z => if p ∈ B ×ˢ B then f p else 0)
        (∑ p ∈ B ×ˢ B, if p ∈ B ×ˢ B then f p else 0) :=
      hasSum_sum_of_ne_finset_zero fun p hp => ite_eq_right hp
    rwa [Finset.sum_congr rfl fun p hp => ite_eq_left hp] at this
  have hout : foldTri_term h r = fun p => f p - if p ∈ B ×ˢ B then f p else 0 := by
    funext p
    have hm : p ∈ B ×ˢ B ↔ foldTri_near h r p.1 ∧ foldTri_near h r p.2 := by
      rw [Finset.mem_product,hB,hB]
    unfold foldTri_term
    by_cases hc : foldTri_near h r p.1 ∧ foldTri_near h r p.2
    · rw [ite_eq_left hc,ite_eq_left (hm.mpr hc),sub_self]
    · rw [ite_eq_right hc,ite_eq_right fun h' => hc (hm.mp h'),sub_zero]
  unfold foldTri_tail
  rw [hout,h1.tsum_sub hin.summable,hin.tsum_eq,h1.tsum_prod,Finset.sum_product]
  simp only [← Finset.mul_sum]
  ring

end Ordered.Profile.Built
end
