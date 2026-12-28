-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFrame

/-! The cells of a cubic torus in the box of the same side. Every point goes to the nearest site, and the half cells on opposite faces belong to one site. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built.Dyadic
open Collars

variable {N : ℕ} {ε H : ℝ}

def pick (N : ℕ) (ε : ℝ) (z : Space) : Site N := fun d => ((round (z d/ε) : ℤ) : ZMod N)

theorem pick_measurable (N : ℕ) (ε : ℝ) (i : Site N) : MeasurableSet {z : Space | pick N ε z = i} := by
  have h (d : Fin 3) : MeasurableSet {z : Space | ((round (z d/ε) : ℤ) : ZMod N) = i d} := by
    have hm : Measurable fun z : Space => round (z d/ε) := by
      have h1 : Measurable fun z : Space => z d/ε := by fun_prop
      simp_rw [round_eq]
      exact Int.measurable_floor.comp (h1.add_const _)
    exact hm (MeasurableSet.of_discrete (s := {k : ℤ | (k : ZMod N) = i d}))
  have he : {z : Space | pick N ε z = i} = ⋂ d, {z : Space | ((round (z d/ε) : ℤ) : ZMod N) = i d} := by
    ext z; simp [pick,funext_iff]
  rw [he]
  exact MeasurableSet.iInter h

/-- One axis of a cell. -/
theorem axis_volume [NeZero N] (he : 0 < ε) (hN : (N:ℝ)*ε = H) (c : ZMod N) (h2 : 2 ∣ N) :
    volume {t : ℝ | |t| ≤ H/2 ∧ ((round (t/ε) : ℤ) : ZMod N) = c} = ENNReal.ofReal ε := by
  obtain ⟨m,rfl⟩ := h2
  have hm : 0 < m := by have := NeZero.pos (2*m); omega
  let j := c.valMinAbs
  obtain ⟨hj,hl,hu⟩ := (ZMod.valMinAbs_spec c j).mp rfl
  have hH : (m:ℝ)*ε = H/2 := by push_cast at hN; linarith
  have hr (t : ℝ) (k : ℤ) : round (t/ε) = k ↔ (k:ℝ)*ε-ε/2 ≤ t ∧ t < (k:ℝ)*ε+ε/2 := by
    rw [round_eq,Int.floor_eq_iff,← sub_le_iff_le_add,le_div_iff₀ he,← lt_sub_iff_add_lt,div_lt_iff₀ he]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  have hb (t : ℝ) (ht : |t| ≤ H/2) : -(m:ℤ) ≤ round (t/ε) ∧ round (t/ε) ≤ m := by
    obtain ⟨a,b⟩ := (hr t _).mp rfl
    rw [← hH,abs_le] at ht
    constructor
    · by_contra! hn
      have h3 : ((round (t/ε):ℤ):ℝ) + 1 ≤ -(m:ℝ) := by exact_mod_cast hn
      nlinarith
    · by_contra! hn
      have h3 : (m:ℝ)+1 ≤ ((round (t/ε):ℤ):ℝ) := by exact_mod_cast hn
      nlinarith
  by_cases hc : j < m
  · have hs : {t : ℝ | |t| ≤ H/2 ∧ ((round (t/ε) : ℤ) : ZMod (2*m)) = c} =
        Ico ((j:ℝ)*ε-ε/2) ((j:ℝ)*ε+ε/2) := by
      ext t
      simp only [mem_ofPred_eq,mem_Ico]
      constructor
      · rintro ⟨h1,h2⟩
        obtain ⟨a,b⟩ := hb t h1
        rw [← hr]
        rw [hj,ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
        obtain ⟨q,hq⟩ := h2
        push_cast at hq hl hu
        have hq0 : q = 0 := by
          by_contra hq0
          rcases lt_or_gt_of_ne hq0 with h3 | h3 <;> nlinarith
        rw [hq0] at hq
        omega
      · intro h1
        have h2 := (hr t j).mpr h1
        refine ⟨?_,by rw [h2,← hj]⟩
        have h3 : (j:ℝ)+1 ≤ m := by exact_mod_cast hc
        have h4 : -(m:ℝ)+1 ≤ j := by
          push_cast at hl
          have : -(m:ℤ)+1 ≤ j := by omega
          exact_mod_cast this
        rw [← hH,abs_le]
        constructor <;> nlinarith [h1.1,h1.2]
    rw [hs,Real.volume_Ico]
    congr 1; ring
  · have hjm : j = m := by push_cast at hu; omega
    have hs : {t : ℝ | |t| ≤ H/2 ∧ ((round (t/ε) : ℤ) : ZMod (2*m)) = c} =
        Icc ((m:ℝ)*ε-ε/2) ((m:ℝ)*ε) ∪ Ico (-((m:ℝ)*ε)) (-((m:ℝ)*ε)+ε/2) := by
      ext t
      simp only [mem_ofPred_eq,mem_union,mem_Ico,mem_Icc]
      constructor
      · rintro ⟨h1,h2⟩
        obtain ⟨a,b⟩ := hb t h1
        rw [hj,hjm,ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
        obtain ⟨q,hq⟩ := h2
        push_cast at hq
        rw [← hH,abs_le] at h1
        have hq1 : q = 0 ∨ q = 1 := by
          have h3 : 0 ≤ q := by by_contra! h3; nlinarith
          have h4 : q ≤ 1 := by by_contra! h4; nlinarith
          omega
        rcases hq1 with rfl | rfl
        · have h3 := (hr t m).mp (by omega)
          push_cast at h3
          exact .inl ⟨h3.1,h1.2⟩
        · have h3 := (hr t (-m)).mp (by omega)
          push_cast at h3
          exact .inr ⟨h1.1,by linarith [h3.2]⟩
      · have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
        rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
        · refine ⟨by rw [← hH,abs_le]; constructor <;> nlinarith,?_⟩
          rw [(hr t m).mpr ⟨by push_cast; linarith,by push_cast; linarith⟩,hj,hjm]
        · refine ⟨by rw [← hH,abs_le]; constructor <;> nlinarith,?_⟩
          rw [(hr t (-m)).mpr ⟨by push_cast; linarith,by push_cast; linarith⟩,hj,hjm,
            ZMod.intCast_eq_intCast_iff_dvd_sub]
          exact ⟨1,by push_cast; ring⟩
    have hd : Disjoint (Icc ((m:ℝ)*ε-ε/2) ((m:ℝ)*ε)) (Ico (-((m:ℝ)*ε)) (-((m:ℝ)*ε)+ε/2)) := by
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
      refine Set.disjoint_left.mpr fun t h1 h2 => ?_
      nlinarith [h1.1,h2.2]
    rw [hs,measure_union hd measurableSet_Ico,Real.volume_Icc,Real.volume_Ico,← ENNReal.ofReal_add
      (by linarith) (by linarith)]
    congr 1; ring

theorem pick_volume [NeZero N] (he : 0 < ε) (hN : (N:ℝ)*ε = H) (h2 : 2 ∣ N) (i : Site N) :
    (volume.restrict (box H)).real {z : Space | pick N ε z = i} = ε^3 := by
  rw [measureReal_def,Measure.restrict_apply (pick_measurable N ε i)]
  let S (d : Fin 3) := {t : ℝ | |t| ≤ H/2 ∧ ((round (t/ε) : ℤ) : ZMod N) = i d}
  have hs : {z : Space | pick N ε z = i} ∩ box H =
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' (Set.pi univ S) := by
    ext z
    simp only [mem_inter_iff,mem_ofPred_eq,box,pick,funext_iff,mem_preimage,Set.mem_pi,mem_univ,true_implies,S]
    exact ⟨fun h d => ⟨h.2 d,h.1 d⟩,fun h => ⟨fun d => (h d).2,fun d => (h d).1⟩⟩
  rw [hs,(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv,volume_pi_pi]
  simp only [S,axis_volume he hN _ h2,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal he.le]

/-- The cells of the box. -/
def cells [NeZero N] (he : 0 < ε) (hN : (N:ℝ)*ε = H) (h2 : 2 ∣ N) :
    Collars.Cells (volume.restrict (box H)) (Site N) ε :=
  ⟨pick N ε,pick_measurable N ε,pick_volume he hN h2⟩

/-- The site of a point away from the faces is at distance at most half a mesh in each direction. -/
theorem pick_near [NeZero N] (he : 0 < ε) (hN : (N:ℝ)*ε = H) {z : Space} (d : Fin 3)
    (h : |z d| + ε < H/2) : |((pick N ε z d).valMinAbs:ℝ)*ε - z d| ≤ ε := by
  have h1 := abs_sub_round (z d/ε)
  have h2 : |((round (z d/ε):ℤ):ℝ)*ε - z d| ≤ ε/2 := by
    have h3 : ((round (z d/ε):ℤ):ℝ)*ε - z d = -((z d/ε - round (z d/ε))*ε) := by field_simp; ring
    rw [h3,abs_neg,abs_mul,abs_of_pos he]
    nlinarith
  have h4 : (pick N ε z d).valMinAbs = round (z d/ε) := by
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,?_⟩
    have h5 : |((round (z d/ε):ℤ):ℝ)*ε| < H/2 := by
      have := abs_sub_abs_le_abs_sub (((round (z d/ε):ℤ):ℝ)*ε) (z d)
      linarith
    rw [← hN,abs_lt] at h5
    have h6 : -(N:ℝ) < ((round (z d/ε):ℤ):ℝ)*2 := by by_contra! hn; nlinarith
    have h7 : ((round (z d/ε):ℤ):ℝ)*2 < N := by by_contra! hn; nlinarith
    exact ⟨by exact_mod_cast h6,by exact_mod_cast h7.le⟩
  rw [h4]
  linarith

/-- Almost every point of the box is inside. -/
theorem inside_ae : ∀ᵐ z ∂volume.restrict (box H), ∀ d, |z d| < H/2 := by
  have hm : MeasurableSet (box H) := by
    unfold box
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun d => measurableSet_le (by fun_prop) measurable_const
  have h0 (d : Fin 3) (c : ℝ) : ∀ᵐ z : Space, z d ≠ c := by
    have h : volume {z : Space | z d = c} = 0 := by
      have hs : {z : Space | z d = c} = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
          {f : Fin 3 → ℝ | f d = c} := rfl
      rw [hs,(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv,volume_pi]
      exact Measure.pi_hyperplane _ d _
    exact measure_eq_zero_iff_ae_notMem.mp h
  have h1 := ae_restrict_of_ae (s := box H) (ae_all_iff.mpr fun d => (h0 d (H/2)).and (h0 d (-(H/2))))
  filter_upwards [ae_restrict_mem hm,h1] with z hz hn d
  refine lt_of_le_of_ne (hz d) fun he => ?_
  have hH : 0 ≤ H/2 := (abs_nonneg _).trans (hz d)
  rcases (abs_eq hH).mp he with h2 | h2
  · exact (hn d).1 h2
  · exact (hn d).2 h2

theorem centers {N : ℕ → ℕ} [∀ i, NeZero (N i)] {ε : ℕ → ℝ} (he : ∀ i, 0 < ε i)
    (hN : ∀ i, (N i:ℝ)*ε i = H) (h0 : Tendsto ε atTop (𝓝 0)) : ∀ᵐ z ∂volume.restrict (box H), ∀ d,
      Tendsto (fun i => ((pick (N i) (ε i) z d).valMinAbs:ℝ)*ε i) atTop (𝓝 (z d)) := by
  filter_upwards [inside_ae] with z hz d
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0)
  filter_upwards [h0.eventually (gt_mem_nhds (show 0 < H/2-|z d| by linarith [hz d]))] with i hi
  exact pick_near (he i) (hN i) d (by linarith)

end Ordered.Profile.Built.Dyadic
end
