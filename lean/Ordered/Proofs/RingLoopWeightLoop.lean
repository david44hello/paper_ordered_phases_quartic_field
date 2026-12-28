-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWeightLine
public import Ordered.Proofs.RingLoopWeightLabels
public import Ordered.Proofs.RingLoopWeightLimit
public import Ordered.Proofs.RingLoopGlue

/-! Sections 9 and 22. The loop interaction is the sum of one and the same
measurable function of the outward half and of the reversed return half. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate Real
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude Pressure

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

/-- Coefficients of a loop interaction that follow a time profile a,
invariant under reversal of the loop. -/
structure Follows (C : Couplings R) (a : ℝ → ℝ) (B : Coefficients (Labels n b)) : Prop where
  leading : ∀ x, B.L x = P.data.vol * (C.lam * a x.2.1)
  cubic : ∀ x, B.J x = C.lam * a x.2.1 * P.Jc unitWeight x.1 0
  mass : ∀ x, B.d x = P.data.vol * (2 * C.quadratic (a x.2.1))

/-- The parameter of the outward half, continued by reflection. -/
def fold (b : ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ := s (min t (b-t))

variable {a s : ℝ → ℝ}

theorem fold_continuous (hs : Continuous s) : Continuous (fold b s) :=
  hs.comp (continuous_id.min (continuous_const.sub continuous_id))

theorem fold_left {t : ℝ} (ht : t ≤ b/2) : fold b s t = s t := by
  rw [fold,min_eq_left (by linarith)]
theorem fold_right {t : ℝ} (ht : t ≤ b/2) : fold b s (b-t) = s t := by
  rw [fold,sub_sub_cancel,min_eq_right (by linarith)]

theorem fold_eq (hv : ∀ t ∈ Icc 0 (b/2), a t = Couplings.dilation R (s t) ∧ a (b-t) = a t)
    {t : ℝ} (ht : t ∈ Icc 0 b) : a t = Couplings.dilation R (fold b s t) := by
  rcases le_total t (b/2) with h | h
  · rw [fold_left h]
    exact (hv t ⟨ht.1,h⟩).1
  · have hq := hv (b-t) ⟨sub_nonneg.mpr ht.2,by linarith⟩
    rw [sub_sub_cancel] at hq
    have hr := fold_right (b := b) (s := s) (t := b-t) (by linarith)
    rw [sub_sub_cancel] at hr
    rw [hr]
    exact hq.2.trans hq.1

variable {P} {C : Couplings R} {B : Coefficients (Labels n b)} (Z : Oscillators P (1*b))

/-- The interaction of the loop at one time. -/
def timeSlice (C : Couplings R) (s : ℝ → ℝ) (k : ℕ) (z : Z.Ω) (t : ℝ) : ℝ :=
  slice P C k (Couplings.dilation R (fold b s t)) (loopState Z z t)

theorem timeSlice_eq (C : Couplings R) (s : ℝ → ℝ) (k : ℕ) (z : Z.Ω) (t : ℝ) :
    timeSlice Z C s k z t = slice P C k (Couplings.dilation R (fold b s t)) (loopState Z z t) := rfl

theorem combine_measurable {X : Type} [MeasurableSpace X] {u q v w : X → ℝ} (hu : Measurable u)
    (hq : Measurable q) (hv : Measurable v) (hw : Measurable w) (c J : ℝ) :
    Measurable (fun p => c*u p * v p + (48*(c*u p)^2*J + q p) * w p) :=
  ((hu.const_mul c).mul hv).add
    (((((hu.const_mul c).pow_const 2).const_mul 48).mul_const J |>.add hq).mul hw)

theorem sphere_measurable (C : Couplings R) (hs : Continuous s) (k : ℕ) (z : Z.Ω) (i : Fin n) :
    Measurable (fun p : ℝ × ℝ => sphereDensity P C k
      (Couplings.dilation R (fold b s p.1)) (loopState Z z p.1) i p.2) := by
  have hc := (Couplings.continuous_dilation R).comp (fold_continuous (b := b) hs)
  have hd : Measurable (fun p : ℝ × ℝ => Couplings.dilation R (fold b s p.1)) :=
    hc.measurable.comp measurable_fst
  have hq : Measurable (fun p : ℝ × ℝ => C.quadratic (Couplings.dilation R (fold b s p.1))) :=
    ((C.continuous_quadratic.comp_continuous (Couplings.continuous_dilation R)
      (Couplings.dilation_mem R)).comp (fold_continuous (b := b) hs)).measurable.comp measurable_fst
  have hz : Measurable (fun p : ℝ × ℝ => loopState Z z p.1) :=
    (loopState_measurable Z).comp (measurable_const.prodMk measurable_fst)
  have hf := field_comp P hz measurable_snd k i
  exact combine_measurable hd hq ((wick₄_measurable (P.M.contVariance k (P.data.x i))).comp hf)
    ((wick₂_measurable (P.M.contVariance k (P.data.x i))).comp hf) _ _

theorem slices_measurable {g : Fin n → ℝ × ℝ → ℝ} (h : ∀ i, Measurable (g i)) :
    Measurable (fun p : Fin n × ℝ × ℝ => g p.1 p.2) := measurable_from_prod_countable_right h

theorem point_eq (ha : Follows P C a B)
    (hv : ∀ t ∈ Icc 0 (b/2), a t = Couplings.dilation R (s t) ∧ a (b-t) = a t)
    (k : ℕ) (z : Z.Ω) (x : Labels n b) :
    B.point (Z.sites one_pos) k z x = P.data.vol * sphereDensity P C k
      (Couplings.dilation R (fold b s x.2.1)) (loopState Z z x.2.1) x.1 x.2.2 := by
  have ht := fold_eq (R := R) hv (Ico_subset_Icc_self x.2.1.property)
  have hz : B.point (Z.sites one_pos) k z x = Longitude.site (B.L x)
    (P.M.contVariance k (P.data.x x.1)) (B.J x) (B.d x) (Z.field k z x) := rfl
  rw [hz,ha.leading,ha.cubic,ha.mass,ht,site_density,loop_field]
  rfl

theorem loop_integral (ha : Follows P C a B) (hs : Continuous s)
    (hv : ∀ t ∈ Icc 0 (b/2), a t = Couplings.dilation R (s t) ∧ a (b-t) = a t)
    {k : ℕ} {z : Z.Ω} (hi : Integrable (B.point (Z.sites one_pos) k z) P.labels) :
    IntervalIntegrable (timeSlice Z C s k z) volume 0 b ∧
      B.integral P.labels (Z.sites one_pos) k z = ∫ t in (0:ℝ)..b, timeSlice Z C s k z t := by
  let q := fun (i : Fin n) (p : ℝ × ℝ) => sphereDensity P C k
    (Couplings.dilation R (fold b s p.1)) (loopState Z z p.1) i p.2
  let g := fun p : Fin n × ℝ × ℝ => q p.1 p.2
  have hw : P.data.vol ≠ 0 := P.volume_pos.ne'
  have he (x : Labels n b) : B.point (Z.sites one_pos) k z x = P.data.vol * g (place x) :=
    point_eq Z ha hv k z x
  have hj : Integrable (fun x => g (place x)) P.labels :=
    (hi.const_mul P.data.vol⁻¹).congr (ae_of_all _ fun x => by
      change P.data.vol⁻¹ * B.point (Z.sites one_pos) k z x = _
      rw [he,inv_mul_cancel_left₀ hw])
  have h := labels_integral P (g := g) (slices_measurable (sphere_measurable Z C hs k z)) hj
  have hq (t : ℝ) : ∑ i, Charts.Latitude.weight R i * ∫ θ in (0:ℝ)..2*π, g (i,t,θ) =
      timeSlice Z C s k z t :=
    sphere_integral P C k (Couplings.dilation R (fold b s t)) (loopState Z z t)
  simp only [hq] at h
  refine ⟨h.1,?_⟩
  have hu : B.integral P.labels (Z.sites one_pos) k z =
      ∫ x, P.data.vol * g (place x) ∂P.labels := integral_congr_ae (ae_of_all _ he)
  rw [hu,integral_const_mul]
  exact h.2

/-- A joint version of a path agrees with the loop at almost every time. -/
theorem same_times {F : Z.Ω → Skeleton} (hF : Measurable F) {r : ℝ → ℝ} (hr : Measurable r)
    (h : ∀ t, ∀ᵐ z : Z.Ω ∂Z.μ, value (F z) t = loopState Z z (r t)) :
    ∀ᵐ z : Z.Ω ∂Z.μ, ∀ᵐ t, value (F z) t = loopState Z z (r t) := by
  have h₁ : Measurable (fun p : Z.Ω × ℝ => value (F p.1) p.2) :=
    value_measurable.comp ((hF.comp measurable_fst).prodMk measurable_snd)
  have h₂ : Measurable (fun p : Z.Ω × ℝ => loopState Z p.1 (r p.2)) :=
    (loopState_measurable Z).comp (measurable_fst.prodMk (hr.comp measurable_snd))
  have hm : MeasurableSet {p : Z.Ω × ℝ | value (F p.1) p.2 = loopState Z p.1 (r p.2)} := by
    have he : {p : Z.Ω × ℝ | value (F p.1) p.2 = loopState Z p.1 (r p.2)} =
        ⋂ i, {p | value (F p.1) p.2 i = loopState Z p.1 (r p.2) i} := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter,funext_iff]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      ((measurable_pi_apply i).comp h₁) ((measurable_pi_apply i).comp h₂)
  exact (Measure.ae_ae_comm hm).mpr (ae_of_all _ h)

theorem clamp_measurable (c d : ℝ) : Measurable (clamp c d) :=
  measurable_const.max (measurable_const.min measurable_id)

/-- Every cutoff of the loop is the sum of the cutoffs of the two halves. -/
theorem loop_halves (ha : Follows P C a B) (hs : Continuous s) (h : 0 < b/2)
    (hv : ∀ t ∈ Icc 0 (b/2), a t = Couplings.dilation R (s t) ∧ a (b-t) = a t)
    (hi : ∀ k, ∀ᵐ z : Z.Ω ∂Z.μ, Integrable (B.point (Z.sites one_pos) k z) P.labels) :
    ∀ᵐ z : Z.Ω ∂Z.μ, ∀ k, B.integral P.labels (Z.sites one_pos) k z =
      halfCut P C s k (outward Z z) + halfCut P C s k (inward Z z) := by
  have h₁ := same_times Z (outward_measurable Z) (clamp_measurable 0 (b/2)) (outward_value Z)
  have h₂ := same_times Z (inward_measurable Z)
    ((clamp_measurable 0 (b/2)).const_sub b) (inward_value Z)
  filter_upwards [h₁,h₂,ae_all_iff.mpr hi] with z ho hn hz k
  obtain ⟨hf,he⟩ := loop_integral Z ha hs hv (hz k)
  have hb : 0 < b := by linarith
  have hc {t : ℝ} (ht : t ∈ Ioc 0 (b/2)) : clamp 0 (b/2) t = t := by
    rw [clamp,min_eq_right ht.2,max_eq_right ht.1.le]
  have e₁ : halfCut P C s k (outward Z z) = ∫ t in (0:ℝ)..b/2, timeSlice Z C s k z t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ho] with t ht hq
    rw [uIoc_of_le h.le] at hq
    rw [ht,hc hq,timeSlice_eq,fold_left hq.2]
  have e₂ : halfCut P C s k (inward Z z) = ∫ t in (0:ℝ)..b/2, timeSlice Z C s k z (b-t) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hn] with t ht hq
    rw [uIoc_of_le h.le] at hq
    rw [ht,hc hq,timeSlice_eq,fold_right hq.2]
  rw [he,e₁,e₂,intervalIntegral.integral_comp_sub_left,sub_half,sub_zero]
  refine (intervalIntegral.integral_add_adjacent_intervals (hf.mono_set ?_) (hf.mono_set ?_)).symm
  · rw [uIcc_of_le h.le,uIcc_of_le hb.le]
    exact Icc_subset_Icc le_rfl (by linarith)
  · rw [uIcc_of_le (by linarith : b/2 ≤ b),uIcc_of_le hb.le]
    exact Icc_subset_Icc h.le le_rfl

variable {T : Transform P} (Y : letI := rank_ne P.rings; C.Data T.S)

/-- The full loop interaction on its two halves. -/
theorem loop_value (hY : Sharp P Y) {l A : ℝ} (hl : 0 < l) (hB : B.Bounded l A)
    (ha : Follows P C a B) (h : 0 < b/2) (hs : Continuous s)
    (hv : ∀ t ∈ Icc 0 (b/2), a t = Couplings.dilation R (s t) ∧ a (b-t) = a t)
    (hm : ∀ m, Measurable (fun x : Labels n b => P.M.contVariance m (P.data.x x.1))) :
    ∀ᵐ z : Z.Ω ∂Z.μ, (B.law P.labels (Z.sites one_pos) hm).V z =
      half Y s (outward Z z) + half Y s (inward Z z) := by
  obtain ⟨hi,hq⟩ := cutoffs_converge Z hl hB hm
  obtain ⟨k,hk,hc⟩ := half_subsequence Y hs hY h
  have h₁ := ae_of_ae_map (outward_measurable Z).aemeasurable ((outward_ac Z).ae_le hc)
  have h₂ := ae_of_ae_map (inward_measurable Z).aemeasurable ((inward_ac Z).ae_le hc)
  filter_upwards [hq,h₁,h₂,loop_halves Z ha hs h hv hi] with z hz ho hn he
  exact tendsto_nhds_unique (hz.comp hk.tendsto_atTop)
    ((ho.add hn).congr fun j => (he (k j)).symm)

end Ordered.RingLoop
end
