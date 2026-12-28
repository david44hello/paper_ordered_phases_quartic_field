-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoZoneFrame
public import Ordered.Proofs.LatitudeGeoMatch

/-! The match of the finite parts on the general zone. The second copy is reduced to the first by the reversal of time, under which the line kernel is invariant. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.Charts.Physical
open FiniteParts (Sphere3 cylMeasure pFactor cylDist EKernel cylDiagFinitePart)
open FiniteParts.Flux (Cyl Resolution recenter)
open Curvature (yukawaG)

/-- Reversal of time in one period. -/
def matchFlip {R : ℝ} (T : ℝ) (q : Cyl R) : Cyl R := (T-q.1,q.2)

theorem matchFlip_flip {R : ℝ} (T : ℝ) (q : Cyl R) : matchFlip T (matchFlip T q) = q :=
  Prod.ext (sub_sub_cancel T q.1) rfl

theorem matchFlip_preserving {R : ℝ} (T : ℝ) :
    MeasurePreserving (matchFlip (R := R) T) (cylMeasure R) (cylMeasure R) :=
  (Measure.measurePreserving_sub_left volume T).prod (MeasurePreserving.id _)

theorem matchFlip_embedding {R : ℝ} (T : ℝ) : MeasurableEmbedding (matchFlip (R := R) T) :=
  ((MeasurableEquiv.subLeft T).prodCongr (MeasurableEquiv.refl _)).measurableEmbedding

theorem line_flip {R : ℝ} (K : Resolution R) (T : ℝ) (p q : Cyl R) :
    K.C (matchFlip T p) (matchFlip T q) = K.C p q := by
  have hx : ‖(p.2:E)‖ = ‖(q.2:E)‖ := by
    rw [mem_sphere_zero_iff_norm.mp p.2.2,mem_sphere_zero_iff_norm.mp q.2.2]
  let L : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ((p.2:E) - (q.2:E)))ᗮ.reflection
  have h₁ : L (p.2:E) = (q.2:E) := Submodule.reflection_sub hx
  have h₂ : L (q.2:E) = (p.2:E) := by rw [← h₁]; exact Submodule.reflection_reflection _ _
  have e₁ : FiniteParts.linearIsometrySphereEquiv R L p.2 = q.2 := Subtype.ext h₁
  have e₂ : FiniteParts.linearIsometrySphereEquiv R L q.2 = p.2 := Subtype.ext h₂
  have h := K.rot L (0,p.2) (p.1-q.1,q.2)
  rw [e₁,e₂] at h
  rw [K.stationary (matchFlip T p),K.sym p q,K.stationary q p]
  have a₁ : recenter (matchFlip T p) (matchFlip T q) = (p.1-q.1,q.2) :=
    Prod.ext (show T-q.1 + -(T-p.1) = p.1-q.1 by ring) rfl
  have a₂ : recenter q p = (p.1-q.1,p.2) := Prod.ext (sub_eq_add_neg _ _).symm rfl
  rw [a₁,a₂]
  exact h.symm

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  {ρ : ℝ} (s : Bool)

/-- The point of the cylinder with the time measured on copy s. -/
def matchSide (x : Coordinates) : Cyl P.R :=
  if s then matchFlip P.period (P.lift a x) else P.lift a x

theorem matchSide_time (x : Coordinates) :
    (P.matchSide a s x).1 = if s then P.period - P.clock x else P.clock x := by
  unfold matchSide
  cases s <;> rfl

theorem matchSide_line (K : Resolution P.R) (x y : Coordinates) :
    K.C (P.matchSide a s x) (P.matchSide a s y) = K.C (P.lift a x) (P.lift a y) := by
  unfold matchSide
  cases s
  · rfl
  · exact line_flip K _ _ _

theorem matchSide_place {x : Coordinates} (h : P.arc x = s) :
    P.place a x = ray P.R (P.matchSide a s x) := by
  cases s
  · exact P.place_ray a (not_lt.mp (of_decide_eq_false h))
  · have h' : P.period/2 < P.clock x := of_decide_eq_true h
    change _ = exp ((P.period - P.clock x)/P.R) • (P.R • P.direction a x)
    rw [place,profile,min_eq_right (by linarith),smul_smul,mul_comm]

/-- The time on copy s of a point of the zone is where the factor is exact. -/
theorem matchSide_zone (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) (hρ : 20*ℓ ≤ ρ) {x : Coordinates}
    (hx : x ∈ P.zoneOf ρ s) :
    (P.matchSide a s x).1 ∈ Ioo ℓ (P.period/2-ℓ) ∧
      P.profile (P.clock x) = exp ((P.matchSide a s x).1/P.R) := by
  have hr := P.radius_pos
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hx
  have he : P.profile (P.clock x) = exp ((P.matchSide a s x).1/P.R) := by
    have h := P.place_norm a x
    rw [P.matchSide_place a s h₃,ray_norm] at h
    exact (mul_left_cancel₀ hr.ne' h).symm
  rw [he] at h₁ h₂
  set τ := (P.matchSide a s x).1
  refine ⟨⟨?_,?_⟩,he⟩
  · by_contra! h
    have hu : τ/P.R ≤ ℓ/P.R := div_le_div_of_nonneg_right h hr.le
    have hl : log 5 < 2 := (log_lt_iff_lt_exp (by norm_num)).mpr (by
      have := add_one_le_exp (1:ℝ)
      have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      nlinarith [exp_one_gt_d9])
    have hs : ℓ/P.R ≤ 1/2 := by
      rw [div_le_iff₀ hr]
      unfold period at hT
      nlinarith
    have h₄ : |exp (ℓ/P.R) - 1| ≤ 2*|ℓ/P.R| :=
      FiniteParts.abs_exp_sub_one_le_two_abs (by rwa [abs_of_pos (by positivity)])
    rw [abs_of_pos (by positivity : 0 < ℓ/P.R)] at h₄
    have h₅ := (le_abs_self _).trans h₄
    have h₆ := exp_le_exp.mpr hu
    have h₇ : P.R * exp (τ/P.R) ≤ P.R * (1 + 2*(ℓ/P.R)) :=
      mul_le_mul_of_nonneg_left (by linarith) hr.le
    have h₈ : P.R * (1 + 2*(ℓ/P.R)) = P.R + 2*ℓ := by field_simp
    linarith
  · by_contra! h
    have h₄ : exp (τ/P.R) = 5 * exp ((τ - P.period/2)/P.R) := by
      rw [sub_div,exp_sub]
      have : P.period/2/P.R = log 5 := by unfold period; field_simp
      rw [this,exp_log (by norm_num)]
      ring
    have h₅ := add_one_le_exp ((τ - P.period/2)/P.R)
    have h₆ : -(ℓ/P.R) ≤ (τ - P.period/2)/P.R := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hr.le
    have h₇ : P.R * (5*(1-ℓ/P.R)) ≤ P.R * exp (τ/P.R) := by
      rw [h₄]
      exact mul_le_mul_of_nonneg_left (by linarith) hr.le
    have h₈ : P.R * (5*(1-ℓ/P.R)) = 5*P.R - 5*ℓ := by field_simp
    linarith

theorem matchSide_factor {x : Coordinates} (h : (P.matchSide a s x).1 ∈ Ioo ℓ (P.period/2-ℓ)) :
    (P.smoothFactor ℓ hℓ hT).f (P.clock x) = exp ((P.matchSide a s x).1/P.R) := by
  rw [matchSide_time] at h ⊢
  cases s
  · exact P.factor_exact hℓ hT h
  · have h' : P.period - P.clock x ∈ Ioo ℓ (P.period/2-ℓ) := h
    rw [P.smooth_exact hℓ hT (Or.inr ⟨by linarith [h'.2],by linarith [h'.1]⟩),profile,
      min_eq_right (by linarith [h'.2])]
    rfl

theorem matchSide_arc {x : Coordinates} (h : (P.matchSide a s x).1 ∈ Ioo ℓ (P.period/2-ℓ))
    (hℓ : 0 < ℓ) : P.arc x = s := by
  rw [matchSide_time] at h
  cases s
  · exact decide_eq_false (not_lt.mpr (by have := h.2; simp at this; linarith))
  · exact decide_eq_true (by have := h.2; simp at this; linarith)

theorem matchFlip_continuous {R : ℝ} (T : ℝ) : Continuous (matchFlip (R := R) T) := by
  unfold matchFlip; fun_prop

theorem matchSide_punctured {x : Coordinates} (hx : x ∈ P.core) :
    Tendsto (P.matchSide a s) (𝓝[≠] x) (𝓝[≠] (P.matchSide a s x)) := by
  have h := P.lift_punctured a hx
  cases s
  · exact h
  · have hf : Tendsto (matchFlip (R := P.R) P.period) (𝓝[≠] (P.lift a x))
        (𝓝[≠] (matchFlip P.period (P.lift a x))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨((matchFlip_continuous _).tendsto _).mono_left
        nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with q hq h
      exact hq ((matchFlip_embedding P.period).injective h)
    exact hf.comp h

theorem match_gap (K : Resolution P.R) (hB : P.B₁ = K.B) (hρ : 20*ℓ ≤ ρ) {x : Coordinates}
    (hx : x ∈ P.core) (hz : x ∈ P.zoneOf ρ s) :
    Tendsto (fun y => P.flatPair a x y - P.ringPair a (P.smoothFactor ℓ hℓ hT) K x y) (𝓝[≠] x)
      (𝓝 (P.B (P.profile (P.clock x)) / P.profile (P.clock x))) := by
  obtain ⟨hc,hpr⟩ := P.matchSide_zone a s hℓ hT hρ hz
  rw [hpr]
  let c := P.matchSide a s x
  let p := exp (c.1/P.R)
  have hp : 0 < p := exp_pos _
  have hd := FiniteParts.fp_main_diag_tendsto K.radius K.physical.green c.2 hp
  have hb : cylDiagFinitePart P.R K.physical.green c.2 p = P.B p := by
    have h₁ : cylDiagFinitePart P.R K.physical.green c.2 p =
        cylDiagFinitePart P.R K.physical.green c.2 1 + (1-p)/(4*π) := by
      simp only [cylDiagFinitePart,sub_self,zero_div,add_zero]
    rw [h₁,(FiniteParts.fp_main_basepoint_indep K.radius K.physical.green c.2 K.north 1).1,B,hB]
    rfl
  rw [hb] at hd
  have hrc : Tendsto (recenter c) (𝓝[≠] c) (𝓝[≠] ((0:ℝ),c.2)) := by
    have h₀ : recenter c c = (0,c.2) := Prod.ext (add_neg_cancel c.1) rfl
    refine tendsto_nhdsWithin_iff.mpr ⟨Tendsto.mono_left ?_ nhdsWithin_le_nhds,?_⟩
    · rw [← h₀]
      exact (show Continuous (fun q : Cyl P.R => (q.1 + -c.1,q.2)) by fun_prop).tendsto c
    · filter_upwards [self_mem_nhdsWithin] with q hq h
      exact hq ((recenter c).injective (h.trans h₀.symm))
  have hs := P.matchSide_punctured a s hx
  have hn := hd.comp (hrc.comp hs)
  have hg : Tendsto (fun y => p * √(pFactor P.R ((P.matchSide a s y).1-c.1))) (𝓝[≠] x) (𝓝 p) := by
    have h₁ : Continuous (fun q : Cyl P.R => p * √(pFactor P.R (q.1-c.1))) := by
      unfold pFactor; fun_prop
    have h₂ := (h₁.tendsto c).comp (hs.mono_right nhdsWithin_le_nhds)
    simpa [pFactor,Function.comp_def] using h₂
  refine (hn.div hg hp.ne').congr' ?_
  have ho : ∀ᶠ y in 𝓝[≠] x, (P.matchSide a s y).1 ∈ Ioo ℓ (P.period/2-ℓ) :=
    ((continuous_fst.tendsto c).comp (hs.mono_right nhdsWithin_le_nhds)).eventually
      (isOpen_Ioo.mem_nhds hc)
  filter_upwards [ho] with y hy
  have hf : √((P.smoothFactor ℓ hℓ hT).f (P.clock x) * (P.smoothFactor ℓ hℓ hT).f (P.clock y)) =
      p * √(pFactor P.R ((P.matchSide a s y).1-c.1)) := by
    rw [P.matchSide_factor a hℓ hT s hc,P.matchSide_factor a hℓ hT s hy]
    have he : exp ((P.matchSide a s y).1/P.R) = p * pFactor P.R ((P.matchSide a s y).1-c.1) := by
      rw [pFactor,← exp_add,← add_div,add_sub_cancel]
    rw [he,← mul_assoc,sqrt_mul (by positivity),sqrt_mul_self hp.le]
  have he : P.flatPair a x y = EKernel P.R p ((P.matchSide a s y).1-c.1) (c.2:E)
      ((P.matchSide a s y).2:E) / (p * √(pFactor P.R ((P.matchSide a s y).1-c.1))) := by
    rw [flatPair,P.matchSide_place a s hz.2,P.matchSide_place a s (P.matchSide_arc a s hy hℓ),
      P.ray_dist,P.kernel_dilated]
    exact green_rescale _ _ _
  rw [he,P.ring_pair,hf,← sub_div,← P.matchSide_line a s]
  have hk : K.physical.green.kernel (0,c.2) (recenter c (P.matchSide a s y)) =
      K.C c (P.matchSide a s y) := (K.stationary c _).symm
  have ht : (recenter c (P.matchSide a s y)).1 = (P.matchSide a s y).1 - c.1 :=
    (sub_eq_add_neg _ _).symm
  change (EKernel P.R p (recenter c (P.matchSide a s y)).1 (c.2:E) ((P.matchSide a s y).2:E) -
    K.physical.green.kernel (0,c.2) (recenter c (P.matchSide a s y))) / _ = _
  rw [hk,ht]

/-- One period of the difference of the cubes, with the Euclidean cube on copy s. -/
def matchCube (K : Resolution P.R) (c q : Cyl P.R) : ℝ :=
  P.cubeGap K (if s then matchFlip P.period c else c) (if s then matchFlip P.period q else q)

theorem matchCube_integral (K : Resolution P.R) (hJ : P.J₁ = K.J) {c : Cyl P.R}
    (h₀ : 0 < (if s then matchFlip P.period c else c).1)
    (h₁ : (if s then matchFlip P.period c else c).1 < P.period/2) :
    IntegrableOn (P.matchCube s K c) P.box (cylMeasure P.R) ∧
    (∫ q in P.box, P.matchCube s K c q ∂cylMeasure P.R) =
      P.J (exp ((if s then matchFlip P.period c else c).1/P.R)) -
        ∫ z in P.shellᶜ, yukawaG ‖ray P.R (if s then matchFlip P.period c else c) - z‖ ^ 3 := by
  obtain ⟨hi,hv⟩ := P.balance K hJ h₀ h₁
  cases s
  · exact ⟨hi,hv⟩
  · have hz : ∀ᵐ q : Cyl P.R ∂cylMeasure P.R, q.1 ≠ 0 ∧ q.1 ≠ P.period := by
      have h : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ P.period := by
        have h (u : ℝ) : ∀ᵐ t : ℝ, t ≠ u := by simp [ae_iff]
        exact (h 0).and (h _)
      exact Measure.quasiMeasurePreserving_fst.ae h
    have hb : (matchFlip P.period ⁻¹' P.box : Set (Cyl P.R)) =ᵐ[cylMeasure P.R] P.box := by
      filter_upwards [hz] with q hq
      change (P.period - q.1 ∈ Ico 0 P.period ∧ True) ↔ (q.1 ∈ Ico 0 P.period ∧ True)
      have h1 := hq.1
      have h2 := hq.2
      constructor
      · rintro ⟨⟨h₃,h₄⟩,-⟩
        exact ⟨⟨by linarith,lt_of_le_of_ne (by linarith) h2⟩,trivial⟩
      · rintro ⟨⟨h₃,h₄⟩,-⟩
        have := lt_of_le_of_ne h₃ (Ne.symm h1)
        exact ⟨⟨by linarith,by linarith⟩,trivial⟩
    have hp := matchFlip_preserving (R := P.R) P.period
    have he := matchFlip_embedding (R := P.R) P.period
    constructor
    · have h := (hp.integrableOn_comp_preimage he).mpr hi
      exact h.congr_set_ae hb.symm
    · exact (setIntegral_congr_set hb.symm).trans
        ((hp.setIntegral_preimage_emb he (P.cubeGap K (matchFlip P.period c)) P.box).trans hv)

end Ordered.Charts.Physical
end
