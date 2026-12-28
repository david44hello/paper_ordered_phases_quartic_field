-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWeight
public import Ordered.Proofs.ProfileRingChoice

/-! Section 23. The reflected partitions of the constructed transfer are the
traces of the actual loops, for the rising profile on the full period and
for each constant profile on the half period. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate Real
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude Pressure Thermal

section General
variable {n : ℕ} {R b c : ℝ} (P : Model n R b) {C : Couplings R}

theorem variance_measurable (m : ℕ) :
    Measurable (fun x : Labels n b => P.M.contVariance m (P.data.x x.1)) :=
  (measurable_of_countable (fun i => P.M.contVariance m (P.data.x i))).comp measurable_fst

/-- The slice data only depend on the radius and the ring count. -/
theorem sharp_transfer (Q : Model n R c) {T : Transform P}
    (Y : letI := rank_ne P.rings; C.Data T.S) (h : Sharp P Y) :
    Sharp (T := (show Transform Q from T)) Q Y := h

/-- The full cube of a constant coupling. -/
theorem cube_constant (x : ℝ) (i : Fin n) :
    P.M.contJ (RingModes.probe R) (Charts.Latitude.weight R) (fun _ => x) i =
      x * P.Jc unitWeight i 0 := by
  have hr (k : ℤ) (t : ℝ) (y z : Radial n) :
      P.M.weightedLine unitWeight y z 0 k t = P.M.contLine k t y z := by
    rw [Meridian.weightedLine,Weight.root]
    change (1:ℝ) ^ _ * _ = _
    rw [Real.one_rpow,one_mul]
  rw [Model.Jc,Meridian.lineWeighted,Meridian.contJ,mul_left_comm]
  refine congrArg (2*π * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : P.M.weightedLine unitWeight (P.data.x i) (P.data.x j) 0 =
      fun k t => P.M.contLine k t (P.data.x i) (P.data.x j) := by
    funext k t
    exact hr k t _ _
  rw [he]
  change Charts.Latitude.weight R j * x * _ = x * (Charts.Latitude.weight R j * _)
  rw [mul_comm (Charts.Latitude.weight R j) x,mul_assoc]
  rfl

/-- Coefficients of a constant profile. -/
def constantCoefficients (C : Couplings R) (x : ℝ) : Coefficients (Labels n b) where
  L _ := P.data.vol * (C.lam*x)
  J y := C.lam*x*P.Jc unitWeight y.1 0
  d _ := P.data.vol * (2*C.quadratic x)
  ml := measurable_const
  mj := (measurable_of_countable (fun i => C.lam*x*P.Jc unitWeight i 0)).comp measurable_fst
  md := measurable_const

theorem constant_follows (C : Couplings R) (x : ℝ) :
    Follows P C (fun _ => x) (constantCoefficients P C x) := ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem constant_bounded (C : Couplings R) (x : ℝ) :
    ∃ A, (constantCoefficients P C x).Bounded (P.data.vol * (C.lam*x)) A := by
  let J := ∑ i, |C.lam*x*P.Jc unitWeight i 0|
  refine ⟨max (P.data.vol * (C.lam*x)) (max J |P.data.vol * (2*C.quadratic x)|),fun t => ?_⟩
  refine ⟨⟨le_rfl,le_max_left _ _⟩,le_max_of_le_right (le_max_of_le_left ?_),
    le_max_of_le_right (le_max_right _ _)⟩
  exact Finset.single_le_sum (f := fun i => |C.lam*x*P.Jc unitWeight i 0|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ t.1)

/-- A constant model has the interaction of its constant coefficients. -/
theorem constant_weight (Z : Oscillators P (1*b)) {x : ℝ} (hL : ∀ i, P.L i = C.lam*x)
    (hd : ∀ i, P.d i = 2*C.quadratic x) :
    ((constantCoefficients P C x).law P.labels (Z.sites one_pos) (variance_measurable P)).weight =
      Z.interaction.weight := by
  have hp (l : ℕ) (z : Z.Ω) (y : Labels n b) :
      (constantCoefficients P C x).point (Z.sites one_pos) l z y = Z.polynomial l z y := by
    have hj : P.M.contJ (RingModes.probe R) (Charts.Latitude.weight R) P.L y.1 =
        C.lam*x*P.Jc unitWeight y.1 0 := by
      rw [← cube_constant P]
      exact congrArg (fun L => P.M.contJ _ _ L y.1) (funext hL)
    rw [Oscillators.polynomial,hj,hL,hd,one_mul]
    rfl
  have hc (l : ℕ) (z : Z.Ω) :
      (constantCoefficients P C x).integral P.labels (Z.sites one_pos) l z = Z.cut l z :=
    integral_congr_ae (ae_of_all _ (hp l z))
  have hv (z : Z.Ω) : ((constantCoefficients P C x).law P.labels (Z.sites one_pos)
      (variance_measurable P)).V z = Z.interaction.V z :=
    congrArg (limUnder atTop) (funext fun l => hc l z)
  exact integral_congr_ae (ae_of_all _ fun z => congrArg (fun r => Real.exp (-r)) (hv z))

theorem constant_partition (Q : Model n R c) {T : Transform P}
    (Y : letI := rank_ne P.rings; C.Data T.S) (hY : Sharp P Y) {a : ℝ}
    (hL : ∀ i, Q.L i = C.lam*Couplings.dilation R a)
    (hd : ∀ i, Q.d i = 2*C.quadratic (Couplings.dilation R a)) (h : 0 < c/2) :
    letI := rank_ne P.rings
    T.F.reflectedPartition ((Y.mixture.regular T.F).frozen a) h =
      circleZ Q.M.band c Q.firstLoop.Y := by
  let := rank_ne P.rings
  let Z := Noise.brownian.ensemble Q (mul_pos one_pos Q.period)
  obtain ⟨A,hA⟩ := constant_bounded Q C (Couplings.dilation R a)
  have hx : 0 < Couplings.dilation R a := zero_lt_one.trans_le (Couplings.dilation_mem R a).1
  have he := partition_loop (P := Q) (T := T) Y (sharp_transfer P Q Y hY) Z
    (mul_pos Q.volume_pos (mul_pos C.positive hx)) hA (constant_follows Q C _) h
    (s := fun _ => a) continuous_const (fun _ _ => ⟨rfl,rfl⟩) (variance_measurable Q)
    ((Y.mixture.regular T.F).frozen a)
  refine he.trans ?_
  rw [circleZ,circleZ,constant_weight Q Z hL hd]
  rfl

end General

section Annular
open Profile.Annular
variable {R lam mu : ℝ} {B : Profile.Budget} {n : ℕ} (K : Profile.Kernel R B) (hn : 2 ≤ n)
  (hl : 0 < lam) {C : Couplings R} (hlam : C.lam = lam)
  (hq : ∀ x, C.quadratic x = d K lam mu x / 2)
include hlam hq

theorem varying_follows :
    let P := model K hn hl mu
    Follows P C (clipped R)
      (P.varyingLimit (variableMass K hl mu) false (fine_full P.pos)) := by
  intro P
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [hlam]; rfl
  · rw [hlam]; rfl
  · rw [hq,mul_div_cancel₀ _ (two_ne_zero' ℝ)]; rfl

omit hlam hq in
theorem clipped_half {t : ℝ} (ht : t ∈ Icc 0 (Collars.period R / 2)) :
    clipped R t = Couplings.dilation R t ∧ clipped R (Collars.period R - t) = clipped R t := by
  have h := ht.2
  unfold Collars.period at h
  constructor
  · have hm : min t (2*halfTime R - t) = t := min_eq_left (by linarith)
    rw [clipped,Couplings.dilation,Pressure.profile,hm]
  · unfold clipped Pressure.profile Collars.period
    rw [sub_sub_cancel,min_comm (2*halfTime R - t) t]

theorem rising_partition {T : Transform (model K hn hl mu)}
    (Y : letI := rank_ne (model K hn hl mu).rings; C.Data T.S) (hY : Sharp (model K hn hl mu) Y)
    (h : 0 < halfTime R) :
    letI := rank_ne (model K hn hl mu).rings
    T.F.reflectedPartition (Y.mixture.regular T.F).profile h = trace K hn hl mu := by
  let P := model K hn hl mu
  let := rank_ne P.rings
  let V := variableMass K hl mu
  let Z := Noise.brownian.ensemble P (mul_pos one_pos P.period)
  have hc : halfTime R = Collars.period R / 2 := by unfold Collars.period; ring
  have cut {e : ℝ} (he : halfTime R = e) (h' : 0 < e) :
      T.F.reflectedPartition (Y.mixture.regular T.F).profile h =
        T.F.reflectedPartition (Y.mixture.regular T.F).profile h' := by
    subst he
    rfl
  rw [cut hc (hc ▸ h)]
  exact partition_loop Y hY Z (mul_pos P.volume_pos V.positive)
    (P.limit_budget V false (fine_full P.pos)) (varying_follows K hn hl hlam hq) (hc ▸ h)
    (s := id) continuous_id (fun t ht => clipped_half ht) (variance_measurable P)
    (Y.mixture.regular T.F).profile

variable {D : Traces}

/-- Both scalar identities for the actual traces. -/
theorem identified_partitions (hi : Identified K hn hl mu D) {T : Transform (model K hn hl mu)}
    (Y : letI := rank_ne (model K hn hl mu).rings; C.Data T.S) (hY : Sharp (model K hn hl mu) Y)
    (hR : 0 < R) :
    letI := rank_ne (model K hn hl mu).rings
    T.Partitions Y D hR := by
  let P := model K hn hl mu
  let := rank_ne P.rings
  refine ⟨(rising_partition K hn hl hlam hq Y hY _).trans hi.varying.symm,fun a ha => ?_⟩
  have hx := rise_mem hR ha
  have he := Couplings.on_arc hR ha
  rw [(hi.constant _ hx).1]
  refine constant_partition P (profileModel K hn hl mu hx) Y hY (fun j => ?_) (fun j => ?_) _
  · rw [he,hlam]; rfl
  · rw [he,hq,mul_div_cancel₀ _ (two_ne_zero' ℝ)]; rfl

end Annular

end Ordered.RingLoop
end
