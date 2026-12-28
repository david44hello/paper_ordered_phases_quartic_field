-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsProcess
public import Ordered.Proofs.RingModesChanging
public import Ordered.Proofs.ProfileRingAssembly
public import Ordered.Proofs.RingLoopFrameSpectrum
public import Ordered.Proofs.RingLoopFrameTimes

/-! Sections 22–23 at fixed ring count. The complexified ring pencil, the
real field of one time slice in the coordinates of the Gaussian product
space, and the folded periodic loop read in the same coordinates. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate Real
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude Pressure

abbrev Ring (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Entrywise complexification in the orthonormal ring coordinates. -/
def complexify {n : ℕ} (L : Radial n →ₗ[ℝ] Radial n) : Ring n →ₗ[ℂ] Ring n :=
  Matrix.toEuclideanLin (Matrix.of fun i j => ((L (EuclideanSpace.single j 1) i : ℝ) : ℂ))

variable {n : ℕ} {R b : ℝ}

theorem complexify_symmetric {L : Radial n →ₗ[ℝ] Radial n} (h : L.IsSymmetric) :
    (complexify L).IsSymmetric :=
  Spectrum.lift_symmetric h

theorem complexify_lower {L : Radial n →ₗ[ℝ] Radial n} (h : L.IsSymmetric) {c : ℝ}
    (hc : ∀ x : Radial n, c * ‖x‖^2 ≤ ⟪L x,x⟫_ℝ) (x : Ring n) :
    c * ‖x‖^2 ≤ (⟪x,complexify L x⟫_ℂ).re :=
  Spectrum.lift_lower hc x

/-- The ring pencil of the model, on the complex slice space. -/
def rings (hR : 0 < R) (hn : 2 ≤ n) : Rings (Ring n) where
  B := complexify (RingModes.B R n)
  D := complexify (RingModes.D R n)
  radius := R
  positive := hR
  hB := complexify_symmetric (B_symmetric hR hn)
  hD := complexify_symmetric (D_symmetric R n)
  mass x := by
    simpa only [one_mul] using complexify_lower (B_symmetric hR hn) (c := 1)
      (fun x => by simpa only [one_mul] using B_mass hR hn x) x
  angular x := by
    have h := complexify_lower (D_symmetric R n) (c := 1/R^2) (D_form hR hn) x
    rwa [one_div,inv_mul_eq_div] at h

theorem rank_eq (n : ℕ) : Module.finrank ℂ (Ring n) = Module.finrank ℝ (Radial n) := by simp

def level (n : ℕ) : Index (Ring n) ≃ Level n := finCongr (rank_eq n)
def site (n : ℕ) : Index (Ring n) ≃ Fin n := finCongr (by simp)

/-- The physical ring coordinates, as a basis indexed by Index. -/
def ringBasis (n : ℕ) : OrthonormalBasis (Index (Ring n)) ℂ (Ring n) :=
  (EuclideanSpace.basisFun (Fin n) ℂ).reindex (site n).symm

theorem rank_ne (hn : 2 ≤ n) : NeZero (Module.finrank ℂ (Ring n)) := ⟨by simp; omega⟩

/-- Complexification does not change the ordered eigenvalues. -/
theorem omega_eq (hR : 0 < R) (hn : 2 ≤ n) (k : ℤ) (i : Index (Ring n)) :
    (rings hR hn).omega k i = ((meridianData hR hn).band (level n i)).freq |(k:ℝ)| := by
  change √((rings hR hn).eigen k i) = √((meridianData hR hn).eig (level n i) |(k:ℝ)|)
  congr 1
  refine Spectrum.eigen_cast ((meridianData hR hn).symm |(k:ℝ)|) ((rings hR hn).symmetric k)
    ?_ (rank_eq n) i
  refine Eq.trans ?_ (Spectrum.lift_add_smul (RingModes.B R n) (RingModes.D R n) (|(k:ℝ)|^2)).symm
  rw [sq_abs]
  rfl

section Model
variable (P : Model n R b)

abbrev pencil := rings P.pos P.rings

def rate : OU.Rate :=
  letI := rank_ne P.rings
  (OU.enumeration (Ring n)).frequencies (pencil P)

/-- The numbering of the slice coordinates by the model's channels. -/
def channel : ℕ ≃ Channel n :=
  letI := rank_ne P.rings
  (OU.channels (Ring n)).trans (Equiv.prodCongr (Equiv.refl _) (level n))

theorem rate_eq (i : ℕ) : (rate P).ω i = P.omega (channel P i) := by
  let _ := rank_ne P.rings
  exact omega_eq P.pos P.rings (OU.channels (Ring n) i).1 (OU.channels (Ring n) i).2

theorem channel_raw (c : Channel n) :
    letI := rank_ne P.rings
    OU.channels (Ring n) ((channel P).symm c) = (c.1,(level n).symm c.2) := by
  let _ := rank_ne P.rings
  obtain ⟨i,rfl⟩ := (channel P).surjective c
  rw [Equiv.symm_apply_apply]
  exact Prod.ext rfl ((level n).symm_apply_apply _).symm

theorem channel_mate (c : Channel n) :
    letI := rank_ne P.rings
    OU.mate (Ring n) ((channel P).symm c) = (channel P).symm (-c.1,c.2) := by
  let _ := rank_ne P.rings
  apply (OU.channels (Ring n)).injective
  rw [OU.channel_mate,channel_raw,channel_raw]

/-- Real angular modes. Negative indices are the sines. -/
def angular (k : ℤ) (θ : ℝ) : ℝ :=
  if k = 0 then 1 else if 0 < k then √2 * Real.cos (k*θ) else √2 * Real.sin (-(k*θ))

theorem angular_zero (θ : ℝ) : angular 0 θ = 1 := ite_eq_left rfl

theorem angular_pos {k : ℤ} (h : 0 < k) (θ : ℝ) : angular k θ = √2 * Real.cos (k*θ) := by
  rw [angular,ite_eq_right h.ne',ite_eq_left h]

theorem angular_neg {k : ℤ} (h : 0 < k) (θ : ℝ) : angular (-k) θ = √2 * Real.sin (k*θ) := by
  rw [angular,ite_eq_right (neg_ne_zero.mpr h.ne'),ite_eq_right (by omega)]
  push_cast
  rw [neg_mul,neg_neg]

theorem angular_reflect (k : ℤ) (θ : ℝ) :
    angular k (-θ) = (if k < 0 then -1 else 1) * angular k θ := by
  unfold angular
  rcases lt_trichotomy k 0 with h|rfl|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · simp
  · simp [h,h.ne',not_lt.mpr h.le]

theorem angular_periodic (k : ℤ) : Function.Periodic (angular k) (2*π) := by
  intro θ
  unfold angular
  rw [mul_add,Real.sin_neg,Real.sin_neg,Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

theorem angular_measurable (k : ℤ) : Measurable (angular k) := by
  unfold angular
  split_ifs <;> fun_prop

def amplitude (c : Channel n) (i : Fin n) : ℝ :=
  ⟪P.data.x i,P.M.vec |(c.1:ℝ)| c.2⟫_ℝ / √(2*P.omega c)

theorem omega_opposite (k : ℤ) (j : Level n) : P.omega (-k,j) = P.omega (k,j) := by
  simp only [Model.omega,Int.cast_neg,abs_neg]

theorem amplitude_opposite (k : ℤ) (j : Level n) (i : Fin n) :
    amplitude P (-k,j) i = amplitude P (k,j) i := by
  simp only [amplitude,omega_opposite,Int.cast_neg,abs_neg]

/-- The slice field at the longitude cutoff l, in physical units. -/
def field (l : ℕ) (s : OU.State) (i : Fin n) (θ : ℝ) : ℝ :=
  ∑ c ∈ support n l, amplitude P c i * angular c.1 θ * s ((channel P).symm c)

theorem field_rotate (l : ℕ) (r : ℝ) (s : OU.State) (i : Fin n) (θ : ℝ) :
    letI := rank_ne P.rings
    field P l (OU.rotate (Ring n) r s) i θ = field P l s i (θ-r) := by
  let _ := rank_ne P.rings
  have hr (k : ℤ) (j : Level n) : OU.rotate (Ring n) r s ((channel P).symm (k,j)) =
      Real.cos (k*r) * s ((channel P).symm (k,j)) -
        Real.sin (k*r) * s ((channel P).symm (-k,j)) := by
    change Real.cos (((OU.channels (Ring n) ((channel P).symm (k,j))).1:ℝ)*r) * _ -
      Real.sin (((OU.channels (Ring n) ((channel P).symm (k,j))).1:ℝ)*r) *
        s (OU.mate (Ring n) ((channel P).symm (k,j))) = _
    rw [channel_raw,channel_mate]
    rfl
  rw [field,field,support,Finset.sum_product_right,Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j _ => Times.low_pair l fun k hk => ?_
  simp only [hr,amplitude_opposite,neg_neg]
  rcases hk.eq_or_lt with rfl|hk
  · simp [angular_zero]
  · simp only [angular_pos hk,angular_neg hk,mul_sub (k:ℝ),Real.cos_sub,Real.sin_sub,
      Int.cast_neg,neg_mul,Real.cos_neg,Real.sin_neg]
    ring

theorem field_reflect (l : ℕ) (s : OU.State) (i : Fin n) (θ : ℝ) :
    letI := rank_ne P.rings
    field P l (OU.reflect (Ring n) s) i θ = field P l s i (-θ) := by
  let _ := rank_ne P.rings
  refine Finset.sum_congr rfl fun c _ => ?_
  change _ * ((if (OU.channels (Ring n) ((channel P).symm c)).1 < 0 then -1 else 1) * _) = _
  rw [channel_raw,angular_reflect]
  ring

theorem field_periodic (l : ℕ) (s : OU.State) (i : Fin n) :
    Function.Periodic (field P l s i) (2*π) := by
  intro θ
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [angular_periodic]

theorem field_measurable (l : ℕ) :
    Measurable (fun p : OU.State × (Fin n × ℝ) => field P l p.1 p.2.1 p.2.2) := by
  refine Finset.measurable_fun_sum _ fun c _ => ?_
  have ha : Measurable (fun p : OU.State × (Fin n × ℝ) => amplitude P c p.2.1) :=
    (measurable_of_countable (amplitude P c)).comp measurable_snd.fst
  exact (ha.mul ((angular_measurable c.1).comp measurable_snd.snd)).mul
    ((measurable_pi_apply _).comp measurable_fst)

/-! The skeleton of a path at rational times, and its values at real times. -/

abbrev Skeleton := ℚ × ℕ → ℝ

def grid (m : ℕ) (t : ℝ) : ℚ := (⌊t*2^m⌋ : ℚ) / 2^m

theorem grid_error (m : ℕ) (t : ℝ) : |((grid m t : ℚ):ℝ) - t| ≤ (1/2:ℝ)^m := by
  have hp : 0 < (2:ℝ)^m := by positivity
  have h₁ := Int.floor_le (t*2^m)
  have h₂ := Int.lt_floor_add_one (t*2^m)
  have he : ((grid m t : ℚ):ℝ) - t = (⌊t*2^m⌋ - t*2^m) / 2^m := by
    rw [grid]
    push_cast
    field_simp
  rw [he,abs_div,abs_of_pos hp,div_pow,one_pow]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hp.le

/-- One version for all times, measurable jointly with the time. -/
def value (y : Skeleton) (t : ℝ) (i : ℕ) : ℝ := limUnder atTop (fun m => y (grid m t,i))

theorem value_measurable :
    Measurable (fun p : Skeleton × ℝ => value p.1 p.2) := by
  refine Measurable.of_eval fun i => ?_
  have hf (m : ℕ) : StronglyMeasurable (fun p : Skeleton × ℝ => p.1 (grid m p.2,i)) := by
    have h : Measurable (fun p : Skeleton × ℤ => p.1 ((p.2:ℚ)/2^m,i)) :=
      measurable_from_prod_countable_left fun j => measurable_pi_apply ((j:ℚ)/2^m,i)
    have hm : Measurable (fun p : Skeleton × ℝ => (p.1,⌊p.2*2^m⌋)) := by fun_prop
    exact (h.comp hm).stronglyMeasurable
  exact (StronglyMeasurable.limUnder (l := atTop) hf).measurable

theorem value_eq {y : Skeleton} {t : ℝ} {s : OU.State}
    (h : ∀ i, Tendsto (fun m => y (grid m t,i)) atTop (𝓝 (s i))) : value y t = s :=
  funext fun i => (h i).limUnder_eq

def clamp (a c t : ℝ) := max a (min c t)

theorem clamp_error (a c s t : ℝ) : |clamp a c s - clamp a c t| ≤ |s-t| := by
  have h : LipschitzWith 1 (clamp a c) := (LipschitzWith.id.const_min c).const_max a
  simpa [Real.dist_eq] using h.dist_le_mul s t

theorem clamp_grid (a c : ℝ) (m : ℕ) (t : ℝ) :
    |clamp a c (grid m t) - clamp a c t| ≤ (1/2:ℝ)^m :=
  (clamp_error a c _ t).trans (grid_error m t)

theorem clamp_mem {a c : ℝ} (h : a ≤ c) (t : ℝ) : clamp a c t ∈ Icc a c :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

/-- Restriction of the stationary line to [a,c]. -/
def lineRead (a c : ℝ) (ω : Ordered.RingModes.Noise.Path) : Skeleton :=
  fun p => OU.coord (rate P) (clamp a c p.1) p.2 ω

theorem lineRead_measurable (a c : ℝ) : Measurable (lineRead P a c) :=
  Measurable.of_eval fun _ => OU.meas _ _ _

theorem line_value {a c : ℝ} (h : a ≤ c) (t : ℝ) :
    ∀ᵐ ω ∂Ordered.RingModes.Noise.law, value (lineRead P a c ω) t = OU.x (rate P) (clamp a c t) ω := by
  filter_upwards [ae_all_iff.mpr fun i => Times.line_limit (rate P) i
    (fun m => clamp_grid a c m t)] with ω hω
  exact value_eq hω

variable {P}

/-- The loop at one time, in standardized cosine and sine coordinates. -/
def loopState (Z : Oscillators P (1*b)) (z : Z.Ω) (t : ℝ) : OU.State := fun m =>
  let c := channel P m
  √(2*P.omega c) *
    (if c.1 = 0 then Z.X c z t
      else if 0 < c.1 then (Z.X c z t + Z.X (-c.1,c.2) z t) / √2
      else (Z.X (-c.1,c.2) z t - Z.X c z t) / √2)

theorem loopState_measurable (Z : Oscillators P (1*b)) :
    Measurable (fun p : Z.Ω × ℝ => loopState Z p.1 p.2) := by
  refine Measurable.of_eval fun m => ?_
  have h (c : Channel n) : Measurable (fun p : Z.Ω × ℝ => Z.X c p.1 p.2) := Z.joint c
  unfold loopState
  apply Measurable.const_mul
  split_ifs
  · exact h _
  · exact ((h _).add (h _)).div_const _
  · exact ((h _).sub (h _)).div_const _

theorem loopState_limit (Z : Oscillators P (1*b)) {z : Z.Ω} {u : ℕ → ℝ} {t : ℝ}
    (h : ∀ c, Tendsto (fun m => Z.X c z (u m)) atTop (𝓝 (Z.X c z t))) (i : ℕ) :
    Tendsto (fun m => loopState Z z (u m) i) atTop (𝓝 (loopState Z z t i)) := by
  unfold loopState
  apply Tendsto.const_mul
  split_ifs
  · exact h _
  · exact ((h _).add (h _)).div_const _
  · exact ((h _).sub (h _)).div_const _

/-- At one fixed time all coordinates of the loop are limits along the grid. -/
theorem loop_limit (Z : Oscillators P (1*b)) {u : ℕ → ℝ} {t : ℝ}
    (hr : ∀ m, u m ∈ Icc 0 (1*b)) (ht : t ∈ Icc 0 (1*b)) (hu : ∀ m, |u m - t| ≤ (1/2:ℝ)^m) :
    ∀ᵐ z ∂Z.μ, ∀ i, Tendsto (fun m => loopState Z z (u m) i) atTop (𝓝 (loopState Z z t i)) := by
  filter_upwards [ae_all_iff.mpr fun c =>
    Times.circle_limit Z (mul_pos one_pos P.period) c hr ht hu] with z hz
  exact loopState_limit Z hz

/-- The cutoff loop field is the slice field of the loop state, pointwise. -/
theorem loop_field (Z : Oscillators P (1*b)) (l : ℕ) (z : Z.Ω) (x : Labels n b) :
    Z.field l z x = field P l (loopState Z z (P.data.time x)) x.1 (P.data.angle x) := by
  rw [Oscillators.field,field,support,Finset.sum_product_right,Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j _ => Times.low_pair l fun k hk => ?_
  have hq : √(2*P.omega (k,j)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos two_pos (P.omega_pos _))).ne'
  have ha : ⟪P.data.x x.1,P.M.vec |(k:ℝ)| j⟫_ℝ =
      amplitude P (k,j) x.1 * √(2*P.omega (k,j)) := (div_mul_cancel₀ _ hq).symm
  have hθ : x.2.2.val = P.data.angle x := rfl
  have h2 : √(2:ℝ) ≠ 0 := by positivity
  simp only [Oscillators.mode,Model.coeff,loopState,Equiv.apply_symm_apply,amplitude_opposite,
    omega_opposite,neg_neg,one_mul,Int.cast_neg,abs_neg,ha,hθ]
  rcases hk.eq_or_lt with rfl|hk
  · simp only [neg_zero,angular_zero,trig,Int.cast_zero,zero_mul,Real.cos_zero,Real.sin_zero,
      ite_true]
    ring
  · rw [ite_eq_right hk.ne',ite_eq_left hk,ite_eq_right (neg_ne_zero.mpr hk.ne'),
      ite_eq_right (show ¬ 0 < -k by omega),angular_pos hk,angular_neg hk]
    simp only [trig,Int.cast_neg,neg_mul,Real.cos_neg,Real.sin_neg]
    field_simp
    ring

/-- The outward and the reversed return half, both on [0,b/2]. -/
def outward (Z : Oscillators P (1*b)) (z : Z.Ω) : Skeleton :=
  fun p => loopState Z z (clamp 0 (b/2) p.1) p.2
def inward (Z : Oscillators P (1*b)) (z : Z.Ω) : Skeleton :=
  fun p => loopState Z z (b - clamp 0 (b/2) p.1) p.2

theorem loopState_at (Z : Oscillators P (1*b)) (t : ℝ) (i : ℕ) :
    Measurable (fun z => loopState Z z t i) :=
  (measurable_pi_apply i).comp
    ((loopState_measurable Z).comp (measurable_id.prodMk measurable_const))

theorem outward_measurable (Z : Oscillators P (1*b)) : Measurable (outward Z) :=
  Measurable.of_eval fun _ => loopState_at Z _ _
theorem inward_measurable (Z : Oscillators P (1*b)) : Measurable (inward Z) :=
  Measurable.of_eval fun _ => loopState_at Z _ _

variable (P) in
include P in
theorem half_mem (t : ℝ) : clamp 0 (b/2) t ∈ Icc 0 (1*b) := by
  have hb := P.period
  obtain ⟨h₁,h₂⟩ := clamp_mem (show 0 ≤ b/2 by positivity) t
  exact ⟨h₁,by linarith⟩

theorem outward_value (Z : Oscillators P (1*b)) (t : ℝ) :
    ∀ᵐ z ∂Z.μ, value (outward Z z) t = loopState Z z (clamp 0 (b/2) t) := by
  filter_upwards [loop_limit Z (fun m => half_mem P (grid m t)) (half_mem P t)
    (fun m => clamp_grid 0 (b/2) m t)] with z hz
  exact value_eq hz
theorem inward_value (Z : Oscillators P (1*b)) (t : ℝ) :
    ∀ᵐ z ∂Z.μ, value (inward Z z) t = loopState Z z (b - clamp 0 (b/2) t) := by
  have hr (t : ℝ) : b - clamp 0 (b/2) t ∈ Icc 0 (1*b) := by
    obtain ⟨h₁,h₂⟩ := half_mem P t
    exact ⟨by linarith,by linarith⟩
  filter_upwards [loop_limit Z (fun m => hr (grid m t)) (hr t) (fun m => by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact clamp_grid 0 (b/2) m t)] with z hz
  exact value_eq hz

end Model
end Ordered.RingLoop
end
