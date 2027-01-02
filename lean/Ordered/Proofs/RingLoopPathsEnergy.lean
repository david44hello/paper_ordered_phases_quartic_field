-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWiener
public import Ordered.Proofs.RingLoopPathsAction

/-! Sections 22–23. The interacting line weight, with the pressure factor
of each interval, as an invariant multiplicative family of weights. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace Ordered.RingLoop.Paths
open MeridianApprox MeridianApprox.FreeIntervals RingModes RingModes.Noise SlabTransfer Angular
open MeridianDensity MeridianDensity.Rings LineOperator
open OU (Rate State History)

variable {n : ℕ} {R b : ℝ} {P : Model n R b} [NeZero (Module.finrank ℂ (Ring n))]
  {T : OU.Transform (pencil P) (ringBasis n)} {V : ℝ → Energy T.S}

/-- Midpoint weights as functions of the whole path. -/
def sampled (V : ℝ → Energy T.S) (s e : ℝ) (m : ℕ) (h : History) : ℝ :=
  Real.exp (-∑ i ∈ Finset.range (m+1), FreeIntervals.width s e m *
    potential (V (mid s (FreeIntervals.width s e m) i)) (fun j => h (mid s (FreeIntervals.width s e m) i,j)))

theorem sampled_whole (V : ℝ → Energy T.S) (s e : ℝ) (m : ℕ) (ω : Path) :
    sampled V s e m (whole (rate P) ω) = weights (T.F.density V) s e m ω := rfl

theorem sampled_meas (V : ℝ → Energy T.S) (s e : ℝ) (m : ℕ) : Measurable (sampled V s e m) := by
  refine (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
    ((measurable_potential (V _)).comp (Measurable.of_eval fun j => ?_))).neg.exp
  exact measurable_pi_apply (mid s (FreeIntervals.width s e m) i,j)

theorem sampled_hold (V : ℝ → Energy T.S) {s e : ℝ} (h : s < e) (m : ℕ) (x : History) :
    sampled V s e m (hold (fun t => max s (min e t)) x) = sampled V s e m x := by
  unfold sampled
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  have hm := mid_mem h (Finset.mem_range.mp hi)
  have he : max s (min e (mid s (FreeIntervals.width s e m) i)) = mid s (FreeIntervals.width s e m) i := by
    rw [min_eq_right hm.2,max_eq_right hm.1]
  simp only [hold,he]

theorem sampled_turn (V : ℝ → Energy T.S) (s e : ℝ) (m : ℕ) (θ : Angle) :
    sampled V s e m ∘ turnAll (Ring n) θ =ᵐ[law.map (whole (rate P))] sampled V s e m := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hp (t : ℝ) : ∀ᵐ x ∂law.map (whole (rate P)),
      potential (V t) (fun j => turnAll (Ring n) (r : Angle) x (t,j)) =
        potential (V t) (fun j => x (t,j)) := by
    filter_upwards [(whole_slice (rate P) t).quasiMeasurePreserving.ae ((V t).invariant r)] with x hx
    change potential (V t) (turn (Ring n) (r : Angle) fun j => x (t,j)) = _
    rw [turn_coe]
    exact hx
  filter_upwards [ae_all_iff.mpr fun i : ℕ => hp (mid s (FreeIntervals.width s e m) i)] with x hx
  change Real.exp _ = Real.exp _
  congr 2
  exact Finset.sum_congr rfl fun i _ => congrArg (FreeIntervals.width s e m * ·) (hx i)

variable (D : Profile law (T.F.density V))

/-- A version of the limiting weight as an invariant function of the path. -/
theorem weight_function {s e : ℝ} (h : s < e) :
    ∃ G : History → ℝ, Measurable G ∧
      D.weight s e =ᵐ[law] G ∘ hold (fun t => max s (min e t)) ∘ whole (rate P) ∧
      (∀ x, G (hold (fun t => max s (min e t)) x) = G x) ∧
      ∀ θ, G ∘ turnAll (Ring n) θ =ᵐ[law.map (whole (rate P))] G := by
  obtain ⟨k,_,ha⟩ := (D.inMeasure h).exists_seq_tendsto_ae
  let G := fun x => limUnder atTop (fun j => sampled V s e (k j) x)
  have hG : Measurable G := (StronglyMeasurable.limUnder (l := atTop)
    (f := fun j => sampled V s e (k j)) fun j => (sampled_meas V s e (k j)).stronglyMeasurable).measurable
  have hh (x) : G (hold (fun t => max s (min e t)) x) = G x := by
    unfold G
    simp only [sampled_hold V h]
  refine ⟨G,hG,?_,hh,fun θ => ?_⟩
  · filter_upwards [ha] with ω hω
    change _ = G (hold _ (whole (rate P) ω))
    rw [hh]
    exact (Tendsto.limUnder_eq hω).symm
  · filter_upwards [ae_all_iff.mpr fun j => sampled_turn (P := P) V s e (k j) θ] with x hx
    exact congrArg (limUnder atTop) (funext fun j => hx j)

theorem weight_meas (s e : ℝ) : Measurable (D.weight s e) :=
  (Lp.stronglyMeasurable (D.integral s e)).measurable.neg.exp

variable (tr : Pressure.Traces) (r : ℝ)

def normal (s e : ℝ) (p : State × State) : ℝ :=
  if h : s < e then tr.weight r s e * T.F.kernel D h p else 0

theorem normal_eq {s e : ℝ} (h : s < e) :
    normal D tr r s e = fun p => tr.weight r s e * T.F.kernel D h p := by
  funext p
  exact dite_eq_left h

theorem normal_represents {s e : ℝ} (h : s < e) :
    Represents (normal D tr r s e) ((tr.weight r s e : ℂ) • T.F.U D s e) := by
  have hk := T.F.represents D h
  have hw := (tr.weight_pos r s e).le
  rw [normal_eq D tr r h]
  have he (u v : H OU.μ) : form (fun p => tr.weight r s e * T.F.kernel D h p) u v =
      fun p => (tr.weight r s e : ℂ) * form (T.F.kernel D h) u v p := by
    funext p
    simp only [form,Complex.ofReal_mul,mul_assoc]
  refine ⟨measurable_const.mul hk.meas,fun p => mul_nonneg hw (hk.nonneg p),fun u v => ?_,
    fun u v => ?_⟩
  · rw [he]
    exact (hk.integrable u v).const_mul _
  · rw [he,integral_const_mul,hk.matrix,Pressure.clm_smul_apply,inner_smul_right]

theorem normal_mem {s e : ℝ} (h : s < e) : MemLp (normal D tr r s e) 2 (OU.μ.prod OU.μ) := by
  rw [normal_eq D tr r h]
  exact (T.F.kernel_mem D h).const_mul _

theorem normal_joint {s e : ℝ} (h : s < e) :
    (law.withDensity (fun ω => ENNReal.ofReal (tr.weight r s e * D.weight s e ω))).map
      (fun ω => (OU.x (rate P) s ω,OU.x (rate P) e ω)) =
      (OU.μ.prod OU.μ).withDensity (fun p => ENNReal.ofReal (normal D tr r s e p)) := by
  have hw := (tr.weight_pos r s e).le
  let c := ENNReal.ofReal (tr.weight r s e)
  have hj := (T.F.law h).law (D.exactWeight h)
  have hk := (T.F.represents D h).meas
  have h₁ : (fun ω => ENNReal.ofReal (tr.weight r s e * D.weight s e ω)) =
      c • fun ω => ENNReal.ofReal (D.weight s e ω) := funext fun _ => ENNReal.ofReal_mul hw
  have h₂ : (fun p => ENNReal.ofReal (normal D tr r s e p)) =
      c • fun p => ENNReal.ofReal (T.F.kernel D h p) := by
    rw [normal_eq D tr r h]
    exact funext fun _ => ENNReal.ofReal_mul hw
  rw [h₁,h₂,withDensity_smul _ (weight_meas D s e).ennreal_ofReal,
    withDensity_smul _ hk.ennreal_ofReal,Measure.map_smul]
  · exact congrArg (c • ·) hj
  · exact ((OU.x_meas _ s).prodMk (OU.x_meas _ e)).aemeasurable

/-- The interacting line, with the pressure of each interval removed. -/
def lineWeights : Weights P where
  N s e ω := ENNReal.ofReal (tr.weight r s e * D.weight s e ω)
  k := normal D tr r
  meas s e := (measurable_const.mul (weight_meas D s e)).ennreal_ofReal
  between s e h := by
    obtain ⟨G,hG,he,_⟩ := weight_function D h
    refine ⟨fun x => ENNReal.ofReal (tr.weight r s e * G x),
      (measurable_const.mul hG).ennreal_ofReal,?_⟩
    filter_upwards [he] with ω hω
    rw [hω]
    rfl
  mul s t e hs ht := by
    filter_upwards [D.multiplicative s t e] with ω hω
    have hp : 0 ≤ tr.weight r s t * D.weight s t ω :=
      mul_nonneg (tr.weight_pos r s t).le (Real.exp_pos _).le
    rw [hω,← tr.weight_mul r s t e,Pi.mul_apply,Pi.mul_apply,← ENNReal.ofReal_mul hp]
    congr 1
    ring
  kernel s e := by
    by_cases h : s < e
    · exact (normal_represents D tr r h).meas
    · have : normal D tr r s e = 0 := funext fun p => dite_eq_right h
      rw [this]
      exact measurable_zero
  nonneg s e p := by
    by_cases h : s < e
    · exact (normal_represents D tr r h).nonneg p
    · exact le_of_eq (show normal D tr r s e p = 0 from dite_eq_right h).symm
  joint s e h := normal_joint D tr r h
  finite s e h := by
    have hi := ((D.mem_weight h le_rfl (by norm_num)).integrable le_rfl).const_mul (tr.weight r s e)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω =>
      mul_nonneg (tr.weight_pos r s e).le (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top

theorem lineWeights_ne (s e : ℝ) (ω : Path) : (lineWeights D tr r).N s e ω ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (mul_pos (tr.weight_pos r s e) (Real.exp_pos _))).ne'

theorem lineWeights_spun : (lineWeights D tr r).Spun (Ring n) := by
  intro s e h
  obtain ⟨G,hG,he,hh,hi⟩ := weight_function D h
  refine ⟨fun x => ENNReal.ofReal (tr.weight r s e * G x),
    (measurable_const.mul hG).ennreal_ofReal,?_,fun θ => ?_⟩
  · filter_upwards [he] with ω hω
    change ENNReal.ofReal (tr.weight r s e * D.weight s e ω) = _
    rw [hω]
    change ENNReal.ofReal (_ * G (hold _ (whole (rate P) ω))) = _
    rw [hh]
    rfl
  · filter_upwards [hi θ] with x hx
    exact congrArg (fun y => ENNReal.ofReal (tr.weight r s e * y)) hx

theorem rate_mate (i : ℕ) : (rate P).ω (OU.mate (Ring n) i) = (rate P).ω i := by
  change (pencil P).omega (OU.channels (Ring n) (OU.mate (Ring n) i)).1
    (OU.channels (Ring n) (OU.mate (Ring n) i)).2 = (pencil P).omega _ _
  rw [OU.channel_mate]
  simp only [Rings.omega,Rings.eigen,Rings.pencil,Int.cast_neg,neg_sq]
  rfl

end Ordered.RingLoop.Paths
end
