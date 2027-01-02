-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopGlueLoop
public import Ordered.Proofs.RingLoopGlueDensity

/-! Section 22, sewing. The values of the free loop at times 0 and b/2 have
the squared free line density divided by the product of all channel
normalizations. The sum and difference coordinates of each channel carry the
variances (1+r)/(1-r) and (1-r)/(1+r). -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open Set hiding diagonal
open scoped ENNReal NNReal Topology
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude Pressure
open LineOperator.Oscillator

section Diagonal
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x y : ℕ → Ω → ℝ} {p q : ℕ → ℝ}

omit [IsProbabilityMeasure μ] in
theorem diagonal_gaussian (hg : IsGaussianProcess (Sum.elim x y) μ) :
    IsGaussianProcess (diagonal x y) μ := by
  apply Cut.combine hg
  intro k
  refine ⟨.inl (k/2),.inr (k/2),.inl (k/2),(√2)⁻¹,(√2)⁻¹ * sign k,0,fun ω => ?_⟩
  change (√2)⁻¹ * (x (k/2) ω + sign k * y (k/2) ω) =
    (√2)⁻¹ * x (k/2) ω + (√2)⁻¹ * sign k * y (k/2) ω + 0 * x (k/2) ω
  ring

theorem diagonal_cov (hg : IsGaussianProcess (Sum.elim x y) μ)
    (hx : ∀ i j, cov[x i,x j; μ] = if i = j then p i else 0)
    (hy : ∀ i j, cov[y i,y j; μ] = if i = j then p i else 0)
    (hxy : ∀ i j, cov[x i,y j; μ] = if i = j then q i else 0) (k l : ℕ) :
    cov[diagonal x y k,diagonal x y l; μ] =
      if k = l then p (k/2) + sign k * q (k/2) else 0 := by
  have h₁ (i) : MemLp (x i) 2 μ := (hg.hasGaussianLaw_eval (.inl i)).memLp_two
  have h₂ (i) : MemLp (y i) 2 μ := (hg.hasGaussianLaw_eval (.inr i)).memLp_two
  have hyx (i j) : cov[y i,x j; μ] = if j = i then q j else 0 := by rw [covariance_comm,hxy]
  have ht : (√2)⁻¹ * (√2)⁻¹ = (1:ℝ)/2 := by
    rw [← mul_inv,Real.mul_self_sqrt (by norm_num),one_div]
  have hs (i : ℕ) : sign i * sign i = 1 := by unfold sign; split <;> norm_num
  have he (i : ℕ) : diagonal x y i =
      fun ω => (√2)⁻¹ * x (i/2) ω + ((√2)⁻¹ * sign i) * y (i/2) ω := by
    funext ω
    change (√2)⁻¹ * (x (i/2) ω + sign i * y (i/2) ω) = _
    ring
  rw [he,he,cov_four (h₁ _) (h₂ _) (h₁ _) (h₂ _),hx,hy,hxy,hyx]
  by_cases e : k = l
  · subst l
    simp only [ite_true]
    linear_combination (p (k/2) * (1 + sign k * sign k) + 2 * sign k * q (k/2)) * ht +
      p (k/2) / 2 * hs k
  rw [ite_eq_right e]
  by_cases eq : k/2 = l/2
  · have hl : sign l = -sign k := by
      unfold sign
      split <;> split <;> first | omega | norm_num
    simp only [eq,ite_true,hl]
    linear_combination -(p (l/2) * (√2)⁻¹ * (√2)⁻¹) * hs k
  · simp [eq,Ne.symm eq]

theorem diagonal_independent (hg : IsGaussianProcess (Sum.elim x y) μ)
    (hx : ∀ i j, cov[x i,x j; μ] = if i = j then p i else 0)
    (hy : ∀ i j, cov[y i,y j; μ] = if i = j then p i else 0)
    (hxy : ∀ i j, cov[x i,y j; μ] = if i = j then q i else 0) :
    iIndepFun (diagonal x y) μ := by
  refine iIndepFun_iff_finset.mpr fun I => ?_
  have hh : HasGaussianLaw (fun z i => I.restrict (diagonal x y) i z) μ :=
    (diagonal_gaussian hg).hasGaussianLaw I
  apply hh.iIndepFun_of_covariance_eq_zero
  intro i j hij
  change cov[diagonal x y i.val,diagonal x y j.val; μ] = 0
  rw [diagonal_cov hg hx hy hxy,ite_eq_right (fun he => hij (Subtype.ext he))]

theorem diagonal_law (hg : IsGaussianProcess (Sum.elim x y) μ)
    (h₁ : ∀ i, (∫ ω, x i ω ∂μ) = 0) (h₂ : ∀ i, (∫ ω, y i ω ∂μ) = 0)
    (hx : ∀ i j, cov[x i,x j; μ] = if i = j then p i else 0)
    (hy : ∀ i j, cov[y i,y j; μ] = if i = j then p i else 0)
    (hxy : ∀ i j, cov[x i,y j; μ] = if i = j then q i else 0) (k : ℕ) :
    μ.map (diagonal x y k) = gaussianReal 0 (p (k/2) + sign k * q (k/2)).toNNReal := by
  have hk := (diagonal_gaussian hg).hasGaussianLaw_eval k
  have i₁ : Integrable (x (k/2)) μ := (hg.hasGaussianLaw_eval (.inl (k/2))).integrable
  have i₂ : Integrable (y (k/2)) μ := (hg.hasGaussianLaw_eval (.inr (k/2))).integrable
  have hm : (∫ ω, diagonal x y k ω ∂μ) = 0 := by
    change (∫ ω, (√2)⁻¹ * (x (k/2) ω + sign k * y (k/2) ω) ∂μ) = 0
    rw [integral_const_mul,integral_add i₁ (i₂.const_mul (sign k)),integral_const_mul,h₁,h₂]
    ring
  rw [hk.map_eq_gaussianReal,hm,← covariance_self hk.aemeasurable,
    diagonal_cov hg hx hy hxy,ite_eq_left rfl]

end Diagonal

/-- The two loop variances are the squared-density shifts of the line correlation. -/
theorem ends_variance {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Cut.ring w h 0 + s * Cut.ring w h h = (1+s*Real.exp (-h*w))/(1-s*Real.exp (-h*w)) := by
  have hr : Real.exp (-h*w) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hp := Real.exp_pos (-h*w)
  have he : Real.exp (w*h) = (Real.exp (-h*w))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hn : Real.exp (-(w*h)) = Real.exp (-h*w) := by congr 1; ring
  rw [Cut.ring,Cut.ring,sub_zero,sub_self,mul_zero,Real.cosh_zero,Real.cosh_eq,Real.sinh_eq,he,hn]
  generalize Real.exp (-h*w) = r at hr hp
  have h₁ : 1-r ≠ 0 := by linarith
  have h₂ : 1+r ≠ 0 := by linarith
  have h₃ : r⁻¹-r ≠ 0 := by
    have : r⁻¹-r = (1-r)*(1+r)/r := by field_simp; ring
    rw [this]
    positivity
  have h₄ : 1-r^2 ≠ 0 := by
    rw [show 1-r^2 = (1-r)*(1+r) by ring]
    positivity
  rcases hs with rfl|rfl
  · rw [one_mul,one_mul,eq_div_iff h₁]
    field_simp
    ring
  · rw [show 1-(-1)*r = 1+r by ring,eq_div_iff h₂]
    field_simp
    ring

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

include P in
theorem half_period : 0 < b/2 := half_pos P.period

/-- The two end slices of the line. -/
def lineEnds (ω : Ordered.RingModes.Noise.Path) : OU.State × OU.State :=
  (OU.x (rate P) 0 ω,OU.x (rate P) (b/2) ω)

theorem lineEnds_meas : Measurable (lineEnds P) := OU.pair_meas (rate P) (b/2)

instance : IsProbabilityMeasure (Ordered.RingModes.Noise.law.map (lineEnds P)) :=
  (Measure.isProbabilityMeasure_map_iff (lineEnds_meas P).aemeasurable).mpr inferInstance

def lineCoordinates : Coordinates (OU.μ.prod OU.μ)
    (Ordered.RingModes.Noise.law.map (lineEnds P)) ((rate P).spectrum (half_period P)) :=
  have hm := OU.modes (rate P) (half_period P)
  have hs : (Ordered.RingModes.Noise.law.map (lineEnds P)).map Prod.fst = OU.μ := by
    rw [Measure.map_map measurable_fst (lineEnds_meas P)]
    exact (OU.stationary (rate P) 0).map_eq
  of_modes (rate P) (half_period P)
    (fun k => (OU.eval_meas k).comp measurable_fst) (fun k => (OU.eval_meas k).comp measurable_snd)
    (pair_gen OU.eval_meas OU.eval_generates) (independent_modes OU.eval_meas hs hm) hm

variable {P} (Z : Oscillators P (1*b))

/-- The two opposite slices of the loop. -/
def loopEnds (z : Z.Ω) : OU.State × OU.State := (loopState Z z 0,loopState Z z (b/2))

theorem loopEnds_meas : Measurable (loopEnds Z) :=
  (Measurable.of_eval fun i => (loop_free Z).meas 0 i).prodMk
    (Measurable.of_eval fun i => (loop_free Z).meas (b/2) i)

instance : IsProbabilityMeasure (Z.μ.map (loopEnds Z)) :=
  (Measure.isProbabilityMeasure_map_iff (loopEnds_meas Z).aemeasurable).mpr inferInstance

private theorem loop_diagonal :
    iIndepFun (diagonal (fun i z => loopState Z z 0 i) (fun i z => loopState Z z (b/2) i)) Z.μ ∧
    ∀ k, Z.μ.map (diagonal (fun i z => loopState Z z 0 i) (fun i z => loopState Z z (b/2) i) k) =
      shifted (doubled (((rate P).spectrum (half_period P)).a k)) := by
  have F := loop_free Z
  have hh := half_period P
  have hg : IsGaussianProcess (Sum.elim (fun i z => loopState Z z 0 i)
      (fun i z => loopState Z z (b/2) i)) Z.μ := F.linear F.ends_form
  have hx (i j) := (F.cov 0 F.zero_mem 0 F.zero_mem i j)
  have hy (i j) := (F.cov (b/2) F.half_mem (b/2) F.half_mem i j)
  have hxy (i j) := (F.cov 0 F.zero_mem (b/2) F.half_mem i j)
  simp only [sub_self,abs_zero] at hx hy
  simp only [zero_sub,abs_neg,abs_of_pos hh] at hxy
  refine ⟨diagonal_independent hg hx hy hxy,fun k => ?_⟩
  rw [diagonal_law hg (F.mean 0 F.zero_mem) (F.mean (b/2) F.half_mem) hx hy hxy k,shifted,
    doubled_add (Coordinates.minor _ k)]
  congr 2
  have ha : ((rate P).spectrum hh).a k = sign k * Real.exp (-(b/2) * (rate P).ω (k/2)) := by
    simp only [Frequencies.spectrum,Frequencies.shifts,sign]
    split <;> simp
  rw [ha]
  exact ends_variance (rate_pos P _) hh (by unfold sign; split <;> simp)

theorem loop_independent : iIndepFun (lineCoordinates P).z (Z.μ.map (loopEnds Z)) := by
  have hm := (loopEnds_meas Z).aemeasurable (μ := Z.μ)
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (lineCoordinates P).meas).mpr ?_
  have hd := (loop_diagonal Z).1
  have hq (k) : Measurable (diagonal (fun i z => loopState Z z 0 i)
      (fun i z => loopState Z z (b/2) i) k) := ((lineCoordinates P).meas k).comp (loopEnds_meas Z)
  rw [Measure.map_map (Measurable.of_eval (lineCoordinates P).meas) (loopEnds_meas Z)]
  refine ((iIndepFun_iff_map_fun_eq_infinitePi_map hq).mp hd).trans ?_
  congr 1
  funext k
  rw [Measure.map_map ((lineCoordinates P).meas k) (loopEnds_meas Z)]
  rfl

theorem loop_coordinate (k : ℕ) : (Z.μ.map (loopEnds Z)).map ((lineCoordinates P).z k) =
    shifted (doubled (((rate P).spectrum (half_period P)).a k)) := by
  rw [Measure.map_map ((lineCoordinates P).meas k) (loopEnds_meas Z)]
  exact (loop_diagonal Z).2 k

/-! The normalization. -/

variable (P)

theorem scale_double (N : ℕ) :
    Coordinates.scale ((rate P).spectrum (half_period P)) (2*N) =
      ∏ i ∈ Finset.range N, (oscillator b ((rate P).ω i))⁻¹ := by
  let a := ((rate P).spectrum (half_period P)).a
  have hs (k : ℕ) : a k ^ 2 = Real.exp (-(b*(rate P).ω (k/2))) := by
    rw [← sq_abs]
    change |(rate P).shifts (b/2) k| ^ 2 = _
    rw [(rate P).abs_shifts,← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hp (i : ℕ) : 0 ≤ 1 - Real.exp (-(b*(rate P).ω i)) := by
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos P.period (rate_pos P i)).le)
    linarith
  unfold Coordinates.scale
  change (∏ k : Fin (2*N), √(1-a k.val^2)) = _
  rw [Fin.prod_univ_eq_prod_range (fun k => √(1-a k^2))]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1) = 2*N+1+1 by ring,Finset.prod_range_succ,Finset.prod_range_succ,ih,
      Finset.prod_range_succ _ N,mul_assoc,hs,hs,show (2*N)/2 = N by omega,
      show (2*N+1)/2 = N by omega,Real.mul_self_sqrt (hp N),oscillator,inv_inv]

theorem free_sum : HasSum (fun i => Real.log (oscillator b ((rate P).ω i)))
    (Real.log (freeProduct P.M.band b)) := by
  let f : Channel n → ℝ := fun c => Real.log (oscillator b (P.omega c))
  have h₀ : 0 ≤ f := fun c => by
    apply Real.log_nonneg
    have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos P.period (P.omega_pos c)))
    exact (one_le_inv₀ (by linarith)).mpr (by linarith [Real.exp_pos (-(b*P.omega c))])
  have hs (j : Level n) := (P.M.band j).summable_log P.period
  have hf : Summable f := by
    refine (summable_prod_of_nonneg h₀).mpr ⟨fun k => Summable.of_finite,?_⟩
    simp only [tsum_fintype]
    exact summable_sum fun j _ => hs j
  have ht : (∑' c, f c) = Real.log (freeProduct P.M.band b) := by
    rw [freeProduct_eq P.M.band P.period,Real.log_exp,hf.tsum_prod]
    simp only [tsum_fintype]
    exact Summable.tsum_finsetSum fun j _ => hs j
  have hc := (channel P).hasSum_iff.mpr (ht ▸ hf.hasSum)
  refine hc.congr_fun ?_
  intro i
  simp only [f,Function.comp_apply,rate_eq]

theorem scale_tendsto :
    Tendsto (fun N => Coordinates.scale ((rate P).spectrum (half_period P)) (2*N)) atTop
      (𝓝 (freeProduct P.M.band b)⁻¹) := by
  have h := (Real.continuous_exp.tendsto _).comp (free_sum P).tendsto_sum_nat.neg
  rw [Real.exp_neg,Real.exp_log (freeProduct_pos _ P.period)] at h
  refine h.congr fun N => ?_
  rw [scale_double,Function.comp_apply,Real.exp_neg,Real.exp_sum,← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Real.exp_log (oscillator_pos P.period (rate_pos P i))]

variable {P}

/-- The end slices of the free loop have the squared line density. -/
theorem loop_density : Z.μ.map (loopEnds Z) ≪ OU.μ.prod OU.μ ∧
    ∀ᵐ p ∂OU.μ.prod OU.μ, ENNReal.ofReal (freeProduct P.M.band b) *
      (Z.μ.map (loopEnds Z)).rnDeriv (OU.μ.prod OU.μ) p =
      (Ordered.RingModes.Noise.law.map (lineEnds P)).rnDeriv (OU.μ.prod OU.μ) p ^ 2 :=
  (lineCoordinates P).square_density (loop_independent Z) (loop_coordinate Z)
    (freeProduct_pos _ P.period) (tendsto_id.const_mul_atTop' two_pos) (scale_tendsto P)

theorem line_density : Ordered.RingModes.Noise.law.map (lineEnds P) ≪ OU.μ.prod OU.μ :=
  (lineCoordinates P).likelihood_tendsto.1

end Ordered.RingLoop
end
