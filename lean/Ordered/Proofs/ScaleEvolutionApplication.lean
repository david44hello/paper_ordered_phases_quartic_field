-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionSpatial

/-! # Stopped comparison from spatial estimates

This is the downstream import hub. The original ScaleEvolution is
upstream of Scale.StoppedModel. The application at the end needs only
a scalar Wiener law, general stochastic calculus, reference graph
inputs and deterministic §12 spatial bounds. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block ProbabilityTheory
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

namespace Concrete

def normalConstant (d : ℝ) :=
  noiseConst (2*freeConst d) (12*d*freeConst d) d

lemma normal_nonnegative {d : ℝ} (hd : 0 ≤ d) : 0 ≤ normalConstant d := by
  have hf : 0 ≤ freeConst d := by unfold freeConst Scale.Graph.sliceBound; positivity
  have := normal_nonneg
  unfold normalConstant noiseConst
  positivity

variable {d q : ℝ} (D : Concrete I d q)
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem single (B : Input D.M μ) (he : HeatEquation D.heat) :
    HeatNorm.SingleMoment D.heat D.M q (normalConstant d) := by
  have h := regular D.path D.a.heat rfl rfl
  intro a ha
  have hrows := RootEstimate.rows h he D.ortho D.massOne rfl
    D.a.heat.sizes.volume (D.hq.trans ha)
  exact RootEstimate.terminal (B.motion (ν := μ) rfl) D.ortho
    (mul_nonneg (by norm_num) h.nonneg) D.a.heat.sizes.volume
    (zero_lt_one.trans_le (D.hq.trans ha)) hrows

end Concrete

/-- The N factor of the §12 gradient estimates. -/
def fieldSize (t m : ℝ) := 1 + t ^ (-(1:ℝ)/4) * m

lemma stopped_power {t m : ℝ} (ht : 1 ≤ t) (hm : 0 ≤ m) (hb : m < barrier t)
    (p : ℝ) (k : ℕ) (hk : k ≤ 7) :
    t ^ p * fieldSize t m ^ k ≤ 128 * t ^ (p + k / 100 : ℝ) := by
  have ht' := zero_lt_one.trans_le ht
  have hs : fieldSize t m ≤ 2 * t ^ (1/100:ℝ) := by
    have hz : t ^ (-(1:ℝ)/4) * m ≤ t ^ (1/100:ℝ) := by
      refine (mul_le_mul_of_nonneg_left hb.le (by positivity :
        0 ≤ t ^ (-(1:ℝ)/4))).trans_eq ?_
      rw [barrier,← Real.rpow_add ht']
      norm_num
    unfold fieldSize
    rw [two_mul]
    exact add_le_add (Real.one_le_rpow ht (by norm_num)) hz
  have hf : 0 ≤ fieldSize t m := by unfold fieldSize; positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf hs k) (by positivity :
    0 ≤ t ^ p)).trans ?_
  have hk' : (2:ℝ)^k ≤ 128 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans (by norm_num)
  rw [mul_pow, ← Real.rpow_mul_natCast ht'.le,Real.rpow_add ht' p,
    show (1/100:ℝ) * k = (k:ℝ) / 100 by ring, mul_left_comm]
  exact mul_le_mul_of_nonneg_right hk' (by positivity)

namespace Scheme
variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace E] {q : ℝ}
attribute [local instance] Scheme.freeProb Scheme.standardProb

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (S : Scheme E H I Ω q)

/-- The deterministic estimates before imposing any stopping condition.
N is the graph L^(128/7) norm after synthesis. The stronger P and R
norms of §12 can be lowered to this exponent by the volume bound. -/
structure Spatial (N : Noise I → ℝ) (b c k : ℝ) : Prop where
  bpos : 0 ≤ b
  cpos : 0 ≤ c
  kpos : 0 ≤ k
  add : ∀ z w, N (z+w) ≤ N z + N w
  embed : ∀ z, ‖z‖ ≤ b * N z
  smooth : ∀ t ≥ q, ∀ z,
    ‖S.J t (S.M.push t (S.M.resolve t z))‖ ≤ k * t ^ ((-2:ℝ) + 21/(2*128)) * N z
  gradients : ∀ t ≥ q, ∀ y,
    let a := (y,S.M.amp t)
    let r := fieldSize t ‖S.J t y‖
    N (S.M.grad S.P a) ≤ c * t ^ ((3:ℝ)/4) * r^3 ∧
    N (S.M.grad S.R a) ≤ c * t ^ ((1:ℝ)/4) * Real.log (2*t) * r^5 ∧
    N (S.M.grad S.Z a) ≤ c * t ^ (-(1:ℝ)/4 + 9/(2*128)) * Real.log (2*t) * r^7

variable {S} {N : Noise I → ℝ} {b c k : ℝ}

theorem Spatial.estimates (h : S.Spatial N b c k) : S.Estimates N b (128*c) k := by
  have hc := h.cpos
  refine ⟨h.bpos,by positivity,h.kpos,h.add,h.embed,h.smooth,?_⟩
  intro t ht y hy
  obtain ⟨hp,hr,hz⟩ := h.gradients t ht y
  have ht' := S.hq.trans ht
  have hl := Real.log_nonneg (by linarith : 1 ≤ 2*t)
  have a := stopped_power ht' (norm_nonneg _) hy
  refine ⟨hp.trans ?_,hr.trans ?_,hz.trans ?_⟩
  · have hv := mul_le_mul_of_nonneg_left (a (3/4) 3 (by decide)) hc
    rw [show (3:ℝ)/4 + (↑(3:ℕ) : ℝ)/100 = pExp+1 by norm_num [pExp]] at hv
    linarith only [hv]
  · have hv := mul_le_mul_of_nonneg_left (a (1/4) 5 (by decide)) (mul_nonneg hc hl)
    rw [show (1:ℝ)/4 + (↑(5:ℕ) : ℝ)/100 = rExp+1 by norm_num [rExp]] at hv
    linarith only [hv]
  · have hv := mul_le_mul_of_nonneg_left (a (-1/4+9/(2*128)) 7 (by decide)) (mul_nonneg hc hl)
    rw [show -(1:ℝ)/4 + 9/(2*128) + (↑(7:ℕ) : ℝ)/100 = zExp+1 by norm_num [zExp]] at hv
    linarith only [hv]

end Scheme

namespace Concrete
variable {d q τ h m b c k : ℝ} (D : Concrete I d q) {N : Noise I → ℝ}
  {P : Measure Wiener.Sample} [IsProbabilityMeasure P]
  (hP : IsBrownianReal Wiener.eval P)
  (rules : StochasticRules (I → ℝ) I (I → Wiener.Sample))

def experiment := D.setup (Wiener.input hP D.M) rules

/-- Specialization with the full path and both block estimates proved. -/
def stopped (x : TruePair.Reference.Criterion D.a D.path τ h m)
    (he : HeatEquation D.heat) (e : (D.experiment hP rules).Spatial N b c k) :
    StoppedModel q (blockConstant d τ m h) (2^128 * (4*normalConstant d))
      (4 * (b*(128*c))^2) (k * (17*(128*c)))
      (D.experiment hP rules).F (D.experiment hP rules).L :=
  D.realize hP rules x he (D.single (Wiener.input hP D.M) he) e.estimates

/-- The two conclusions on the common path space. -/
theorem comparison (x : TruePair.Reference.Criterion D.a D.path τ h m)
    (he : HeatEquation D.heat) (e : (D.experiment hP rules).Spatial N b c k)
    (small : powerTail (k * (17*(128*c))) driftExponent q ≤ 1/4)
    (exc : exceptional (blockConstant d τ m h) (2^128 * (4*normalConstant d)) q < 1) :
    let S := D.experiment hP rules
    |S.F - S.L| ≤ logLoss (blockConstant d τ m h) (2^128 * (4*normalConstant d))
        (4 * (b*(128*c))^2) q ∧
      ∀ A, MeasurableSet A → |S.trialLaw.real A - S.trueLaw.real A| ≤
        tvLoss (blockConstant d τ m h) (2^128 * (4*normalConstant d)) (4 * (b*(128*c))^2) q := by
  intro S
  let ht := D.stopped hP rules x he e
  have hn := normal_nonnegative D.a.heat.sizes.nonneg
  have hc := e.cpos
  have hk := e.kpos
  have := S.true_probability
  have := (S.law e.estimates.bound).1
  exact stopped_comparison (P := S.data) (X := S.X.X) (N := S.N)
    x.nonneg.2 (by positivity) (by positivity) (by positivity) D.hq small exc S.decreasing rfl
    ht.trueMoment ht.noiseMoment ht.sde ht.measD ht.measG ht.change ht.error

end Concrete

namespace Concrete

variable {d q c k h τ m : ℝ} (D : Concrete I d q)

def seven (z : Noise I) := Volume.lp D.a.model.w (128/7) (D.M.synth z)

/-- The three polynomial estimates of §12 in the original exponents. -/
structure PolynomialBounds (c : ℝ) : Prop where
  cpos : 0 ≤ c
  gradients : ∀ t ≥ q, ∀ y,
    let r := fieldSize t (D.heat.size t y)
    let A := Action.sites D.a.ref
    Volume.lp D.a.model.w (128/3) (D.M.siteGrad (A.P D.M (white I)) t y) ≤
      c * t ^ ((3:ℝ)/4) * r^3 ∧
    Volume.lp D.a.model.w (128/5) (D.M.siteGrad (A.R D.M (white I)) t y) ≤
      c * t ^ ((1:ℝ)/4) * Real.log (2*t) * r^5 ∧
    Volume.lp D.a.model.w (128/7) (D.M.siteGrad (A.S D.M (white I)) t y) ≤
      c * t ^ (-(1:ℝ)/4 + 9/(2*128)) * Real.log (2*t) * r^7

/-- Smoothing is derived in ScaleSmoothing from the graph heat equation. -/
structure Gradients (c k : ℝ) : Prop extends D.PolynomialBounds c where
  kpos : 0 ≤ k
  smooth : ∀ t ≥ q, ∀ y, D.heat.size t
      (TruePair.Block.act D.a.model (D.path.sqC t) y) ≤
    k * t ^ ((-2:ℝ)+21/(2*128)) * Volume.lp D.a.model.w (128/7) y

variable {P : Measure Wiener.Sample} [IsProbabilityMeasure P]
  (hP : IsBrownianReal Wiener.eval P)
  (rules : StochasticRules (I → ℝ) I (I → Wiener.Sample))

theorem spatial (e : D.Gradients c k) :
    (D.experiment hP rules).Spatial D.seven (d+1) ((d+1)*c) k := by
  have hw := D.a.model.volume
  have hv : ∑ i, D.a.model.w i ≤ d := D.a.heat.sizes.volume
  have hd := D.a.heat.sizes.nonneg
  have hc := e.cpos
  refine ⟨by positivity,by positivity,e.kpos,?_,?_,?_,?_⟩
  · intro z w
    unfold seven
    change Volume.lp _ _ (D.M.synth (z.ofLp + w.ofLp)) ≤ _
    rw [map_add]
    exact Volume.triangle hw _ _
  · intro z
    rw [← Volume.l2 D.ortho hw z]
    exact Volume.embedding hw hv (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (2:ℝ) ≤ 128/7) _
  · intro t ht z
    change ‖D.heat.J t (D.M.push t (D.M.resolve t z))‖ ≤ _
    rw [Modes.smoothing D.ortho,D.heat.norm_J (zero_lt_one.trans_le (D.hq.trans ht))]
    exact e.smooth t ht _
  · intro t ht y
    obtain ⟨hp,hr,hz⟩ := e.gradients t ht y
    let r := fieldSize t (D.heat.size t y)
    have ht' := zero_lt_one.trans_le (D.hq.trans ht)
    have hs : ‖(D.experiment hP rules).J t y‖ = D.heat.size t y := D.heat.norm_J ht' _
    simp only [hs]
    have aux {z : I → ℝ} {p v : ℝ} (he : 128/7 ≤ p) (h : Volume.lp D.a.model.w p z ≤ v) :
        Volume.lp D.a.model.w (128/7) z ≤ (d+1)*v :=
      (Volume.embedding hw hv (by norm_num) he z).trans (mul_le_mul_of_nonneg_left h (by positivity))
    refine ⟨(aux (by norm_num) hp).trans_eq ?_,(aux (by norm_num) hr).trans_eq ?_,
      (aux le_rfl hz).trans_eq ?_⟩ <;> ring

/-- The sole estimates on the potential are now the unstopped, pointwise
spatial bounds of §12. -/
def ofGradients (x : TruePair.Reference.Criterion D.a D.path τ h m)
    (he : HeatEquation D.heat) (e : D.Gradients c k) :
    StoppedModel q (blockConstant d τ m h) (2^128 * (4*normalConstant d))
      (4 * ((d+1)*(128*((d+1)*c)))^2) (k * (17*(128*((d+1)*c))))
      (D.experiment hP rules).F (D.experiment hP rules).L :=
  D.stopped hP rules x he (D.spatial hP rules e)

end Concrete

namespace Concrete

variable {d q : ℝ} (D : Concrete I d q)

/-- The low-scale observation under the graph Gibbs law and an independent
Brownian value of variance q in each orthonormal coordinate. -/
def observedLaw : Measure (I → ℝ) :=
  (D.a.model.law.prod (independentNormal (fun _ : I => q))).map
    (fun z => TruePair.Block.act D.a.model (D.M.kernel q) (q • z.1 + D.M.synth z.2))

def potential := D.M.atScale ((Action.sites D.a.ref).V D.M (white I)) q

def normalizer := Scale.partition (D.M.low q) q (D.heat.size q) D.potential

def lowLaw := tilt (D.M.low q) (fun y =>
  D.normalizer⁻¹ * density q (D.heat.size q y) (D.potential y))

def fullLog := Real.log (∫ y, Real.exp (-((Action.sites D.a.ref).U y +
  (Action.sites D.a.ref).W y)) ∂D.M.normal (D.M.r 0))

def centeredLog := -D.potential 0 + Real.log (Scale.partition (D.M.low q) q
  (D.heat.size q) (fun y => D.potential y - D.potential 0))

section Law
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (B : Input D.M μ) (rules : StochasticRules (I → ℝ) I Ω)

theorem true_projection :
    (D.setup B rules).trueLaw.map (B.X q) = D.observedLaw := by
  let S := D.setup B rules
  have : IsProbabilityMeasure S.trueLaw := S.true_probability
  have hq := zero_le_one.trans D.hq
  have h := D.auxiliary B rules
  have hi : IndepFun B.Φ (B.W q) S.trueLaw := by
    have hh := h.2.comp measurable_id
      (show Measurable (fun z : ℝ → I → ℝ => z q) from measurable_pi_apply q)
    simpa only [Function.comp_def,id_eq,Input.brown,max_eq_right hq] using hh
  have hw : S.trueLaw.map (B.W q) = independentNormal (fun _ => q) :=
    diagonal_law (h.1.normal hq) (h.1.mean _ hq) _ (h.1.second _ hq _ le_rfl)
  let f := fun x => (B.Φ x,B.W q x)
  let T := fun z : (I → ℝ) × (I → ℝ) =>
    TruePair.Block.act D.a.model (D.M.kernel q) (q • z.1 + D.M.synth z.2)
  have hm : Measurable T :=
    (mat D.a.model (D.M.kernel q)).continuous_of_finiteDimensional.measurable.comp
      (show Measurable (fun z : (I → ℝ) × (I → ℝ) => q • z.1 + D.M.synth z.2)
        from by fun_prop)
  have hΦ : Measurable B.Φ := S.measurable
  have hp : S.trueLaw.map f = D.a.model.law.prod (independentNormal (fun _ => q)) := by
    rw [← D.gibbs B rules, ← hw]
    exact hi.map_prod_eq_prod_map_map hΦ.aemeasurable (B.mw q).aemeasurable
  have he : B.X q = T ∘ f := by
    funext x i
    exact D.M.observation D.ortho B q x i
  change S.trueLaw.map _ = Measure.map T _
  rw [he,← Measure.map_map hm (show Measurable f from hΦ.prodMk (B.mw q)),hp]

lemma low_integral :
    D.normalizer = ∫ x, (D.setup B rules).raw (B.X q x) ∂μ := by
  let S := D.setup B rules
  have he : D.normalizer = ∫ y, S.raw y ∂D.M.low q := by
    unfold normalizer Scale.partition
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    change _ = density q ‖D.heat.J q y‖ (D.potential y)
    rw [D.heat.norm_J (zero_lt_one.trans_le D.hq)]
  rw [he,← B.X_law (zero_le_one.trans D.hq),
    integral_map (show Measurable (B.X q) from S.X.meas q).aemeasurable
      S.raw_cont.measurable.aestronglyMeasurable]

lemma centered : D.centeredLog = (D.setup B rules).L := by
  have hz : 0 < D.normalizer := by
    rw [D.low_integral B rules]
    exact (D.setup B rules).raw_pos
  have hl : (D.setup B rules).L = Real.log D.normalizer := by
    rw [D.low_integral B rules]
    rfl
  rw [hl,centeredLog]
  simp only [sub_eq_add_neg]
  rw [partition_shift _ _ _ _ _ hz, neg_neg, neg_add_cancel_left]
  rfl

lemma low_projection {r : ℝ}
    (hb : (D.setup B rules).u.Bound D.M D.heat.J r) :
    (D.setup B rules).trialLaw.map (B.X q) = D.lowLaw := by
  let S := D.setup B rules
  have hz : 0 < D.normalizer := by
    rw [D.low_integral B rules]; exact S.raw_pos
  have hl : S.L = Real.log D.normalizer := by rw [D.low_integral B rules]; rfl
  have hw : S.ψ = fun y => D.normalizer⁻¹ * density q (D.heat.size q y) (D.potential y) := by
    funext y
    rw [Scheme.ψ,hl,Real.exp_neg,Real.exp_log hz]
    change D.normalizer⁻¹ * density q ‖D.heat.J q y‖ (D.potential y) = _
    rw [D.heat.norm_J (zero_lt_one.trans_le D.hq)]
  exact (S.trial_marginal hb (B.X_law (zero_le_one.trans D.hq))).trans
    (congrArg (tilt (D.M.low q)) hw)

end Law

variable {P : Measure Wiener.Sample} [IsProbabilityMeasure P]

/-- The two estimates of (sc:approx) for a single graph. All terms of the
conclusion use only the graph and scale, independently of the path space. -/
theorem approx (hP : IsBrownianReal Wiener.eval P)
    (rules : StochasticRules (I → ℝ) I (I → Wiener.Sample))
    {τ h m c k : ℝ} (x : TruePair.Reference.Criterion D.a D.path τ h m)
    (he : HeatEquation D.heat) (e : D.Gradients c k)
    (small : powerTail (k * (17*(128*((d+1)*c)))) driftExponent q ≤ 1/4)
    (exc : exceptional (blockConstant d τ m h) (2^128 * (4*normalConstant d)) q < 1) :
    let err := 4 * ((d+1)*(128*((d+1)*c)))^2
    let noise := 2^128 * (4 * normalConstant d)
    IsProbabilityMeasure D.lowLaw ∧ IsProbabilityMeasure D.observedLaw ∧
    |D.fullLog - D.centeredLog| ≤ logLoss (blockConstant d τ m h) noise err q ∧
    ∀ A, MeasurableSet A → |D.lowLaw.real A - D.observedLaw.real A| ≤
      tvLoss (blockConstant d τ m h) noise err q := by
  let B := Wiener.input hP D.M
  let S := D.setup B rules
  have es := (D.spatial hP rules e).estimates
  have hc := D.comparison hP rules x he (D.spatial hP rules e) small exc
  have hm : Measurable (B.X q) := S.X.meas q
  have hL : S.trialLaw.map (B.X q) = D.lowLaw := D.low_projection B rules es.bound
  have hT : S.trueLaw.map (B.X q) = D.observedLaw := D.true_projection B rules
  have hf : D.fullLog = S.F := (D.log_integrals B rules).1.symm
  rw [← hL, ← hT, hf, D.centered B rules]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (S.law es.bound).1,
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr S.true_probability, hc.1,
    fun A hA => ?_⟩
  simp only [Measure.real,Measure.map_apply hm hA]
  exact hc.2 _ (hm hA)

/-- Uniform form of §13. Both error bounds depend only on the fixed
constants. The finite index type and its graph are quantified after q. -/
theorem uniform (d τ h m c k : ℝ) :
    ∃ logErr tvErr : ℝ → ℝ, Tendsto logErr atTop (𝓝 0) ∧ Tendsto tvErr atTop (𝓝 0) ∧
      ∀ᶠ q : ℝ in atTop, ∀ (I : Type) [Fintype I] (D : Concrete I d q),
        ∀ (P : Measure Wiener.Sample) [IsProbabilityMeasure P],
        IsBrownianReal Wiener.eval P →
        StochasticRules (I → ℝ) I (I → Wiener.Sample) →
        TruePair.Reference.Criterion D.a D.path τ h m → HeatEquation D.heat →
        D.Gradients c k →
        IsProbabilityMeasure D.lowLaw ∧ IsProbabilityMeasure D.observedLaw ∧
        |D.fullLog - D.centeredLog| ≤ logErr q ∧
        ∀ A, MeasurableSet A → |D.lowLaw.real A - D.observedLaw.real A| ≤ tvErr q := by
  let b := blockConstant d τ m h
  let n := 2^128 * (4 * normalConstant d)
  let r := 4 * ((d+1)*(128*((d+1)*c)))^2
  obtain ⟨hl,ht⟩ := losses_zero b n r
  refine ⟨_,_,hl,ht,?_⟩
  filter_upwards [eventually_admissible b n (k * (17*(128*((d+1)*c))))] with q hq
  intro I _ D P _ hP rules x he e
  exact D.approx hP rules x he e hq.2.1 hq.2.2

end Concrete

end Ordered.ScaleEvolution
end
