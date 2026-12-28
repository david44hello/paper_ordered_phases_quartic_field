-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Chain
public import Ordered.Proofs.Pressure
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Ordered.Proofs.Angular

/-! Section 24. From positive interval kernels to slab states. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SlabTransfer
open Angular PairEntropy

def q (n : ℕ) := Real.exp (1 / ((n : ℝ) + 1))

theorem one_lt_q (n : ℕ) : 1 < q n := Real.one_lt_exp_iff.mpr (by positivity)

theorem q_pos (n : ℕ) : 0 < q n := Real.exp_pos _

theorem q_cost (n : ℕ) : (q n)⁻¹ ^ (n + 1) = Real.exp (-1) := by
  rw [q, ← Real.exp_neg, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  field_simp

/-- The two blocks can be on different spaces. The maximum norm on the product
gives the same simultaneous contraction, without changing either L² norm. -/
theorem neumann {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [PartialOrder E] [PartialOrder F] [IsOrderedAddMonoid E] [IsOrderedAddMonoid F]
    [OrderClosedTopology E] [OrderClosedTopology F]
    (D : E × F →L[ℝ] E × F) (hD : ∀ x, ‖D x‖ ≤ ‖x‖)
    (hp : ∀ x, 0 ≤ x → 0 ≤ D x) (e : E × F) (he : 0 ≤ e)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hsm : ∀ x : E × F, 0 ≤ x → 0 ≤ r • x) :
    ∃ x : E × F, HasSum (fun k : ℕ => ((r • D)^k) e) x ∧ e ≤ x ∧
      x = e + r • D x ∧ ∀ y, y = e + r • D y → x = y := by
  let T := r • D
  have ht (x) : ‖T x‖ ≤ r * ‖x‖ := by
    change ‖r • D x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (hD x) hr.le
  let f := fun k : ℕ => (T ^ k) e
  have step (k) : f (k+1) = T (f k) := by
    unfold f
    rw [pow_succ']
    rfl
  have base : f 0 = e := by simp [f]
  have hd (k) : ‖f k‖ ≤ r ^ k * ‖e‖ := by
    induction k with
    | zero => simp [base]
    | succ k ih =>
      rw [step, pow_succ', mul_assoc]
      exact (ht _).trans (mul_le_mul_of_nonneg_left ih hr.le)
  have hf : Summable f :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr.le hr').mul_right ‖e‖) hd
  have hn (k) : 0 ≤ f k := by
    induction k with
    | zero => exact base.symm ▸ he
    | succ k ih => rw [step]; exact hsm _ (hp _ ih)
  let x := ∑' k, f k
  have hx : 0 ≤ x := tsum_nonneg hn
  have hfix : x = e + r • D x := by
    have ht' : T x = ∑' k, f (k+1) := by
      simp_rw [step]
      exact T.map_tsum hf
    exact hf.tsum_eq_zero_add.trans (by rw [base, ← ht']; rfl)
  refine ⟨x, hf.hasSum, ?_, hfix, ?_⟩
  · exact (le_add_of_nonneg_right (hsm _ (hp _ hx))).trans_eq hfix.symm
  · intro y hy
    have heq : x - y = T (x - y) := by
      rw [map_sub, show T x = x - e from (eq_sub_iff_add_eq'.mpr hfix.symm),
        show T y = y - e from (eq_sub_iff_add_eq'.mpr hy.symm), sub_sub_sub_cancel_right]
    by_contra hxy
    have h := ht (x-y)
    rw [← heq] at h
    exact (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hxy) hr').not_ge h

variable {X Y S T Ω : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure X} {ν : Measure Y} {σ : Measure S} {τ : Measure T}

abbrev H {X : Type} [MeasurableSpace X] (μ : Measure X) := Lp ℂ 2 μ
abbrev V {X : Type} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ

theorem smul_pos_V {c : ℝ} (hc : 0 ≤ c) {x : V μ} (hx : 0 ≤ x) : 0 ≤ c • x := by
  rw [← Lp.coeFn_nonneg] at hx ⊢
  filter_upwards [hx, Lp.coeFn_smul c x] with u hu he
  rw [he]
  exact mul_nonneg hc hu

def ones (μ : Measure X) [IsProbabilityMeasure μ] : V μ :=
  (memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp _

theorem ones_ae (μ : Measure X) [IsProbabilityMeasure μ] :
    ⇑(ones μ) =ᵐ[μ] fun _ => 1 := MemLp.coeFn_toLp _

theorem ones_nonneg (μ : Measure X) [IsProbabilityMeasure μ] : 0 ≤ ones μ := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [ones_ae μ] with x hx
  exact zero_le_one.trans_eq hx.symm

def realAct [IsProbabilityMeasure μ] (R : SlabRotation μ) (θ : Angle) :=
  Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (R.U θ) (R.preserves θ)

theorem realAct_ones [IsProbabilityMeasure μ] (R : SlabRotation μ) (θ : Angle) :
    realAct R θ (ones μ) = ones μ := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (ones μ) (R.preserves θ)).trans ?_
  exact ((R.preserves θ).quasiMeasurePreserving.ae_eq_comp (ones_ae μ)).trans (ones_ae μ).symm

/-- The representatives are chosen everywhere positive to allow pointwise cancellation. -/
def weight {μ : Measure X} (x : V μ) (u : X) := max 1 (x u)

theorem measurable_weight (x : V μ) : Measurable (weight x) :=
  measurable_const.max (Lp.stronglyMeasurable x).measurable

theorem weight_pos (x : V μ) (u : X) : 0 < weight x u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem weight_ae [IsProbabilityMeasure μ] (x : V μ) (hx : ones μ ≤ x) :
    weight x =ᵐ[μ] x := by
  filter_upwards [ones_ae μ, (Lp.coeFn_le _ _).mpr hx] with u h1 hu
  exact max_eq_right (h1 ▸ hu : 1 ≤ x u)

theorem weight_invariant [IsProbabilityMeasure μ] {R : SlabRotation μ} {θ : Angle}
    {x : V μ} (hx : realAct R θ x = x) : weight x ∘ R.U θ =ᵐ[μ] weight x := by
  have e : ⇑(realAct R θ x) =ᵐ[μ] x ∘ R.U θ := Lp.coeFn_compMeasurePreserving _ _
  rw [hx] at e
  exact e.symm.fun_comp (max 1)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Forward and reverse positive real operators of the slab. The bridge identities
below identify the second as the transpose on positive tests. -/
structure Blocks (R : SlabRotation μ) (S' : SlabRotation ν) where
  W : V ν →L[ℝ] V μ
  W' : V μ →L[ℝ] V ν
  norm : ∀ x, ‖W x‖ ≤ ‖x‖
  norm' : ∀ x, ‖W' x‖ ≤ ‖x‖
  pos : ∀ x, 0 ≤ x → 0 ≤ W x
  pos' : ∀ x, 0 ≤ x → 0 ≤ W' x
  comm : ∀ θ x, realAct R θ (W x) = W (realAct S' θ x)
  comm' : ∀ θ x, realAct S' θ (W' x) = W' (realAct R θ x)

variable {R : SlabRotation μ} {R' : SlabRotation ν}

def Blocks.D (B : Blocks R R') : V μ × V ν →L[ℝ] V μ × V ν :=
  (B.W.comp (.snd ℝ _ _)).prod (B.W'.comp (.fst ℝ _ _))

structure Scaling (B : Blocks R R') (n : ℕ) where
  a : V μ
  b : V ν
  series : HasSum (fun k : ℕ => (((q n)⁻¹ • B.D)^k) (ones μ, ones ν)) (a,b)
  ha : ones μ ≤ a
  hb : ones ν ≤ b
  left : a = ones μ + (q n)⁻¹ • B.W b
  right : b = ones ν + (q n)⁻¹ • B.W' a
  rot : ∀ θ, realAct R θ a = a
  rot' : ∀ θ, realAct R' θ b = b

theorem Blocks.exists_scaling (B : Blocks R R') (n : ℕ) : Nonempty (Scaling B n) := by
  have hn (x) : ‖B.D x‖ ≤ ‖x‖ :=
    max_le ((B.norm x.2).trans (le_max_right _ _)) ((B.norm' x.1).trans (le_max_left _ _))
  have hp (x : V μ × V ν) (hx : 0 ≤ x) : 0 ≤ B.D x := ⟨B.pos _ hx.2, B.pos' _ hx.1⟩
  have hr := inv_pos.mpr (q_pos n)
  obtain ⟨⟨a,b⟩, hs, hl, he, hu⟩ := neumann B.D hn hp (ones μ, ones ν)
    ⟨ones_nonneg _, ones_nonneg _⟩ _ hr (inv_lt_one_of_one_lt₀ (one_lt_q n))
      (fun _ h => ⟨smul_pos_V hr.le h.1, smul_pos_V hr.le h.2⟩)
  have ha : a = ones μ + (q n)⁻¹ • B.W b := congrArg Prod.fst he
  have hb : b = ones ν + (q n)⁻¹ • B.W' a := congrArg Prod.snd he
  have eq (θ) : (a,b) = (realAct R θ a, realAct R' θ b) := by
    apply hu
    apply Prod.ext
    · change realAct R θ a = ones μ + (q n)⁻¹ • B.W (realAct R' θ b)
      rw [ha, map_add, map_smul, realAct_ones, B.comm]
    · change realAct R' θ b = ones ν + (q n)⁻¹ • B.W' (realAct R θ a)
      rw [hb, map_add, map_smul, realAct_ones, B.comm']
  exact ⟨⟨a,b,hs,hl.1,hl.2,ha,hb,fun θ => congrArg Prod.fst (eq θ).symm,
    fun θ => congrArg Prod.snd (eq θ).symm⟩⟩

def Blocks.scaling (B : Blocks R R') (n : ℕ) : Scaling B n := (B.exists_scaling n).some

/-- The disintegration input for one direction. It tests the joint law on all
nonnegative L² right factors and arbitrary nonnegative left factors. -/
def BridgeSide (σ : Measure S) (i : S → X) (j : S → Y) (W : V ν →L[ℝ] V μ) : Prop :=
  ∀ (v : V ν), 0 ≤ v → ∀ (h : X → ℝ≥0∞), Measurable h →
    (∫⁻ s, h (i s) * ENNReal.ofReal (v (j s)) ∂σ) =
      ∫⁻ x, h x * ENNReal.ofReal (W v x) ∂μ

omit [IsProbabilityMeasure μ] in
/-- A kernel specification on just the two endpoint variables suffices. All
the remaining variables can be sampled from an arbitrary conditional bridge. -/
theorem bridgeSide_of_kernel {i : S → X} {j : S → Y} {W : V ν →L[ℝ] V μ}
    (hi : Measurable i) (hj : Measurable j)
    (K : X × Y → ℝ≥0∞) (hK : Measurable K)
    (hjoint : σ.map (fun s => (i s,j s)) = (μ.prod ν).withDensity K)
    (hw : ∀ v : V ν, 0 ≤ v → ∀ᵐ x ∂μ,
      ENNReal.ofReal (W v x) = ∫⁻ y, K (x,y) * ENNReal.ofReal (v y) ∂ν) :
    BridgeSide σ i j W := by
  intro v hv h hh
  have hm := (Lp.stronglyMeasurable v).measurable.ennreal_ofReal
  let F := fun p : X × Y => h p.1 * ENNReal.ofReal (v p.2)
  have hF : Measurable F := (hh.comp measurable_fst).mul (hm.comp measurable_snd)
  change (∫⁻ s, F (i s,j s) ∂σ) = _
  rw [← lintegral_map hF (hi.prodMk hj), hjoint,
    lintegral_withDensity_eq_lintegral_mul _ hK hF, lintegral_prod _ (hK.mul hF).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hw v hv] with x hx
  have hm' : Measurable (fun y => K (x,y) * ENNReal.ofReal (v y)) :=
    (hK.comp (measurable_const.prodMk measurable_id)).mul hm
  rw [hx, ← lintegral_const_mul _ hm']
  apply lintegral_congr
  intro y
  exact mul_left_comm _ _ _

/-- The exact formula is a(a-1), slightly better than the required a². -/
theorem scaled_marginal {i : S → X} {j : S → Y} {W : V ν →L[ℝ] V μ}
    (_hi : Measurable i) (hj : Measurable j) (hs : BridgeSide σ i j W)
    (hj_ac : σ.map j ≪ ν)
    (a : V μ) (b : V ν) (ha : ones μ ≤ a) (hb : ones ν ≤ b)
    (r : ℝ) (hr : 0 < r) (he : a = ones μ + r • W b)
    (h : X → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ s, ENNReal.ofReal (r * weight a (i s) * weight b (j s)) * h (i s) ∂σ)
      = ∫⁻ x, ENNReal.ofReal (weight a x * (weight a x - 1)) * h x ∂μ := by
  let f (x) := ENNReal.ofReal (r * weight a x) * h x
  have hf : Measurable f :=
    (measurable_const.mul (measurable_weight a)).ennreal_ofReal.mul hh
  have heq : ⇑a =ᵐ[μ] fun x => 1 + r * (W b x) := by
    refine (show ⇑a =ᵐ[μ] ⇑(ones μ + r • W b) by rw [← he]).trans ?_
    filter_upwards [Lp.coeFn_add (ones μ) (r • W b), Lp.coeFn_smul r (W b), ones_ae μ]
      with x hx hy hz
    rw [hx, Pi.add_apply, hy, hz]
    rfl
  refine Eq.trans ?_ ((hs b ((ones_nonneg ν).trans hb) f hf).trans ?_)
  · apply lintegral_congr_ae
    have hcomp : QuasiMeasurePreserving j σ ν := ⟨hj.aemeasurable, hj_ac⟩
    filter_upwards [hcomp.ae_eq_comp (weight_ae b hb)] with s hbs
    change weight b (j s) = b (j s) at hbs
    rw [ENNReal.ofReal_mul (mul_pos hr (weight_pos a _)).le, hbs, mul_right_comm]
  · apply lintegral_congr_ae
    filter_upwards [heq, weight_ae a ha] with x hx hx'
    have he' : weight a x - 1 = r * W b x := by rw [hx', hx, add_sub_cancel_left]
    dsimp [f]
    rw [he', mul_right_comm _ (h x), ← ENNReal.ofReal_mul (mul_pos hr (weight_pos a _)).le]
    congr 2
    ring

/-- The density of the unnormalized new slab measure relative to the old. -/
def slabDensity (n : ℕ) (i : S → X) (j : S → Y) (a : V μ) (b : V ν) (s : S) :=
  ENNReal.ofReal ((q n)⁻¹ * weight a (i s) * weight b (j s))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem measurable_slabDensity (n : ℕ) {i : S → X} {j : S → Y}
    (hi : Measurable i) (hj : Measurable j) (a : V μ) (b : V ν) :
    Measurable (slabDensity n i j a b) :=
  ((measurable_const.mul ((measurable_weight a).comp hi)).mul
    ((measurable_weight b).comp hj)).ennreal_ofReal

omit [MeasurableSpace S] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem slabDensity_pos (n : ℕ) (i : S → X) (j : S → Y) (a : V μ) (b : V ν) (s : S) :
    0 < slabDensity n i j a b s :=
  ENNReal.ofReal_pos.mpr (mul_pos (mul_pos (inv_pos.mpr (q_pos n)) (weight_pos _ _))
    (weight_pos _ _))

def Marginal (τ : Measure S) (i : S → X) (a : V μ) : Prop :=
  ∀ h : X → ℝ≥0∞, Measurable h →
    (∫⁻ s, h (i s) ∂τ) = ∫⁻ x, ENNReal.ofReal (weight a x * (weight a x - 1)) * h x ∂μ

variable {B : Blocks R R'} {n : ℕ}

structure Bridge (σ : Measure S) (B : Blocks R R') where
  i : S → X
  j : S → Y
  hi : Measurable i
  hj : Measurable j
  left_ac : σ.map i ≪ μ
  right_ac : σ.map j ≪ ν
  left : BridgeSide σ i j B.W
  right : BridgeSide σ j i B.W'
  nonzero : σ ≠ 0

namespace Bridge

variable (d : Bridge σ B) (w : Scaling B n)

def scaled (d : Bridge σ B) (w : Scaling B n) :=
  σ.withDensity (slabDensity n d.i d.j w.a w.b)

theorem fst : Marginal (d.scaled w) d.i w.a := by
  intro h hh
  rw [scaled, lintegral_withDensity_eq_lintegral_mul _
    (measurable_slabDensity n d.hi d.hj w.a w.b) (g := fun s => h (d.i s)) (hh.comp d.hi)]
  exact scaled_marginal d.hi d.hj d.left d.right_ac w.a w.b w.ha w.hb _ (inv_pos.mpr (q_pos n))
    w.left h hh

theorem snd : Marginal (d.scaled w) d.j w.b := by
  intro h hh
  rw [scaled, lintegral_withDensity_eq_lintegral_mul _
    (measurable_slabDensity n d.hi d.hj w.a w.b) (g := fun s => h (d.j s)) (hh.comp d.hj)]
  refine Eq.trans ?_ (scaled_marginal d.hj d.hi d.right d.left_ac w.b w.a w.hb w.ha _
    (inv_pos.mpr (q_pos n)) w.right h hh)
  apply lintegral_congr
  intro s
  simp only [Pi.mul_apply, slabDensity, mul_right_comm _ (weight w.a _)]

end Bridge

theorem Marginal.finite {i : S → X} {a : V μ} (h : Marginal σ i a) (ha : ones μ ≤ a) :
    IsFiniteMeasure σ := by
  have H := h (fun _ => 1) measurable_const
  simp only [lintegral_one, mul_one] at H
  constructor
  rw [H]
  have hint := (Lp.memLp a).integrable_sq.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)] at hint
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint
  filter_upwards [weight_ae a ha] with x hx
  apply ENNReal.ofReal_le_ofReal
  rw [← hx]
  nlinarith [weight_pos a x]

namespace Bridge

variable (d : Bridge σ B) (w : Scaling B n)

instance scaled_finite : IsFiniteMeasure (d.scaled w) := (d.fst w).finite w.ha

theorem ac_scaled : σ ≪ d.scaled w :=
  withDensity_absolutelyContinuous' (measurable_slabDensity n d.hi d.hj w.a w.b).aemeasurable
    (ae_of_all _ fun s => (slabDensity_pos n d.i d.j w.a w.b s).ne')

instance scaled_ne : NeZero (d.scaled w) := by
  constructor
  intro h
  have h' := d.ac_scaled w
  rw [h, Measure.absolutelyContinuous_zero_iff] at h'
  exact d.nonzero h'

end Bridge

/-- Normalization and its square-root Jacobian. -/
def base (σ : Measure S) [IsFiniteMeasure σ] [NeZero σ] : ProbabilityMeasure S :=
  ⟨(σ univ)⁻¹ • σ, inferInstance⟩

def root (σ : Measure S) := Real.sqrt (σ.real univ)

theorem root_pos (σ : Measure S) [IsFiniteMeasure σ] [NeZero σ] : 0 < root σ :=
  Real.sqrt_pos.mpr (ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _))

theorem root_sq (σ : Measure S) : root σ ^ 2 = σ.real univ := Real.sq_sqrt measureReal_nonneg

theorem prob_lintegral (σ : Measure S) [IsFiniteMeasure σ] [NeZero σ] (h : S → ℝ≥0∞) :
    (∫⁻ s, ENNReal.ofReal (root σ ^ 2) * h s ∂(base σ).toMeasure) = ∫⁻ s, h s ∂σ := by
  rw [root_sq, ofReal_measureReal (measure_ne_top _ _), lintegral_const_mul' _ _ (measure_ne_top _ _)]
  change σ univ * (∫⁻ s, h s ∂(σ univ)⁻¹ • σ) = _
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel
    (NeZero.ne _) (measure_ne_top _ _), one_mul]

/-- Exact isometry on squared moduli, before applying the endpoint contraction. -/
theorem prob_isometry (σ : Measure S) [IsFiniteMeasure σ] [NeZero σ] (f : S → ℂ) :
    (∫⁻ s, ENNReal.ofReal (‖(root σ : ℂ) * f s‖ ^ 2) ∂(base σ).toMeasure) =
      ∫⁻ s, ENNReal.ofReal (‖f s‖ ^ 2) ∂σ := by
  simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (root_pos σ), mul_pow,
    ENNReal.ofReal_mul (sq_nonneg (root σ))]
  exact prob_lintegral _ _

/-- A leg is weighted composition along one slab endpoint. Domination is
stated for all nonnegative tests so no choice of representatives is implicit. -/
structure Leg (σ : Measure S) (μ : Measure X) where
  π : S → X
  c : S → ℝ
  meas : Measurable π
  mc : Measurable c
  ac : σ.map π ≪ μ
  pos : ∀ s, 0 < c s
  dom : ∀ h : X → ℝ≥0∞, Measurable h →
    (∫⁻ s, ENNReal.ofReal (c s ^ 2) * h (π s) ∂σ) ≤ ∫⁻ x, h x ∂μ

omit [IsProbabilityMeasure μ] in
theorem Marginal.dom {i : S → X} {a : V μ} [IsFiniteMeasure σ] [NeZero σ]
    (h : Marginal σ i a) (g : X → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ s, ENNReal.ofReal ((root σ / weight a (i s)) ^ 2) * g (i s) ∂(base σ).toMeasure)
      ≤ ∫⁻ x, g x ∂μ := by
  let f := fun x => ENNReal.ofReal ((weight a x ^ 2)⁻¹) * g x
  have hf : Measurable f := ((measurable_weight a).pow_const 2).inv.ennreal_ofReal.mul hg
  simp_rw [div_pow, div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg (root σ)), mul_assoc]
  rw [prob_lintegral]
  change (∫⁻ s, f (i s) ∂σ) ≤ _
  rw [h f hf]
  apply lintegral_mono
  intro x
  dsimp [f]
  rw [← mul_assoc, ← ENNReal.ofReal_mul' (by positivity : 0 ≤ (weight a x ^ 2)⁻¹)]
  apply mul_le_of_le_one_left'
  rw [ENNReal.ofReal_le_one, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (weight_pos a x) 2)]
  nlinarith [weight_pos a x]

def legOfMarginal {i : S → X} {a : V μ} [IsFiniteMeasure σ] [NeZero σ]
    (hi : Measurable i) (hac : σ.map i ≪ μ) (h : Marginal σ i a) :
    Leg (base σ).toMeasure μ where
  π := i
  c s := root σ / weight a (i s)
  meas := hi
  mc := measurable_const.div ((measurable_weight a).comp hi)
  ac := (Measure.smul_absolutelyContinuous.map hi).trans hac
  pos s := div_pos (root_pos σ) (weight_pos a (i s))
  dom := h.dom

namespace Bridge
variable (d : Bridge σ B) (w : Scaling B n)

def enter : Leg (base (d.scaled w)).toMeasure μ :=
  legOfMarginal d.hi (((withDensity_absolutelyContinuous _ _).map d.hi).trans d.left_ac)
    (d.fst w)

def leave : Leg (base (d.scaled w)).toMeasure ν :=
  legOfMarginal d.hj (((withDensity_absolutelyContinuous _ _).map d.hj).trans d.right_ac)
    (d.snd w)

end Bridge

end Ordered.SlabTransfer
end
