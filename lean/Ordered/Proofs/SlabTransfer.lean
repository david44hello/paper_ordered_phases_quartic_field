-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTransferRectangles
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Ordered.Proofs.SlabTransferContinuity

/-!
# Section 24. Slab states and comparison edges

* For a positive interval on a path space, `Joint.ofPath` uses absolute continuity
  of the two endpoints in the product base and the matrix formula on indicator
  rectangles. `Joint.represents` recovers the full kernel formula on L². For a
  given kernel the alternative inputs are `Rows` or `Rectangles`.
* `siteOfPath` keeps all the internal variables. It needs a nonzero contraction
  and a jointly measurable measure-preserving circle action projecting onto the
  two slice actions. Alternatively, `ConditionalAction.site` assembles the raw
  path measure from the joint endpoint law and a Markov bridge. Conditional
  equivariance follows by `bridge_equivariance` for each fixed angle in the
  countably generated setting.
* `Symmetry.site` builds both blocks from the single complex operator, takes
  their Neumann scaling, and normalizes the resulting invariant measure.
  `Bridge.entrance_ae` and `Bridge.exitMap_ae` describe the two contractions
  before the unitary change of base `normalization`.
* For gaps, supply the slice realization and time separation in
  `Bounds.ofPaired`, then use `Joint.gap` or a given kernel representation.
  `Network.rep` and `Network.bounds` implement the two-sided compression.
  `Network.laws` gives the new mass and equality of normalized laws.
  `Network.mass` uses the raw subdivision mass certificate, with the exact
  additional log cost one. `edge` gives the full `Chain.Edge` from tilted
  marginal and pair densities, their support, and measurable observables.

The model must identify the slice and path realizations, including the
rectangle tests, the raw collar vectors and subdivision mass. Markov and
endpoint likelihood comparisons, the tilt and physical observation readouts
are separate inputs when assembling `Chain.Data`.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SlabTransfer
open Angular PairEntropy

variable {X Y S T Ω : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure X} {ν : Measure Y} {σ : Measure S} {τ : Measure T}

open ProbabilityTheory

section Conditional

variable {ρ : Measure X} [IsFiniteMeasure ρ] {B : Kernel X S} [IsMarkovKernel B]

/-- Equivariance for almost every conditional law gives invariance of the
joint interval. The internal transformation can also depend on the endpoints. -/
theorem preserve_compProd {T : X → X} (hT : MeasurePreserving T ρ ρ)
    {W : X × S → S} (hw : Measurable W)
    (he : ∀ᵐ x ∂ρ, MeasurePreserving (fun s => W (x,s)) (B x) (B (T x))) :
    MeasurePreserving (fun p => (T p.1,W p)) (ρ ⊗ₘ B) (ρ ⊗ₘ B) := by
  have hm : Measurable (fun p : X × S => (T p.1, W p)) :=
    (hT.measurable.comp measurable_fst).prodMk hw
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    ← hT.lintegral_comp (Kernel.measurable_kernel_prodMk_left (κ := B) hs)]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  exact hx.measure_preimage ((measurable_prodMk_left (x := T x)) hs).nullMeasurableSet

theorem compProd_comap {T P : X → X} (hT : MeasurePreserving T ρ ρ)
    (hP : Measurable P) (hinv : Function.LeftInverse P T) :
    ρ ⊗ₘ (B.comap T hT.measurable) = (ρ ⊗ₘ B).map (Prod.map P id) := by
  have hm := hP.prodMap (measurable_id (α := S))
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply hs, Measure.compProd_apply (hm hs),
    ← hT.lintegral_comp (Kernel.measurable_kernel_prodMk_left (κ := B) (hm hs))]
  apply lintegral_congr
  intro x
  rw [Kernel.comap_apply]
  congr 1
  ext y
  simp [hinv x]

/-- The converse, by uniqueness of conditional laws. The null set is allowed
to depend on the specified transformation, just as in the slab argument. -/
theorem bridge_equivariance [MeasurableSpace.CountableOrCountablyGenerated X S]
    {T P : X → X} (hT : MeasurePreserving T ρ ρ)
    (hP : Measurable P) (hinv : Function.LeftInverse P T)
    {W : S → S} (hw : Measurable W)
    (h : MeasurePreserving (Prod.map T W) (ρ ⊗ₘ B) (ρ ⊗ₘ B)) :
    ∀ᵐ x ∂ρ, MeasurePreserving W (B x) (B (T x)) := by
  have eq : ρ ⊗ₘ (B.map W) = ρ ⊗ₘ (B.comap T hT.measurable) := by
    rw [Measure.compProd_map hw, compProd_comap hT hP hinv]
    conv_rhs => rw [← h.map_eq]
    rw [Measure.map_map (hP.prodMap measurable_id) h.measurable]
    congr 1
    ext p <;> simp [hinv p.1]
  filter_upwards [Kernel.ae_eq_of_compProd_eq eq] with x hx
  exact ⟨hw, by rwa [Kernel.map_apply _ hw, Kernel.comap_apply] at hx⟩

end Conditional

section Slab
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {ρ : Measure (X × Y)} [IsFiniteMeasure ρ] {G : H ν →L[ℂ] H μ}
  {R : SlabRotation μ} {U : SlabRotation ν} (B : Kernel (X × Y) S) [IsMarkovKernel B]

def Joint.disintegrated (h : Joint ρ G) :
    EndpointLaw (ρ ⊗ₘ B) μ ν (jointKernel μ ν ρ) where
  i p := p.1.1
  j p := p.1.2
  hi := measurable_fst.comp measurable_fst
  hj := measurable_snd.comp measurable_fst
  joint := (Measure.fst_compProd ρ B).trans (jointKernel_law h.ac)

theorem nonzero_compProd (hne : ρ ≠ 0) : ρ ⊗ₘ B ≠ 0 := by
  intro h
  apply hne
  have hzero := Measure.compProd_apply_univ (μ := ρ) (κ := B)
  rw [h, zero_apply] at hzero
  exact Measure.measure_univ_eq_zero.mp hzero.symm

/-- Physical covariance input at the bridge level. No topology on the
remaining path variables S is needed. -/
structure ConditionalAction (B : Kernel (X × Y) S) (ρ : Measure (X × Y))
    (R : SlabRotation μ) (U : SlabRotation ν) where
  act : Angle → S → S
  meas : Measurable (Function.uncurry act)
  zero : act 0 = id
  add : ∀ θ φ, act (θ + φ) = act φ ∘ act θ
  cov : ∀ θ, ∀ᵐ p ∂ρ, MeasurePreserving (act θ) (B p) (B (R.U θ p.1, U.U θ p.2))

namespace ConditionalAction

variable {B} (A : ConditionalAction B ρ R U)
  (h : Joint ρ G) (hc : ∀ θ v, R.rotation.act θ (G v) = G (U.rotation.act θ v))

def symmetry (A : ConditionalAction B ρ R U) (h : Joint ρ G)
    (hc : ∀ θ v, R.rotation.act θ (G v) = G (U.rotation.act θ v)) :
    Symmetry (h.disintegrated B) R U where
  act θ p := ((R.U θ p.1.1, U.U θ p.1.2), A.act θ p.2)
  preserves θ := preserve_compProd (h.preserves hc θ)
    (W := fun p => A.act θ p.2)
    (A.meas.comp (measurable_const.prodMk measurable_snd)) (A.cov θ)
  zero := by ext p <;> simp only [R.zero, U.zero, A.zero, id_eq]
  add θ φ := by ext p <;> simp only [R.add, U.add, A.add, Function.comp_apply]
  left _ := EventuallyEq.rfl
  right _ := EventuallyEq.rfl

theorem measurable_symmetry (mR : Measurable (Function.uncurry R.U))
    (mU : Measurable (Function.uncurry U.U)) :
    Measurable (Function.uncurry (A.symmetry h hc).act) :=
  ((mR.comp (measurable_fst.prodMk
    (measurable_fst.comp (measurable_fst.comp measurable_snd)))).prodMk
    (mU.comp (measurable_fst.prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_snd))))).prodMk
    (A.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- Slab construction for a supplied Markov bridge. G is needed only through
indicator matrix elements, a norm contraction, and rotation intertwining. -/
def site (A : ConditionalAction B ρ R U) (h : Joint ρ G)
    (hc : ∀ θ v, R.rotation.act θ (G v) = G (U.rotation.act θ v))
    (n : ℕ) (hn : ∀ v, ‖G v‖ ≤ ‖v‖) (hne : ρ ≠ 0)
    (mR : Measurable (Function.uncurry R.U))
    (mU : Measurable (Function.uncurry U.U)) : Site n (ρ ⊗ₘ B) μ ν :=
  (A.symmetry h hc).site n (A.measurable_symmetry h hc mR mU)
    (nonzero_compProd B hne) h.represents hn

/-- The explicit interval state uses precisely the given two endpoint
projections and the product rotation on paths. -/
theorem site_projections (A : ConditionalAction B ρ R U) (h : Joint ρ G)
    (hc : ∀ θ v, R.rotation.act θ (G v) = G (U.rotation.act θ v))
    (n : ℕ) (hn : ∀ v, ‖G v‖ ≤ ‖v‖) (hne : ρ ≠ 0)
    (mR : Measurable (Function.uncurry R.U))
    (mU : Measurable (Function.uncurry U.U)) :
    let d := A.site h hc n hn hne mR mU
    d.enter.π = (fun p => p.1.1) ∧ d.leave.π = (fun p => p.1.2) ∧
      d.rot.U = fun θ p => ((R.U θ p.1.1, U.U θ p.1.2), A.act θ p.2) :=
  ⟨rfl, rfl, rfl⟩

end ConditionalAction
end Slab

section Unitary

variable (σ : Measure S) [IsFiniteMeasure σ] [NeZero σ]

/-- Multiplication by the square root of the mass, independently of
the marginal contraction. -/
def normalizeLeg : Leg (base σ).toMeasure σ where
  π := id
  c _ := root σ
  meas := measurable_id
  mc := measurable_const
  ac := by rw [Measure.map_id]; exact Measure.smul_absolutelyContinuous
  pos _ := root_pos σ
  dom h _ := (prob_lintegral σ h).le

theorem normalization_norm (v : H σ) : ‖(normalizeLeg σ).lift v‖ = ‖v‖ := by
  have h : ENNReal.ofReal (‖(normalizeLeg σ).lift v‖ ^ 2) = ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [← norm_sq_lintegral, ← norm_sq_lintegral]
    refine Eq.trans (lintegral_congr_ae ?_) (prob_isometry σ v)
    exact ((normalizeLeg σ).lift_ae v).fun_comp (fun c => ENNReal.ofReal (‖c‖ ^ 2))
  have e := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

def normalizeL : H σ →ₗᵢ[ℂ] H (base σ).toMeasure :=
  ⟨(normalizeLeg σ).lift.toLinearMap, normalization_norm σ⟩

theorem normalizeL_ae (v : H σ) :
    ⇑(normalizeL σ v) =ᵐ[(base σ).toMeasure] fun s => (root σ : ℂ) * v s :=
  (normalizeLeg σ).lift_ae v

theorem normalization_surjective : Function.Surjective (normalizeL σ) := by
  intro v
  have he : σ univ • (base σ).toMeasure = σ := by
    change σ univ • ((σ univ)⁻¹ • σ) = σ
    rw [smul_smul, ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top _ _), one_smul]
  have hm := (Lp.memLp v).of_measure_le_smul (measure_ne_top σ univ) (le_of_eq he.symm)
  let f := hm.toLp _
  let u := ((root σ : ℂ)⁻¹) • f
  refine ⟨u, Lp.ext ((normalizeL_ae σ u).trans ?_)⟩
  have hac : (base σ).toMeasure ≪ σ := Measure.smul_absolutelyContinuous
  have hr : (root σ : ℂ) ≠ 0 := by exact_mod_cast (root_pos σ).ne'
  filter_upwards [hac.ae_eq (Lp.coeFn_smul ((root σ : ℂ)⁻¹) f),
    hac.ae_eq hm.coeFn_toLp] with s hs ht
  change f s = v s at ht
  dsimp only [u]
  rw [hs, Pi.smul_apply, ht, smul_eq_mul, mul_inv_cancel_left₀ hr]

/-- The full unitary change of the finite slab measure to a probability. -/
def normalization : H σ ≃ₗᵢ[ℂ] H (base σ).toMeasure :=
  LinearIsometryEquiv.ofSurjective (normalizeL σ) (normalization_surjective σ)

theorem normalization_ae (v : H σ) :
    ⇑(normalization σ v) =ᵐ[(base σ).toMeasure] fun s => (root σ : ℂ) * v s :=
  normalizeL_ae σ v

end Unitary

section OffDiagonal

theorem realPart_inner (v : V μ) (u : H μ) :
    ⟪v, takeReal μ u⟫_ℝ = (⟪includeReal μ v, u⟫_ℂ).re := by
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ (integral_re (L2.integrable_inner (𝕜 := ℂ) (includeReal μ v) u))
  apply integral_congr_ae
  filter_upwards [takeReal_ae u,includeReal_ae v] with x hu hv
  change ⟪v x,takeReal μ u x⟫_ℝ = (⟪includeReal μ v x,u x⟫_ℂ).re
  rw [hu,hv,RCLike.inner_apply',RCLike.inner_apply',Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  rfl

theorem realOp_inner (G : H ν →L[ℂ] H μ) (v : V μ) (u : V ν) :
    ⟪v,realOp G u⟫_ℝ = (⟪includeReal μ v,G (includeReal ν u)⟫_ℂ).re :=
  realPart_inner _ _

/-- The reverse block built above is literally the real Hilbert adjoint. -/
theorem realOp_adjoint (G : H ν →L[ℂ] H μ) : realOp G.adjoint = (realOp G).adjoint := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm v (realOp G u),
    realOp_inner, realOp_inner, ContinuousLinearMap.adjoint_inner_right]
  exact inner_re_symm (𝕜 := ℂ) (G (includeReal ν u)) (includeReal μ v)

/-- A real kernel does not discard any imaginary component by realification. -/
theorem Rows.includeReal_realOp {K : X × Y → ℝ} {G : H ν →L[ℂ] H μ}
    (h : Rows K G) (v : V ν) : includeReal μ (realOp G v) = G (includeReal ν v) := by
  apply Lp.ext
  filter_upwards [includeReal_ae (realOp G v),h.realOp_formula v,h.formula (includeReal ν v)]
    with x he hr hc
  rw [he, hr.2, hc.2, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [includeReal_ae v] with y hy
  rw [row,hy,Complex.ofReal_mul]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {R : SlabRotation μ} {U : SlabRotation ν} {B : Blocks R U} {n : ℕ}

omit [IsProbabilityMeasure ν] in
theorem schur_equation {W : V ν →L[ℝ] V μ} {a : V μ} {b : V ν}
    (ha : ones μ ≤ a) (he : a = ones μ + (q n)⁻¹ • W b) :
    ∀ᵐ x ∂μ, W b x = q n * (weight a x - 1) := by
  have e : ⇑a =ᵐ[μ] ⇑(ones μ + (q n)⁻¹ • W b) := by rw [← he]
  filter_upwards [e,Lp.coeFn_add (ones μ) ((q n)⁻¹ • W b),
    Lp.coeFn_smul (q n)⁻¹ (W b), ones_ae μ, weight_ae a ha] with x hx hx' hx'' h1 hw
  rw [hw,hx,hx',Pi.add_apply,h1,hx'',add_sub_cancel_left,Pi.smul_apply,smul_eq_mul,
    mul_inv_cancel_left₀ (q_pos n).ne']

theorem Scaling.schur (w : Scaling B n) :
    (∀ᵐ x ∂μ, B.W w.b x ≤ q n * weight w.a x) ∧
    (∀ᵐ y ∂ν, B.W' w.a y ≤ q n * weight w.b y) := by
  constructor
  · filter_upwards [schur_equation (W := B.W) w.ha w.left] with x hx
    exact hx.trans_le (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (q_pos n).le)
  · filter_upwards [schur_equation (W := B.W') w.hb w.right] with y hy
    exact hy.trans_le (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (q_pos n).le)

end OffDiagonal

section BeforeNormalization

/-- Undoing the last (unitary) base change recovers the division by the
Neumann weight on the original finite reweighted measure. -/
theorem denormalize_leg (σ : Measure S) [IsFiniteMeasure σ] [NeZero σ]
    (l : Leg (base σ).toMeasure μ) (a : S → ℝ)
    (hc : ∀ s, l.c s = root σ / a s) (u : H μ) :
    ⇑((normalization σ).symm (l.lift u)) =ᵐ[σ]
      fun s => u (l.π s) / (a s : ℂ) := by
  have ha : σ ≪ (base σ).toMeasure :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top σ _))
  have e := normalization_ae σ ((normalization σ).symm (l.lift u))
  rw [LinearIsometryEquiv.apply_symm_apply] at e
  have hr : (root σ : ℂ) ≠ 0 := by exact_mod_cast (root_pos σ).ne'
  filter_upwards [ha.ae_eq e,ha.ae_eq (l.lift_ae u)] with s hs hs'
  apply mul_left_cancel₀ hr
  rw [← hs, hs', hc, Complex.ofReal_div]
  ring

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {R : SlabRotation μ} {U : SlabRotation ν} {B : Blocks R U} {n : ℕ}

namespace Bridge

variable (d : Bridge σ B) (w : Scaling B n)

def entrance : H μ →L[ℂ] H (d.scaled w) :=
  (normalization (d.scaled w)).symm.toLinearIsometry.toContinuousLinearMap.comp (d.enter w).lift

def exitMap : H ν →L[ℂ] H (d.scaled w) :=
  (normalization (d.scaled w)).symm.toLinearIsometry.toContinuousLinearMap.comp (d.leave w).lift

theorem entrance_ae (u : H μ) :
    ⇑(d.entrance w u) =ᵐ[d.scaled w] fun s => u (d.i s) / (weight w.a (d.i s) : ℂ) :=
  denormalize_leg _ (d.enter w) (weight w.a ∘ d.i) (fun _ => rfl) u

theorem exitMap_ae (v : H ν) :
    ⇑(d.exitMap w v) =ᵐ[d.scaled w] fun s => v (d.j s) / (weight w.b (d.j s) : ℂ) :=
  denormalize_leg _ (d.leave w) (weight w.b ∘ d.j) (fun _ => rfl) v

theorem entrance_norm (u : H μ) : ‖d.entrance w u‖ ≤ ‖u‖ :=
  ((normalization (d.scaled w)).symm.norm_map _).trans_le ((d.enter w).contract u)

theorem exitMap_norm (v : H ν) : ‖d.exitMap w v‖ ≤ ‖v‖ :=
  ((normalization (d.scaled w)).symm.norm_map _).trans_le ((d.leave w).contract v)

end Bridge
end BeforeNormalization

section Nonzero

theorem EndpointLaw.nonzero {K : X × Y → ℝ} {G : H ν →L[ℂ] H μ}
    (d : EndpointLaw σ μ ν K) (h : Represents K G) (hne : G ≠ 0) : σ ≠ 0 := by
  intro hs
  apply hne
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have hz (f : S → ℂ) : ∫ s, f s ∂σ = 0 := by rw [hs,integral_zero_measure]
  rw [d.matrix h, hz]
  simp

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem Joint.nonzero {ρ : Measure (X × Y)} [IsFiniteMeasure ρ] {G : H ν →L[ℂ] H μ}
    (h : Joint ρ G) (hne : G ≠ 0) : ρ ≠ 0 := by
  let d : EndpointLaw ρ μ ν (jointKernel μ ν ρ) :=
    ⟨Prod.fst,Prod.snd,measurable_fst,measurable_snd,
      (Measure.map_id).trans (jointKernel_law h.ac)⟩
  exact d.nonzero h.represents hne

end Nonzero

section PathLaw

variable [IsFiniteMeasure σ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {G : H ν →L[ℂ] H μ} {i : S → X} {j : S → Y}
  {R : SlabRotation μ} {U : SlabRotation ν}

omit [IsFiniteMeasure σ] in
/-- Identify an interval on its original path space. Only events at the
two endpoints are used to recover the normalized integral operator. -/
theorem Joint.ofPath (hi : Measurable i) (hj : Measurable j)
    (hac : σ.map (fun s => (i s,j s)) ≪ μ.prod ν)
    (test : ∀ (a : Set X) (b : Set Y) (ha : MeasurableSet a) (hb : MeasurableSet b),
      ⟪ind μ ha,G (ind ν hb)⟫_ℂ = (σ.real (i ⁻¹' a ∩ j ⁻¹' b) : ℂ)) :
    Joint (σ.map (fun s => (i s,j s))) G where
  ac := hac
  rect a b ha hb := by
    rw [test a b ha hb, Measure.real, Measure.real,
      Measure.map_apply (hi.prodMk hj) (ha.prod hb)]
    rfl

def EndpointLaw.ofMap (hi : Measurable i) (hj : Measurable j)
    (hac : σ.map (fun s => (i s,j s)) ≪ μ.prod ν) :
    EndpointLaw σ μ ν (jointKernel μ ν (σ.map (fun s => (i s,j s)))) :=
  ⟨i,j,hi,hj,jointKernel_law hac⟩

/-- Construct the site on an arbitrary given path space, without selecting
a conditional kernel. The bridge variables remain part of S. Each coordinate
identity may hold off a θ-dependent null set. -/
def siteOfPath (n : ℕ) (hi : Measurable i) (hj : Measurable j)
    (joint : Joint (σ.map (fun s => (i s,j s))) G)
    (hn : ∀ v, ‖G v‖ ≤ ‖v‖) (hne : G ≠ 0)
    (V : Angle → S → S) (hm : Measurable (Function.uncurry V))
    (hp : ∀ θ, MeasurePreserving (V θ) σ σ)
    (hz : V 0 = id) (ha : ∀ θ φ, V (θ + φ) = V φ ∘ V θ)
    (left : ∀ θ, i ∘ V θ =ᵐ[σ] R.U θ ∘ i)
    (right : ∀ θ, j ∘ V θ =ᵐ[σ] U.U θ ∘ j) : Site n σ μ ν :=
  let d := EndpointLaw.ofMap hi hj joint.ac
  let A : Symmetry d R U := ⟨V,hp,hz,ha,left,right⟩
  A.site n hm (d.nonzero joint.represents hne) joint.represents hn

/-- Both endpoint evaluations and the rotation of this site are the input
maps, without any change of the observation space. -/
theorem siteOfPath_projections (n : ℕ) (hi : Measurable i) (hj : Measurable j)
    (joint : Joint (σ.map (fun s => (i s,j s))) G)
    (hn : ∀ v, ‖G v‖ ≤ ‖v‖) (hne : G ≠ 0)
    (V : Angle → S → S) (hm : Measurable (Function.uncurry V))
    (hp : ∀ θ, MeasurePreserving (V θ) σ σ)
    (hz : V 0 = id) (ha : ∀ θ φ, V (θ + φ) = V φ ∘ V θ)
    (left : ∀ θ, i ∘ V θ =ᵐ[σ] R.U θ ∘ i)
    (right : ∀ θ, j ∘ V θ =ᵐ[σ] U.U θ ∘ j) :
    let d := siteOfPath n hi hj joint hn hne V hm hp hz ha left right
    d.enter.π = i ∧ d.leave.π = j ∧ d.rot.U = V ∧ d.left = R ∧ d.right = U :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end PathLaw

end Ordered.SlabTransfer
end
