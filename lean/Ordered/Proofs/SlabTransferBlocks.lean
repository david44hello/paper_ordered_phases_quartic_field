-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTransferNetwork
public import Mathlib.Analysis.Complex.OperatorNorm
public import Ordered.Proofs.SlabTransferKernel

/-! Section 24. From a single complex integral operator to the two real blocks. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SlabTransfer
open Angular PairEntropy

variable {X Y S T Ω : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure X} {ν : Measure Y} {σ : Measure S} {τ : Measure T}

variable {K : X × Y → ℝ} {G : H ν →L[ℂ] H μ}

def row (K : X × Y → ℝ) (v : H ν) (x : X) (y : Y) := (K (x,y) : ℂ) * v y

/-- Conventional integral-kernel specification at a slice. Each individual
test has its own exceptional set of rows. -/
structure Rows (K : X × Y → ℝ) (G : H ν →L[ℂ] H μ) : Prop where
  meas : Measurable K
  nonneg : ∀ p, 0 ≤ K p
  formula : ∀ v : H ν, ∀ᵐ x ∂μ,
    Integrable (row K v x) ν ∧ G v x = ∫ y, row K v x y ∂ν

section Rows
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem Represents.row_int (h : Represents K G) (v : H ν) :
    Integrable (fun p : X × Y => row K v p.1 p.2) (μ.prod ν) := by
  let e := memLp_const (μ := μ) (p := 2) (1 : ℂ)
  refine (h.integrable (e.toLp _) v).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp e.coeFn_toLp] with p hp
  simp only [Function.comp_apply] at hp
  simp only [row, form, hp, map_one, one_mul]

/-- Recover the actual operator on rows by testing against indicators. -/
theorem Represents.rows (h : Represents K G) : Rows K G := by
  refine ⟨h.meas,h.nonneg,fun v => (h.row_int v).prod_right_ae.and ?_⟩
  have ha := (Lp.memLp (G v)).integrable (by norm_num)
  have hb := (h.row_int v).integral_prod_left
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => ha.integrableOn) (fun _ _ _ => hb.integrableOn) ?_
  intro s hs hs'
  let e := indicatorConstLp 2 hs hs'.ne (1 : ℂ)
  have he : ⇑e =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have hi := (h.matrix e v).symm
  rw [L2.inner_def, integral_prod _ (h.integrable e v)] at hi
  rw [← integral_indicator hs, ← integral_indicator hs]
  refine Eq.trans ?_ (hi.trans ?_)
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    by_cases xs : x ∈ s <;> simp [hx,xs]
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    by_cases xs : x ∈ s <;> simp [hx,xs,row,form]

/-- Conversely the pointwise expression suffices even for unbounded kernels.
The row formula on the modulus of v provides the absolute Fubini estimate. -/
theorem Rows.represents (h : Rows K G) : Represents K G := by
  have hi (u : H μ) (v : H ν) : Integrable (form K u v) (μ.prod ν) := by
    have hm : Measurable (form K u v) := h.meas.complex_ofReal.mul
      ((Complex.continuous_conj.measurable.comp
        ((Lp.stronglyMeasurable u).measurable.comp measurable_fst)).mul
        ((Lp.stronglyMeasurable v).measurable.comp measurable_snd))
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    constructor
    · filter_upwards [h.formula v] with x hx
      simpa only [row, form, mul_left_comm (conj (u x))] using (hx.1.const_mul (conj (u x)))
    · refine ((Lp.memLp u).norm.integrable_mul (Lp.memLp (G (modulus v))).re).congr ?_
      filter_upwards [h.formula (modulus v)] with x hx
      change ‖u x‖ * (G (modulus v) x).re = _
      have eq : (G (modulus v) x).re = ∫ y, (row K (modulus v) x y).re ∂ν :=
        (congrArg Complex.re hx.2).trans (integral_re hx.1).symm
      rw [eq, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [modulus_ae v] with y hy
      simp only [row, hy, ← Complex.ofReal_mul, Complex.ofReal_re,
        form, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.nonneg _),
        Complex.norm_conj]
      ring
  refine ⟨h.meas,h.nonneg,hi,fun u v => ?_⟩
  rw [integral_prod _ (hi u v), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.formula v] with x hx
  rw [RCLike.inner_apply', hx.2, ← integral_const_mul]
  simp only [row,form,mul_left_comm (conj (u x))]

theorem Represents.adjoint (h : Represents K G) :
    Represents (K ∘ Prod.swap) G.adjoint := by
  have eq (v : H ν) (u : H μ) : form (K ∘ Prod.swap) v u =
      fun p => conj (form K u v p.swap) := by
    funext p
    simp only [form, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, map_mul,
      Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  refine ⟨h.meas.comp measurable_swap,fun p => h.nonneg _,fun v u => ?_,fun v u => ?_⟩
  · rw [eq]
    have hi := (h.integrable u v).swap
    exact hi.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
      hi.aestronglyMeasurable) (ae_of_all _ fun p => by simp)
  · rw [eq, integral_conj, integral_prod_swap, h.matrix, ContinuousLinearMap.adjoint_inner_right,
      inner_conj_symm]

end Rows

/-- Realification is defined on equivalence classes, with its own norm
bound even before using positivity. -/
def includeReal (μ : Measure X) : V μ →L[ℝ] H μ := Complex.ofRealCLM.compLpL 2 μ

def takeReal (μ : Measure X) : H μ →L[ℝ] V μ := Complex.reCLM.compLpL 2 μ

def realOp (G : H ν →L[ℂ] H μ) : V ν →L[ℝ] V μ :=
  (takeReal μ).comp ((G.restrictScalars ℝ).comp (includeReal ν))

theorem includeReal_ae (v : V μ) : ⇑(includeReal μ v) =ᵐ[μ] fun x => (v x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL v

theorem takeReal_ae (u : H μ) : ⇑(takeReal μ u) =ᵐ[μ] fun x => (u x).re :=
  Complex.reCLM.coeFn_compLpL u

theorem realOp_contract (h : ∀ v, ‖G v‖ ≤ ‖v‖) (v : V ν) : ‖realOp G v‖ ≤ ‖v‖ := by
  have hf := Complex.ofRealCLM.norm_compLp_le v
  rw [Complex.ofRealCLM_norm, one_mul] at hf
  have hr := Complex.reCLM.norm_compLp_le (G (includeReal ν v))
  rw [Complex.reCLM_norm, one_mul] at hr
  exact hr.trans ((h _).trans hf)

theorem Rows.realOp_formula (h : Rows K G) (v : V ν) :
    ∀ᵐ x ∂μ, Integrable (fun y => K (x,y) * v y) ν ∧
      realOp G v x = ∫ y, K (x,y) * v y ∂ν := by
  filter_upwards [h.formula (includeReal ν v), takeReal_ae (G (includeReal ν v))]
    with x hx he
  have eq : (fun y => (row K (includeReal ν v) x y).re) =ᵐ[ν]
      fun y => K (x,y) * v y := by
    filter_upwards [includeReal_ae v] with y hy
    rw [row, hy, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨hx.1.re.congr eq,he.trans ?_⟩
  rw [hx.2]
  exact (integral_re hx.1).symm.trans (integral_congr_ae eq)

theorem Rows.pos (h : Rows K G) (v : V ν) (hv : 0 ≤ v) : 0 ≤ realOp G v := by
  rw [← Lp.coeFn_nonneg] at hv ⊢
  filter_upwards [h.realOp_formula v] with x hx
  exact hx.2.symm ▸ integral_nonneg_of_ae (hv.mono fun y hy => mul_nonneg (h.nonneg _) hy)

theorem Rows.lintegral (h : Rows K G) (v : V ν) (hv : 0 ≤ v) :
    ∀ᵐ x ∂μ, ENNReal.ofReal (realOp G v x) =
      ∫⁻ y, ENNReal.ofReal (K (x,y)) * ENNReal.ofReal (v y) ∂ν := by
  rw [← Lp.coeFn_nonneg] at hv
  filter_upwards [h.realOp_formula v] with x hx
  have hn : ∀ᵐ y ∂ν, 0 ≤ K (x,y) * v y := hv.mono fun y hy => mul_nonneg (h.nonneg _) hy
  rw [hx.2, ofReal_integral_eq_lintegral_ofReal hx.1 hn]
  exact lintegral_congr fun y => ENNReal.ofReal_mul (h.nonneg _)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {R : SlabRotation μ} {U : SlabRotation ν}

theorem includeReal_act (R : SlabRotation μ) (θ : Angle) (v : V μ) :
    includeReal μ (realAct R θ v) = R.rotation.act θ (includeReal μ v) := by
  apply Lp.ext
  refine (includeReal_ae _).trans (EventuallyEq.trans ?_
    (Lp.coeFn_compMeasurePreserving (includeReal μ v) (R.preserves θ)).symm)
  exact ((Lp.coeFn_compMeasurePreserving v (R.preserves θ)).fun_comp
    ((↑) : ℝ → ℂ)).trans ((R.preserves θ).quasiMeasurePreserving.ae_eq_comp
      (includeReal_ae v)).symm

theorem takeReal_act (R : SlabRotation μ) (θ : Angle) (u : H μ) :
    takeReal μ (R.rotation.act θ u) = realAct R θ (takeReal μ u) := by
  apply Lp.ext
  refine (takeReal_ae _).trans (EventuallyEq.trans ?_
    (Lp.coeFn_compMeasurePreserving (takeReal μ u) (R.preserves θ)).symm)
  exact ((Lp.coeFn_compMeasurePreserving u (R.preserves θ)).fun_comp
    Complex.re).trans ((R.preserves θ).quasiMeasurePreserving.ae_eq_comp
      (takeReal_ae u)).symm

theorem realOp_comm (hc : ∀ θ v, R.rotation.act θ (G v) = G (U.rotation.act θ v))
    (θ : Angle) (v : V ν) : realAct R θ (realOp G v) = realOp G (realAct U θ v) := by
  change realAct R θ (takeReal μ (G (includeReal ν v))) =
    takeReal μ (G (includeReal ν (realAct U θ v)))
  rw [← takeReal_act, hc, includeReal_act]

theorem adjoint_comm (hc : ∀ θ v, R.rotation.act θ (G v) = G (U.rotation.act θ v))
    (θ : Angle) (v : H μ) :
    U.rotation.act θ (G.adjoint v) = G.adjoint (R.rotation.act θ v) := by
  apply ext_inner_right ℂ
  intro u
  have hu : U.rotation.act θ (U.rotation.act (-θ) u) = u := by
    rw [U.rotation.add, add_neg_cancel, U.rotation.zero]
  rw [← hu, LinearIsometry.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, ← hc θ, LinearIsometry.inner_map_map]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem adjoint_contract (h : ∀ v, ‖G v‖ ≤ ‖v‖) (u : H μ) : ‖G.adjoint u‖ ≤ ‖u‖ := by
  have hn : ‖G‖ ≤ 1 := G.opNorm_le_bound zero_le_one
    (fun x => (h x).trans_eq (one_mul _).symm)
  refine (G.adjoint.le_opNorm u).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) hn

/-- Both off-diagonal real blocks from one complex transfer. -/
def Represents.blocks (h : Represents K G) (R : SlabRotation μ) (U : SlabRotation ν)
    (hn : ∀ v, ‖G v‖ ≤ ‖v‖)
    (hc : ∀ θ v, R.rotation.act θ (G v) = G (U.rotation.act θ v)) : Blocks R U where
  W := realOp G
  W' := realOp G.adjoint
  norm := realOp_contract hn
  norm' := realOp_contract (adjoint_contract hn)
  pos := h.rows.pos
  pos' := h.adjoint.rows.pos
  comm := realOp_comm hc
  comm' := realOp_comm (adjoint_comm hc)

end Ordered.SlabTransfer
end
