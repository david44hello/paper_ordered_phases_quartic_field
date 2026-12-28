-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTransferContinuity
public import Ordered.Proofs.SlabTransferBlocks
public import Ordered.Proofs.SlabTransferNetwork

/-! Section 24. From endpoint rectangles to the full L² kernel formula. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SlabTransfer
open Angular PairEntropy

variable {X Y S T Ω : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure X} {ν : Measure Y} {σ : Measure S} {τ : Measure T}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K : X × Y → ℝ} {G : H ν →L[ℂ] H μ}

def ind (μ : Measure X) [IsProbabilityMeasure μ] {s : Set X} (hs : MeasurableSet s) : H μ :=
  indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ)

theorem ind_inner {s : Set X} (hs : MeasurableSet s) (v : H μ) :
    ⟪ind μ hs,v⟫_ℂ = ∫ x in s, v x ∂μ :=
  L2.inner_indicatorConstLp_one hs _ _

/-- The only matrix tests required are on indicator functions. -/
structure Rectangles (K : X × Y → ℝ) (G : H ν →L[ℂ] H μ) : Prop where
  meas : Measurable K
  pos : ∀ p, 0 ≤ K p
  int : Integrable K (μ.prod ν)
  rect : ∀ (s : Set X) (t : Set Y) (hs : MeasurableSet s) (ht : MeasurableSet t),
    ⟪ind μ hs,G (ind ν ht)⟫_ℂ = ((∫ p in s ×ˢ t, K p ∂μ.prod ν : ℝ) : ℂ)

namespace Rectangles

variable (r : Rectangles K G)

/-- The adjoint on an indicator is a column integral. In particular its
value at the constant vector one controls absolute integrability on every
right L² input. -/
theorem column (r : Rectangles K G) {s : Set X} (hs : MeasurableSet s) :
    ⇑(G.adjoint (ind μ hs)) =ᵐ[ν] fun y => ((∫ x in s, K (x,y) ∂μ : ℝ) : ℂ) := by
  have hi : Integrable K ((μ.restrict s).prod ν) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact r.int.restrict
  have ha := (Lp.memLp (G.adjoint (ind μ hs))).integrable (by norm_num)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => ha.integrableOn) (fun _ _ _ => hi.integral_prod_right.ofReal.integrableOn) ?_
  intro t ht _
  have hr : Integrable K ((μ.restrict s).prod (ν.restrict t)) := by
    rw [Measure.prod_restrict]
    exact r.int.restrict
  rw [← ind_inner ht, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (𝕜 := ℂ) (G (ind ν ht)) (ind μ hs), r.rect s t hs ht,
    Complex.conj_ofReal, ← Measure.prod_restrict, integral_prod_symm _ hr, integral_complex_ofReal]

theorem integrable_rows (r : Rectangles K G) (v : H ν) :
    Integrable (fun p : X × Y => row K v p.1 p.2) (μ.prod ν) := by
  have hm : Measurable (fun p : X × Y => row K v p.1 p.2) :=
    r.meas.complex_ofReal.mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · filter_upwards [r.int.prod_left_ae] with y hy
    exact hy.ofReal.mul_const (v y)
  · refine ((Lp.memLp (G.adjoint (ind μ MeasurableSet.univ))).re.integrable_mul
      (Lp.memLp v).norm).congr ?_
    filter_upwards [r.column MeasurableSet.univ] with y hy
    change (G.adjoint (ind μ MeasurableSet.univ) y).re * ‖v y‖ = _
    rw [hy, Complex.ofReal_re, Measure.restrict_univ, ← integral_mul_const]
    simp only [row, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (r.pos _)]

theorem rows (r : Rectangles K G) : Rows K G := by
  refine ⟨r.meas,r.pos,fun v => (r.integrable_rows v).prod_right_ae.and ?_⟩
  let F := fun p : X × Y => row K v p.1 p.2
  have hi : Integrable F (μ.prod ν) := r.integrable_rows v
  have ha := (Lp.memLp (G v)).integrable (by norm_num)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => ha.integrableOn) (fun _ _ _ => hi.integral_prod_left.integrableOn) ?_
  intro s hs _
  have hr : Integrable F ((μ.restrict s).prod ν) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hi.restrict
  rw [← ind_inner hs, ← ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  refine Eq.trans ?_ ((integral_prod_symm F hr).symm.trans (integral_prod F hr))
  apply integral_congr_ae
  filter_upwards [r.column hs] with y hy
  rw [RCLike.inner_apply', hy, Complex.conj_ofReal]
  simp only [F, row, integral_mul_const, integral_complex_ofReal]

theorem represents (r : Rectangles K G) : Represents K G := r.rows.represents

end Rectangles

/-- On the physical side one can supply the finite joint endpoint law ρ
directly. Its derivative with respect to the product is the kernel. -/
def jointKernel (μ : Measure X) (ν : Measure Y) (ρ : Measure (X × Y)) (p : X × Y) : ℝ :=
  (ρ.rnDeriv (μ.prod ν) p).toReal

theorem jointKernel_law {ρ : Measure (X × Y)} [IsFiniteMeasure ρ]
    (h : ρ ≪ μ.prod ν) : ρ = density (μ.prod ν) (jointKernel μ ν ρ) := by
  refine (Measure.withDensity_rnDeriv_eq _ _ h).symm.trans (withDensity_congr_ae ?_)
  exact (ofReal_toReal_ae_eq (Measure.rnDeriv_lt_top ρ (μ.prod ν))).symm

theorem represents_of_joint {ρ : Measure (X × Y)} [IsFiniteMeasure ρ]
    (h : ρ ≪ μ.prod ν)
    (rect : ∀ (s : Set X) (t : Set Y) (hs : MeasurableSet s) (ht : MeasurableSet t),
      ⟪ind μ hs,G (ind ν ht)⟫_ℂ = (ρ.real (s ×ˢ t) : ℂ)) :
    Represents (jointKernel μ ν ρ) G := by
  apply Rectangles.represents
  refine ⟨(Measure.measurable_rnDeriv _ _).ennreal_toReal, fun _ => ENNReal.toReal_nonneg,
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne, ?_⟩
  intro s t hs ht
  rw [rect s t hs ht]
  have he := withDensity_real_apply_eq_integral
    (μ := μ.prod ν) (Measure.measurable_rnDeriv ρ (μ.prod ν)).aemeasurable
    ((Measure.rnDeriv_lt_top ρ (μ.prod ν)).mono fun _ hx _ => hx)
    (hs.prod ht).nullMeasurableSet
  rw [Measure.withDensity_rnDeriv_eq _ _ h] at he
  exact congrArg ((↑) : ℝ → ℂ) he

variable {ρ : Measure (X × Y)} [IsFiniteMeasure ρ]
  {R : SlabRotation μ} {U : SlabRotation ν}

/-- On the slice spaces only the joint law on rectangles has to be
identified with the Section 23 operator. This applies to gaps and slabs. -/
structure Joint (ρ : Measure (X × Y)) (G : H ν →L[ℂ] H μ) : Prop where
  ac : ρ ≪ μ.prod ν
  rect : ∀ (s : Set X) (t : Set Y) (hs : MeasurableSet s) (ht : MeasurableSet t),
    ⟪ind μ hs,G (ind ν ht)⟫_ℂ = (ρ.real (s ×ˢ t) : ℂ)

theorem Joint.represents (h : Joint ρ G) : Represents (jointKernel μ ν ρ) G :=
  represents_of_joint h.ac h.rect

def Joint.gap (h : Joint ρ G) {α : ℝ} (hb : Bounds R U α G) : Gap α R U :=
  ⟨_,_,h.represents,hb⟩

theorem ind_act (R : SlabRotation μ) (θ : Angle) {s : Set X} (hs : MeasurableSet s) :
    ind μ ((R.preserves θ).measurable hs) = R.rotation.act θ (ind μ hs) := by
  have e : ⇑(ind μ hs) =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have e' : ⇑(ind μ ((R.preserves θ).measurable hs)) =ᵐ[μ]
      (R.U θ ⁻¹' s).indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  apply Lp.ext
  refine e'.trans (EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ _).symm)
  filter_upwards [(R.preserves θ).quasiMeasurePreserving.ae_eq_comp e] with x hx
  change _ = ind μ hs (R.U θ x)
  rw [show ind μ hs (R.U θ x) = s.indicator (fun _ => (1:ℂ)) (R.U θ x) from hx]
  by_cases h : R.U θ x ∈ s <;> simp [h]

/-- Rotation covariance of the unweighted endpoint law follows from
operator equivariance. -/
theorem Joint.preserves (h : Joint ρ G)
    (hc : ∀ θ v, R.rotation.act θ (G v) = G (U.rotation.act θ v)) (θ : Angle) :
    MeasurePreserving (Prod.map (R.U θ) (U.U θ)) ρ ρ := by
  have hm : Measurable (Prod.map (R.U θ) (U.U θ)) :=
    ((R.preserves θ).measurable.comp measurable_fst).prodMk
      ((U.preserves θ).measurable.comp measurable_snd)
  refine ⟨hm, Measure.ext_prod ?_⟩
  intro s t hs ht
  rw [Measure.map_apply hm (hs.prod ht)]
  change ρ ((R.U θ ⁻¹' s) ×ˢ (U.U θ ⁻¹' t)) = ρ (s ×ˢ t)
  have e := h.rect _ _ ((R.preserves θ).measurable hs) ((U.preserves θ).measurable ht)
  rw [ind_act R θ hs, ind_act U θ ht, ← hc, LinearIsometry.inner_map_map, h.rect s t hs ht,
    Complex.ofReal_inj] at e
  exact (ofReal_measureReal (measure_ne_top ρ _)).symm.trans
    ((congrArg ENNReal.ofReal e.symm).trans (ofReal_measureReal (measure_ne_top ρ _)))

end Ordered.SlabTransfer
end
