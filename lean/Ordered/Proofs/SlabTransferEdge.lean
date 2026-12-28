-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTransferKernel
public import Ordered.Proofs.Chain

/-! Section 24. The full matrix amplitude and the edge interface. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SlabTransfer
open Angular PairEntropy

variable {X Y S T Ω : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure X} {ν : Measure Y} {σ : Measure S} {τ : Measure T}

def density (μ : Measure X) (p : X → ℝ) := μ.withDensity fun x => ENNReal.ofReal (p x)

theorem amplitude_eq {ρ : Measure X} [SigmaFinite μ] {p : X → ℝ}
    (hp : Measurable p) (hn : ∀ x, 0 ≤ p x) (he : ρ = density μ p) :
    amplitude μ ρ =ᵐ[μ] fun x => Real.sqrt (p x) := by
  subst ρ
  filter_upwards [Measure.rnDeriv_withDensity₀ μ hp.aemeasurable.ennreal_ofReal] with x hx
  unfold amplitude density
  rw [hx, ENNReal.toReal_ofReal (hn x)]

def massKernel (p : X → ℝ) (q : Y → ℝ) (K : X × Y → ℝ) (z : X × Y) :=
  Real.sqrt (p z.1) * K z * Real.sqrt (q z.2)

def obsPhase (g : X → ℝ) (h : Y → ℝ) (t : ℝ) (z : X × Y) :=
  t * (h z.2 - g z.1)

def entry (μ : Measure X) (ν : Measure Y) (p g : X → ℝ) (q h : Y → ℝ)
    (K : X × Y → ℝ) (t : ℝ) : ℝ :=
  ∫ z, massKernel p q K z * Real.cos (obsPhase g h t z) ∂μ.prod ν

theorem form_re (a b k g h t : ℝ) :
    ((k : ℂ) * (conj (phasor a (t*g)) * phasor b (t*h))).re =
      a * k * b * Real.cos (t * (h - g)) := by
  have eq : (k : ℂ) * (conj (phasor a (t*g)) * phasor b (t*h)) =
      ((a*k*b : ℝ) : ℂ) * wave (t * h - t * g) := by
    rw [← conj_wave_mul, phasor, phasor, map_mul, Complex.conj_ofReal,
      Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  rw [eq, Complex.re_ofReal_mul, wave, Complex.exp_ofReal_mul_I_re, mul_sub]

variable {K : X × Y → ℝ} {G : H ν →L[ℂ] H μ}
  {ρ : Measure X} {η : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
  {p g : X → ℝ} {r h : Y → ℝ}

/-- Exact matrix identity over the whole product base. -/
theorem Represents.entry (Hk : Represents K G)
    (hp : Measurable p) (np : ∀ x, 0 ≤ p x) (ep : ρ = density μ p)
    (hr : Measurable r) (nr : ∀ y, 0 ≤ r y) (er : η = density ν r)
    (hg : Measurable g) (hh : Measurable h) (t : ℝ) :
    Integrable (fun z => massKernel p r K z * Real.cos (obsPhase g h t z)) (μ.prod ν) ∧
    entry μ ν p g r h K t =
      (⟪marginalState μ ρ t hg, G (marginalState ν η t hh)⟫_ℂ).re := by
  let u := marginalState μ ρ t hg
  let v := marginalState ν η t hh
  have hi := Hk.integrable u v
  have eu : ⇑u =ᵐ[μ] fun x => phasor (Real.sqrt (p x)) (t * g x) := by
    filter_upwards [marginalState_ae (P := ρ) t hg, amplitude_eq hp np ep] with x hx hx'
    exact hx.trans (by rw [hx'])
  have ev : ⇑v =ᵐ[ν] fun y => phasor (Real.sqrt (r y)) (t * h y) := by
    filter_upwards [marginalState_ae (P := η) t hh, amplitude_eq hr nr er] with y hy hy'
    exact hy.trans (by rw [hy'])
  have he : (fun z => (form K u v z).re) =ᵐ[μ.prod ν]
      fun z => massKernel p r K z * Real.cos (obsPhase g h t z) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp eu,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp ev] with z hz hz'
    simp only [Function.comp_apply] at hz hz'
    rw [form, hz, hz']
    exact form_re _ _ _ _ _ _
  refine ⟨hi.re.congr he, (integral_congr_ae he.symm).trans ?_⟩
  exact (integral_re hi).trans (congrArg Complex.re (Hk.matrix u v))

theorem Represents.mass (Hk : Represents K G) (hG : ∀ v, ‖G v‖ ≤ ‖v‖)
    (hp : Measurable p) (np : ∀ x, 0 ≤ p x) (ep : ρ = density μ p)
    (hr : Measurable r) (nr : ∀ y, 0 ≤ r y) (er : η = density ν r) :
    Integrable (massKernel p r K) (μ.prod ν) ∧ (∫ z, massKernel p r K z ∂μ.prod ν) ≤ 1 := by
  have hg : Measurable (fun _ : X => (0:ℝ)) := measurable_const
  have hh : Measurable (fun _ : Y => (0:ℝ)) := measurable_const
  obtain ⟨hi,he⟩ := Hk.entry hp np ep hr nr er hg hh 0
  simp only [SlabTransfer.entry, obsPhase, zero_mul, Real.cos_zero, mul_one] at hi he
  refine ⟨hi, he.trans_le ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))⟩
  have h1 : ρ ≪ μ := ep.symm ▸ withDensity_absolutelyContinuous _ _
  have h2 : η ≪ ν := er.symm ▸ withDensity_absolutelyContinuous _ _
  rw [marginalState_unit h1, one_mul]
  exact (hG _).trans_eq (marginalState_unit h2 _ _)

section Edge

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- A single edge in exactly the real-valued conventions of Chain.Data.
The marginal and pair densities can in particular be Markov.Densities.p and g.
No strict positivity off the tilted support is needed. -/
theorem edge (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (R : SlabRotation μ.toMeasure) (U : SlabRotation ν.toMeasure)
    {α : ℝ} (t : ℝ) {L : H ν.toMeasure →L[ℂ] H μ.toMeasure}
    (Hk : Represents K L) (hL : Bounds R U α L)
    {x : Ω → X} {y : Ω → Y} (hx : Measurable x) (hy : Measurable y)
    (hg : Measurable g) (hh : Measurable h)
    (hp : Measurable p) (np : ∀ x, 0 ≤ p x) (ep : P.map x = density μ.toMeasure p)
    (hr : Measurable r) (nr : ∀ y, 0 ≤ r y) (er : P.map y = density ν.toMeasure r)
    {b : X × Y → ℝ} (hb : Measurable b) (nb : ∀ z, 0 ≤ b z)
    (eb : P.map (fun ω => (x ω,y ω)) = density (μ.toMeasure.prod ν.toMeasure) b)
    (support : ∀ᵐ ω ∂P, 0 < p (x ω) ∧ 0 < K (x ω,y ω) ∧ 0 < r (y ω)) :
    Chain.Edge P α t (fun ω => massKernel p r K (x ω,y ω) / b (x ω,y ω))
      (fun ω => t * (h (y ω) - g (x ω)))
      (∫ ω, Real.sin (t * (g (R.U α (x ω)) - g (x ω))) ∂P)
      (entry μ.toMeasure ν.toMeasure p g r h K t) := by
  let z := fun ω => (x ω,y ω)
  have hz : Measurable z := hx.prodMk hy
  let ρ : ProbabilityMeasure (X × Y) := ⟨P.map z, inferInstance⟩
  have e1 : ρ.toMeasure.fst = density μ.toMeasure p := (Measure.fst_map_prodMk hx hy).trans ep
  have e2 : ρ.toMeasure.snd = density ν.toMeasure r := (Measure.snd_map_prodMk hx hy).trans er
  have hm := Hk.mass hL.norm hp np e1 hr nr e2
  refine ⟨X,Y,_,_,μ,ν,ρ,z,R,U,g,h,hg,hh,L,b,massKernel p r K,
    hz.aemeasurable, rfl, hb.aemeasurable, ae_of_all _ nb, eb, hm.1, ?_, ?_, hm.2,
    EventuallyEq.rfl, EventuallyEq.rfl, rfl, (Hk.entry hp np e1 hr nr e2 hg hh t).2,
    ?_, hL.comm, hL.mode⟩
  · exact ae_of_all _ fun a => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Hk.nonneg _))
      (Real.sqrt_nonneg _)
  · have hm' : Measurable (massKernel p r K) := ((hp.sqrt.comp measurable_fst).mul Hk.meas).mul
      (hr.sqrt.comp measurable_snd)
    apply (ae_map_iff hz.aemeasurable (measurableSet_lt measurable_const hm')).mpr
    filter_upwards [support] with ω hω
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr hω.1) hω.2.1) (Real.sqrt_pos.mpr hω.2.2)
  · have hm' : Measurable (fun a : X × Y => Real.sin (t * (g (R.U α a.1) - g a.1))) :=
      (measurable_const.mul ((hg.comp ((R.preserves α).measurable.comp measurable_fst)).sub
        (hg.comp measurable_fst))).sin
    exact (integral_map hz.aemeasurable hm'.aestronglyMeasurable).symm

end Edge

end Ordered.SlabTransfer
end
