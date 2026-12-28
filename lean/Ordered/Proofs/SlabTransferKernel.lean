-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTransferLeg
public import Mathlib.MeasureTheory.Order.Group.Lattice

/-! Section 24. Kernel integrals and the compressed gap. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SlabTransfer
open Angular PairEntropy

variable {X Y S T Ω : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure X} {ν : Measure Y} {σ : Measure S} {τ : Measure T}

/-- Weak integral representation. The section 23 operator acts on the **slice**
variables. No boundedness or Hilbert--Schmidt assumption on K is used. -/
def form (K : X × Y → ℝ) (u : X → ℂ) (v : Y → ℂ) (p : X × Y) :=
  (K p : ℂ) * (conj (u p.1) * v p.2)

structure Represents (K : X × Y → ℝ) (G : H ν →L[ℂ] H μ) : Prop where
  meas : Measurable K
  nonneg : ∀ p, 0 ≤ K p
  integrable : ∀ (u : H μ) (v : H ν), Integrable (form K u v) (μ.prod ν)
  matrix : ∀ (u : H μ) (v : H ν), (∫ p, form K u v p ∂μ.prod ν) = ⟪u,G v⟫_ℂ

theorem form_bdd [SFinite μ] [SFinite ν] {K : X × Y → ℝ} {u : X → ℂ} {v : Y → ℂ} {c : ℝ}
    (hK : Measurable K) (hb : ∀ p, |K p| ≤ c) (hu : Integrable u μ) (hv : Integrable v ν) :
    Integrable (form K u v) (μ.prod ν) := by
  have hm := (hu.norm.mul_prod hv.norm).const_mul c
  apply hm.mono'
  · have h1 := hu.aestronglyMeasurable
    have h2 := hv.aestronglyMeasurable
    exact hK.complex_ofReal.aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable h1.comp_fst).mul h2.comp_snd)
  · refine ae_of_all _ fun p => ?_
    simp only [form, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hb p) (by positivity)

namespace Leg

variable (l : Leg σ μ)

def charged (u : H σ) (s : S) : ℂ := (l.c s : ℂ) * u s

theorem charged_meas (u : H σ) : Measurable (l.charged u) :=
  l.mc.complex_ofReal.mul (Lp.stronglyMeasurable u).measurable

variable [IsProbabilityMeasure μ]

theorem c_mem : MemLp (fun s => (l.c s : ℂ)) 2 σ := by
  let z := memLp_const (μ := μ) (p := 2) (1 : ℂ)
  refine (l.pull_mem (z.toLp _)).ae_eq ?_
  filter_upwards [l.quasi.ae_eq_comp z.coeFn_toLp] with s hs
  simp only [Function.comp_apply] at hs
  simp only [pull, hs, mul_one]

theorem charged_int (u : H σ) : Integrable (l.charged u) σ :=
  l.c_mem.integrable_mul (Lp.memLp u)

theorem project (v : H σ) {f : X → ℝ} {c : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ c) :
    (∫ s, (f (l.π s) : ℂ) * l.charged v s ∂σ) =
      ∫ x, (f x : ℂ) * (l.lift.adjoint v) x ∂μ := by
  have hm : MemLp (fun x => (f x : ℂ)) 2 μ :=
    MemLp.of_bound hf.complex_ofReal.aestronglyMeasurable c (ae_of_all _ fun x => by
      simpa using hb x)
  let w := hm.toLp _
  have hw : ⇑w =ᵐ[μ] fun x => (f x : ℂ) := hm.coeFn_toLp
  have hi := (ContinuousLinearMap.adjoint_inner_right l.lift w v).symm
  rw [L2.inner_def, L2.inner_def] at hi
  refine Eq.trans ?_ (hi.trans ?_)
  · apply integral_congr_ae
    filter_upwards [l.lift_ae w, l.quasi.ae_eq_comp hw] with s hs he
    change w (l.π s) = (f (l.π s) : ℂ) at he
    rw [RCLike.inner_apply', hs, he, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    unfold charged
    ring
  · apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [RCLike.inner_apply', hx, Complex.conj_ofReal]

theorem project_conj (v : H σ) {f : X → ℝ} {c : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ c) :
    (∫ s, (f (l.π s) : ℂ) * conj (l.charged v s) ∂σ) =
      ∫ x, (f x : ℂ) * conj ((l.lift.adjoint v) x) ∂μ := by
  have e := congrArg (conj : ℂ → ℂ) (l.project v hf hb)
  simp only [← integral_conj, map_mul, Complex.conj_ofReal] at e
  exact e

end Leg

def coords (l : Leg σ μ) (d : Leg τ ν) (p : S × T) := (l.π p.1, d.π p.2)

theorem coords_meas (l : Leg σ μ) (d : Leg τ ν) : Measurable (coords l d) :=
  (l.meas.comp measurable_fst).prodMk (d.meas.comp measurable_snd)

def kernel (l : Leg σ μ) (d : Leg τ ν) (K : X × Y → ℝ) (p : S × T) :=
  l.c p.1 * K (coords l d p) * d.c p.2

theorem kernel_meas (l : Leg σ μ) (d : Leg τ ν) {K : X × Y → ℝ} (hK : Measurable K) :
    Measurable (kernel l d K) :=
  ((l.mc.comp measurable_fst).mul (hK.comp (coords_meas l d))).mul (d.mc.comp measurable_snd)

theorem kernel_form (l : Leg σ μ) (d : Leg τ ν) (K : X × Y → ℝ) (u : H σ) (v : H τ) :
    form (kernel l d K) u v = form (K ∘ coords l d) (l.charged u) (d.charged v) := by
  ext p
  simp only [form, Leg.charged, kernel, Function.comp_apply, Complex.ofReal_mul,
    map_mul, Complex.conj_ofReal]
  ring

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]

/-- Compressing a bounded kernel can be done by Fubini and the defining
property of the two adjoints. The factors c are allowed to be unbounded. -/
theorem bounded_matrix (l : Leg σ μ) (d : Leg τ ν) {K : X × Y → ℝ}
    {c : ℝ} (hK : Measurable K) (hb : ∀ p, |K p| ≤ c) (u : H σ) (v : H τ) :
    Integrable (form (kernel l d K) u v) (σ.prod τ) ∧
    (∫ p, form (kernel l d K) u v p ∂σ.prod τ) =
      ∫ p, form K (l.lift.adjoint u) (d.lift.adjoint v) p ∂μ.prod ν := by
  rw [kernel_form]
  have hl := l.charged_int u
  have hd := d.charged_int v
  have hl' := (Lp.memLp (l.lift.adjoint u)).integrable (by norm_num)
  have hd' := (Lp.memLp (d.lift.adjoint v)).integrable (by norm_num)
  let F := fun p : S × Y => K (l.π p.1,p.2)
  have hf : Measurable F := hK.comp ((l.meas.comp measurable_fst).prodMk measurable_snd)
  have h1 := form_bdd (hK.comp (coords_meas l d)) (fun p => hb _) hl hd
  have h2 := form_bdd hf (fun p => hb _) hl hd'
  have h3 := form_bdd hK hb hl' hd'
  refine ⟨h1, Eq.trans ?_ (b := ∫ p, form F (l.charged u) (d.lift.adjoint v) p ∂σ.prod ν) ?_⟩
  · rw [integral_prod _ h1, integral_prod _ h2]
    apply integral_congr_ae
    refine ae_of_all _ fun s => ?_
    have e := d.project v (f := fun y => K (l.π s,y))
      (hK.comp (measurable_const.prodMk measurable_id)) (fun y => hb _)
    simp only [form, F, Function.comp_apply, coords]
    simpa only [← integral_const_mul, mul_left_comm (conj (l.charged u s))] using
      congrArg (conj (l.charged u s) * ·) e
  · rw [integral_prod_symm _ h2, integral_prod_symm _ h3]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    have e := l.project_conj u (f := fun x => K (x,y))
      (hK.comp (measurable_id.prodMk measurable_const)) (fun x => hb _)
    simp only [form, F]
    simpa only [← integral_mul_const, mul_assoc] using
      congrArg (· * (d.lift.adjoint v) y) e

section Truncate

def cut (K : X × Y → ℝ) (n : ℕ) := {p | |K p| ≤ (n : ℝ)}

theorem cover {K : X × Y → ℝ} (h : Measurable K) (η : Measure (X × Y)) :
    AECover η atTop (cut K) where
  ae_eventually_mem := ae_of_all _ fun p =>
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |K p|)
  measurableSet _ := measurableSet_le h.abs measurable_const

theorem cut_matrix (l : Leg σ μ) (d : Leg τ ν) {K : X × Y → ℝ} (hK : Measurable K)
    (u : H σ) (v : H τ) (n : ℕ) :
    IntegrableOn (form (kernel l d K) u v) (cut (K ∘ coords l d) n) (σ.prod τ) ∧
    (∫ p in cut (K ∘ coords l d) n, form (kernel l d K) u v p ∂σ.prod τ) =
      ∫ p in cut K n, form K (l.lift.adjoint u) (d.lift.adjoint v) p ∂μ.prod ν := by
  have hm := (cover hK (μ.prod ν)).measurableSet n
  have hm' := (cover (hK.comp (coords_meas l d)) (σ.prod τ)).measurableSet n
  let L := (cut K n).indicator K
  have hb (p) : |L p| ≤ (n : ℝ) := by
    by_cases hp : p ∈ cut K n
    · rw [show L p = K p from indicator_of_mem hp K]
      exact hp
    simp [L, hp]
  have eq₁ : (cut (K ∘ coords l d) n).indicator (form (kernel l d K) u v) =
      form (kernel l d L) u v := by
    funext p
    by_cases hp : coords l d p ∈ cut K n
    · rw [indicator_of_mem (show p ∈ cut (K ∘ coords l d) n from hp)]
      simp only [form, kernel, L, indicator_of_mem hp]
    · rw [indicator_of_notMem (show p ∉ cut (K ∘ coords l d) n from hp)]
      simp [form, kernel, L, hp]
  have eq₂ : (cut K n).indicator (form K (l.lift.adjoint u) (d.lift.adjoint v)) =
      form L (l.lift.adjoint u) (d.lift.adjoint v) := by
    funext p
    by_cases hp : p ∈ cut K n <;> simp [hp, form, L]
  rw [← integrable_indicator_iff hm', ← integral_indicator hm', ← integral_indicator hm,
    eq₁, eq₂]
  exact bounded_matrix l d (hK.indicator hm) hb u v

def modulus (u : H σ) : H σ := (Lp.memLp u).norm.ofReal.toLp _

omit [IsProbabilityMeasure σ] in
theorem modulus_ae (u : H σ) :
    ⇑(modulus u) =ᵐ[σ] fun x => (‖u x‖ : ℂ) := MemLp.coeFn_toLp _

omit [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] in
theorem form_abs {L : S × T → ℝ} (hn : ∀ p, 0 ≤ L p) (u : H σ) (v : H τ) :
    (fun p => ‖form L u v p‖) =ᵐ[σ.prod τ] fun p => (form L (modulus u) (modulus v) p).re := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (modulus_ae u),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (modulus_ae v)] with p hp hq
  simp only [Function.comp_apply] at hp hq
  simp only [form, hp, hq, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, abs_of_nonneg (hn p)]

variable {K : X × Y → ℝ} {G : H ν →L[ℂ] H μ}

theorem Represents.tendsto (h : Represents K G) (l : Leg σ μ) (d : Leg τ ν)
    (u : H σ) (v : H τ) :
    Tendsto (fun n => ∫ p in cut (K ∘ coords l d) n, form (kernel l d K) u v p ∂σ.prod τ)
      atTop (𝓝 ⟪u, compress l d G v⟫_ℂ) := by
  have ht := (cover h.meas (μ.prod ν)).integral_tendsto_of_countably_generated
    (h.integrable (l.lift.adjoint u) (d.lift.adjoint v))
  rw [h.matrix, ContinuousLinearMap.adjoint_inner_left] at ht
  exact ht.congr' (Eventually.of_forall fun n => (cut_matrix l d h.meas u v n).2.symm)

/-- Truncating only the slice kernel and passing through the two actual
adjoints avoids a separate square-integrability hypothesis on kernel rows.
An application to |u| and |v| first proves absolute integrability. -/
theorem Represents.compress (h : Represents K G) (l : Leg σ μ) (d : Leg τ ν) :
    Represents (kernel l d K) (compress l d G) := by
  have hn (p) : 0 ≤ kernel l d K p :=
    mul_nonneg (mul_nonneg (l.pos _).le (h.nonneg _)) (d.pos _).le
  have ha := cover (h.meas.comp (coords_meas l d)) (σ.prod τ)
  have hi (u : H σ) (v : H τ) : Integrable (form (kernel l d K) u v) (σ.prod τ) := by
    have ht := h.tendsto l d (modulus u) (modulus v)
    refine ha.integrable_of_integral_norm_tendsto _ (fun n => (cut_matrix l d h.meas u v n).1)
      ((Complex.continuous_re.continuousAt.tendsto.comp ht).congr' (Eventually.of_forall ?_))
    intro n
    have hi' := (cut_matrix l d h.meas (modulus u) (modulus v) n).1
    exact (integral_re hi').symm.trans
      (integral_congr_ae (ae_restrict_of_ae (form_abs hn u v).symm))
  exact ⟨kernel_meas l d h.meas, hn, hi, fun u v =>
    tendsto_nhds_unique (ha.integral_tendsto_of_countably_generated (hi u v))
      (h.tendsto l d u v)⟩

end Truncate

end Ordered.SlabTransfer
end
