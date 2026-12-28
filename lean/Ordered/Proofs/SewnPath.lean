-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SewnPathInsertion

/-! Section 23. From rectangle insertions to the retained path law. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SewnPath
open SlabTransfer

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {n : ℕ} {Y : Fin (n+1) → Type} [∀ l, MeasurableSpace (Y l)]
  {σ : ∀ l, Measure (Y l)} [∀ l, IsFiniteMeasure (σ l)]
  {i j : ∀ l, Y l → X}
  {K : Fin n → X × X → ℝ}
  {S : Fin (n+1) → Op μ} {G : Fin n → Op μ}
  {A B : H μ}

/-- Ordered composition of the interval and gap operators, from left to
right in the time variable. The operator on the right acts first. -/
def compose : {n : ℕ} → (Fin (n+1) → Op μ) → (Fin n → Op μ) → Op μ
  | 0, S, _ => S 0
  | _+1, S, G => S 0 * (G 0 * compose (fun l => S l.succ) (fun l => G l.succ))

/-- Integrand tested at the first entrance, with the final vector at
the last exit. All factors are nonnegative before integrating. -/
def integrand (i j : ∀ l, Y l → X) (K : Fin n → X × X → ℝ)
    (B : H μ) (w : X → ℝ≥0∞) (y : ∀ l, Y l) : ℝ≥0∞ :=
  w (i 0 (y 0)) *
    (∏ l : Fin n, ENNReal.ofReal (K l (j l.castSucc (y l.castSucc), i l.succ (y l.succ)))) *
    amp B (j (Fin.last n) (y (Fin.last n)))

theorem measurable_integrand (hi : ∀ l, Measurable (i l)) (hj : ∀ l, Measurable (j l))
    (hk : ∀ l, Measurable (K l)) {w : X → ℝ≥0∞} (hw : Measurable w) :
    Measurable (integrand i j K B w) := by
  have h₁ (l) : Measurable (fun y : ∀ l, Y l => i l (y l)) :=
    (hi l).comp (measurable_pi_apply _)
  have h₂ (l) : Measurable (fun y : ∀ l, Y l => j l (y l)) :=
    (hj l).comp (measurable_pi_apply _)
  exact ((hw.comp (h₁ 0)).mul (Finset.measurable_fun_prod _ fun l _ =>
    ((hk l).comp ((h₂ _).prodMk (h₁ _))).ennreal_ofReal)).mul
    ((measurable_amp B).comp (h₂ _))

private theorem split_first {k : ℕ} {Z : Fin (k+1) → Type}
    [∀ l, MeasurableSpace (Z l)] (τ : ∀ l, Measure (Z l)) [∀ l, IsFiniteMeasure (τ l)]
    {f : Z 0 × (∀ l : Fin k, Z l.succ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f (y 0, fun l => y l.succ) ∂Measure.pi τ) =
      ∫⁻ a, ∫⁻ b, f (a,b) ∂Measure.pi (fun l => τ l.succ) ∂τ 0 := by
  have : ∀ l : Fin k, IsFiniteMeasure (τ l.succ) := fun _ => inferInstance
  have : IsFiniteMeasure (Measure.pi (fun l : Fin k => τ l.succ)) :=
    Measure.pi.instIsFiniteMeasure _
  refine ((measurePreserving_piFinSuccAbove τ 0).lintegral_comp hf).trans ?_
  exact lintegral_prod (μ := τ 0) (ν := Measure.pi (fun l : Fin k => τ l.succ))
    f hf.aemeasurable

private theorem peel {k : ℕ} {Z : Fin (k+2) → Type} [∀ l, MeasurableSpace (Z l)]
    (τ : ∀ l, Measure (Z l)) [∀ l, IsFiniteMeasure (τ l)]
    {a b : ∀ l, Z l → X} (ha : ∀ l, Measurable (a l)) (hb : ∀ l, Measurable (b l))
    {L : Fin (k+1) → X × X → ℝ} (hl : ∀ l, Measurable (L l))
    (v : H μ) {w : X → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ y, integrand a b L v w y ∂Measure.pi τ) =
      ∫⁻ u, w (a 0 u) * (∫⁻ y, integrand (fun l => a l.succ) (fun l => b l.succ)
        (fun l => L l.succ) v (fun x => ENNReal.ofReal (L 0 (b 0 u,x))) y
        ∂Measure.pi (fun l => τ l.succ)) ∂τ 0 := by
  let e : (∀ l, Z l) ≃ᵐ Z 0 × (∀ l : Fin (k+1), Z l.succ) :=
    MeasurableEquiv.piFinSuccAbove Z 0
  let f := fun p : Z 0 × (∀ l : Fin (k+1), Z l.succ) =>
    w (a 0 p.1) * integrand (fun l => a l.succ) (fun l => b l.succ)
      (fun l => L l.succ) v (fun x => ENNReal.ofReal (L 0 (b 0 p.1,x))) p.2
  have he : ∀ y, integrand a b L v w y = f (e y) := by
    intro y
    unfold f integrand
    rw [Fin.prod_univ_succ]
    simp only [mul_assoc]
    rfl
  have hf : Measurable f := by
    have h : f = integrand a b L v w ∘ e.symm := by
      funext p
      rw [Function.comp_apply, he, e.apply_symm_apply]
    rw [h]
    exact (measurable_integrand ha hb hl hw).comp e.symm.measurable
  refine (lintegral_congr he).trans ((split_first τ hf).trans ?_)
  apply lintegral_congr
  intro u
  have hm : Measurable (fun x => ENNReal.ofReal (L 0 (b 0 u,x))) :=
    ((hl 0).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  exact lintegral_const_mul (w (a 0 u)) (measurable_integrand (B := v)
    (fun l => ha l.succ) (fun l => hb l.succ) (fun l => hl l.succ) hm)

variable [IsProbabilityMeasure μ]

/-- Repeated insertion formula with an arbitrary measurable, nonnegative
test at the first slice. Using unbounded tests allows a row of the
preceding gap kernel in the induction step. -/
theorem propagate (hs : ∀ l, Interval (σ l) (i l) (j l) (S l))
    (hg : ∀ l, Represents (K l) (G l)) (hB : Positive B) :
    Positive (compose S G B) ∧ ∀ w : X → ℝ≥0∞, Measurable w →
      (∫⁻ x, w x * amp (compose S G B) x ∂μ) =
        ∫⁻ y, integrand i j K B w y ∂Measure.pi σ := by
  induction n with
  | zero =>
    let : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
    refine ⟨(hs 0).positive hB, fun w hw => ((hs 0).push hB hw).trans ?_⟩
    let f := fun a : Y 0 => w (i 0 a) * amp B (j 0 a)
    have hf : Measurable f := (hw.comp (hs 0).measLeft).mul
      ((measurable_amp B).comp (hs 0).measRight)
    refine ((measurePreserving_piUnique σ).lintegral_comp hf).symm.trans ?_
    apply lintegral_congr
    intro y
    simp only [integrand, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rfl
  | succ k ih =>
    have : ∀ l : Fin (k+1), IsFiniteMeasure (σ l.succ) := fun _ => inferInstance
    obtain ⟨hp,he⟩ := ih (σ := fun l => σ l.succ) (i := fun l => i l.succ)
      (j := fun l => j l.succ) (K := fun l => K l.succ) (S := fun l => S l.succ)
      (G := fun l => G l.succ) (fun l => hs l.succ) (fun l => hg l.succ)
    obtain ⟨hp',he'⟩ := gap (hg 0) hp
    refine ⟨(hs 0).positive hp', fun w hw => ((hs 0).push hp' hw).trans ?_⟩
    rw [peel σ (fun l => (hs l).measLeft) (fun l => (hs l).measRight)
      (fun l => (hg l).meas) B hw]
    refine lintegral_congr_ae ?_
    filter_upwards [(hs 0).right.ae he'] with u hu
    rw [hu, he (fun z => ENNReal.ofReal (K 0 (j 0 u,z)))
      (((hg 0).meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal)]

/-- The path weight before the common division by the mass. -/
def weight (i j : ∀ l, Y l → X) (A B : H μ) (K : Fin n → X × X → ℝ)
    (y : ∀ l, Y l) : ℝ :=
  ‖A (i 0 (y 0))‖ * (∏ l : Fin n, K l (j l.castSucc (y l.castSucc),i l.succ (y l.succ))) *
    ‖B (j (Fin.last n) (y (Fin.last n)))‖

theorem matrix (hs : ∀ l, Interval (σ l) (i l) (j l) (S l))
    (hg : ∀ l, Represents (K l) (G l)) (hA : Positive A) (hB : Positive B) :
    ENNReal.ofReal (⟪A,compose S G B⟫_ℂ).re =
      ∫⁻ y, ENNReal.ofReal (weight i j A B K y) ∂Measure.pi σ := by
  obtain ⟨hp,he⟩ := propagate hs hg hB
  rw [hA.inner hp, he _ (measurable_amp A)]
  apply lintegral_congr
  intro y
  unfold weight integrand amp
  rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun l _ => (hg l).nonneg _)),
    ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun l _ => (hg l).nonneg _)]

section Rectangles
variable {U : ∀ l, Set (Y l) → Op μ}

/-- The slab insertion hypothesis is a local one for each interval. -/
def Insertions (σ : ∀ l, Measure (Y l)) (i j : ∀ l, Y l → X)
    (U : ∀ l, Set (Y l) → Op μ) : Prop :=
  ∀ l E, MeasurableSet E → Interval ((σ l).restrict E) (i l) (j l) (U l E)

theorem rectangle (hu : Insertions σ i j U) (hg : ∀ l, Represents (K l) (G l))
    (hA : Positive A) (hB : Positive B) {m : ℝ} (hm : 0 < m)
    (E : ∀ l, Set (Y l)) (hE : ∀ l, MeasurableSet (E l)) :
    density (Measure.pi σ) (fun y => weight i j A B K y / m) (univ.pi E) =
      ENNReal.ofReal ((⟪A,compose (fun l => U l (E l)) G B⟫_ℂ).re / m) := by
  have : ∀ l, IsFiniteMeasure ((σ l).restrict (E l)) := fun _ => inferInstance
  rw [density, withDensity_apply _ (.univ_pi hE), Measure.restrict_pi_pi,
    ENNReal.ofReal_div_of_pos hm, matrix (fun l => hu l _ (hE l)) hg hA hB]
  simp_rw [ENNReal.ofReal_div_of_pos hm, div_eq_mul_inv]
  exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne')

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {x : Ω → ∀ l, Y l} {m : ℝ}

/-- The observable input from the loop law. A measurement inserts one
event in each interval, with the same normalizer for every rectangle. -/
def RectangleLaw (Q : Measure Ω) (x : Ω → ∀ l, Y l) (A B : H μ)
    (U : ∀ l, Set (Y l) → Op μ) (G : Fin n → Op μ) (m : ℝ) : Prop :=
  ∀ E : ∀ l, Set (Y l), (∀ l, MeasurableSet (E l)) →
    Q.real {ω | ∀ l, x ω l ∈ E l} =
      (⟪A,compose (fun l => U l (E l)) G B⟫_ℂ).re / m

/-- The entire joint density follows from local weak matrix identities,
the positivity of the two collar vectors, and the rectangle insertions.
No probability or integrability assumption on the product weight is needed. -/
theorem joint (hu : Insertions σ i j U) (hg : ∀ l, Represents (K l) (G l))
    (hA : Positive A) (hB : Positive B) (hm : 0 < m) (hx : Measurable x)
    (hQ : RectangleLaw Q x A B U G m) :
    Q.map x = density (Measure.pi σ) (fun y => weight i j A B K y / m) := by
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ)
    (generateFrom_pi (α := Y)).symm isPiSystem_pi
    (iUnion_eq_univ_iff.mpr fun z => ⟨0,mem_univ z⟩) ?_
    (fun _ => measure_ne_top _ _) ?_
  · exact fun _ => ⟨fun _ => univ, fun _ _ => MeasurableSet.univ, Set.pi_univ _⟩
  rintro _ ⟨E,hE,rfl⟩
  have h : ∀ l, MeasurableSet (E l) := fun l => hE l (mem_univ l)
  rw [Measure.map_apply hx (.univ_pi h), rectangle hu hg hA hB hm E h, ← hQ E h]
  have he : x ⁻¹' univ.pi E = {ω | ∀ l, x ω l ∈ E l} := by
    ext ω
    simp
  rw [he, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

omit [∀ l, IsFiniteMeasure (σ l)] in
/-- The local uninserted path measure need only have the stated
endpoint projection. Inserting an event then only requires its matrix
identity, with absolute integrability inherited from the full interval. -/
theorem insertions_of_endpoint {L : Fin (n+1) → X × X → ℝ}
    {T : Fin (n+1) → Op μ}
    (d : ∀ l, EndpointLaw (σ l) μ μ (L l)) (ht : ∀ l, Represents (L l) (T l))
    (hu : ∀ l E, MeasurableSet E → ∀ u v : H μ, ⟪u,U l E v⟫_ℂ =
      ∫ y in E, conj (u ((d l).i y)) * v ((d l).j y) ∂σ l) :
    Insertions σ (fun l => (d l).i) (fun l => (d l).j) U :=
  fun l E he => (Interval.of_endpoint (d l) (ht l)).restrict (hu l E he)

omit [∀ l, IsFiniteMeasure (σ l)] in
/-- Version with positive kernels for each inserted interval. The only
local measure equality concerns the two endpoints of a single path. -/
theorem insertions_of_kernels {L : ∀ l, Set (Y l) → X × X → ℝ}
    (hi : ∀ l, Measurable (i l)) (hj : ∀ l, Measurable (j l))
    (hl : ∀ l E, MeasurableSet E → Represents (L l E) (U l E))
    (hp : ∀ l E, MeasurableSet E → ((σ l).restrict E).map (fun y => (i l y,j l y)) =
      density (μ.prod μ) (L l E)) :
    Insertions σ i j U :=
  fun l E he => Interval.of_endpoint ⟨i l,j l,hi l,hj l,hp l E he⟩ (hl l E he)

end Rectangles

end Ordered.SewnPath
end
