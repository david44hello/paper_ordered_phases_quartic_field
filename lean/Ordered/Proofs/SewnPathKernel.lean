-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SewnPathOperator
public import Ordered.Proofs.SewnPathPressure

/-! Section 23. Construct the positive kernels for rectangle insertions
by taking derivatives of the restricted endpoint laws. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SewnPath
open SlabTransfer

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {σ : Measure Y} {i j : Y → X} {S : Op μ} {K : X × X → ℝ}

/-- A path matrix and its two-endpoint projection give a weak slice
kernel representation, including absolute integrability of the form. -/
theorem Interval.represents (h : Interval σ i j S) (hm : Measurable K)
    (hn : ∀ p, 0 ≤ K p) (hd : σ.map (fun y => (i y,j y)) = density (μ.prod μ) K) :
    Represents K S := by
  have hq := h.measLeft.prodMk h.measRight
  let F (u v : H μ) (p : X × X) := conj (u p.1) * v p.2
  have hf (u v : H μ) : Measurable (F u v) :=
    (Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable u).measurable.comp
      measurable_fst)).mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  have he (u v : H μ) (p : X × X) :
      (ENNReal.ofReal (K p)).toReal • F u v p = form K u v p := by
    simp only [ENNReal.toReal_ofReal (hn p), Complex.real_smul, F, form]
  refine ⟨hm, hn, fun u v => ?_, fun u v => ?_⟩
  · have hi := (integrable_map_measure (hf u v).aestronglyMeasurable hq.aemeasurable).mpr
      (h.integrable u v)
    rw [hd, density, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
    exact hi.congr (ae_of_all _ (he u v))
  · rw [h.matrix]
    change _ = ∫ y, F u v (i y,j y) ∂σ
    rw [← integral_map hq.aemeasurable (hf u v).aestronglyMeasurable, hd, density,
      integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact (integral_congr_ae (ae_of_all _ (he u v))).symm

namespace EventKernel
variable (d : EndpointLaw σ μ μ K) (E : Set Y)

def ends (y : Y) := (d.i y,d.j y)

def fraction (p : X × X) :=
  min 1 ((((σ.restrict E).map (ends d)).rnDeriv (σ.map (ends d)) p).toReal)

theorem fraction_meas : Measurable (fraction d E) :=
  measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem fraction_bounds (p : X × X) : fraction d E p ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩

/-- This is the full kernel times the conditional probability of the
event at fixed endpoints. The chosen version is bounded everywhere. -/
def kernel (p : X × X) := K p * fraction d E p

theorem bounds (hn : ∀ p, 0 ≤ K p) (p : X × X) : kernel d E p ∈ Icc 0 (K p) :=
  ⟨mul_nonneg (hn p) (fraction_bounds d E p).1,
    mul_le_of_le_one_right (hn p) (fraction_bounds d E p).2⟩

theorem restricted_law [IsFiniteMeasure σ] (hm : Measurable K) (hn : ∀ p, 0 ≤ K p) :
    (σ.restrict E).map (ends d) = density (μ.prod μ) (kernel d E) := by
  let ρ := (σ.restrict E).map (ends d)
  let ν := σ.map (ends d)
  have hle : ρ ≤ ν := Measure.map_mono Measure.restrict_le_self (d.hi.prodMk d.hj)
  have hf : ρ.rnDeriv ν =ᵐ[ν] fun p => ENNReal.ofReal (fraction d E p) := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hle, Measure.rnDeriv_ne_top ρ ν]
      with p hp ht
    change ρ.rnDeriv ν p ≤ 1 at hp
    change ρ.rnDeriv ν p = ENNReal.ofReal (min 1 (ρ.rnDeriv ν p).toReal)
    have hb := ENNReal.toReal_mono ENNReal.one_ne_top hp
    rw [ENNReal.toReal_one] at hb
    rw [min_eq_right hb, ENNReal.ofReal_toReal ht]
  have hd : ν = density (μ.prod μ) K := d.joint
  refine (Measure.withDensity_rnDeriv_eq ρ ν (Measure.absolutelyContinuous_of_le hle)).symm.trans
    ((withDensity_congr_ae hf).trans ?_)
  rw [hd, density, ← withDensity_mul _ hm.ennreal_ofReal (fraction_meas d E).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun p => ?_)
  exact (ENNReal.ofReal_mul (hn p)).symm

variable [IsProbabilityMeasure μ]

/-- The Riesz insertion of an event has the actual positive kernel,
dominated by the transfer kernel before insertion. -/
theorem represents (h : Represents K S) (he : MeasurableSet E) :
    Represents (kernel d E) ((Interval.of_endpoint d h).insert E) := by
  have := d.finite h
  exact ((Interval.of_endpoint d h).insert_interval he).represents
    (h.meas.mul (fraction_meas d E)) (fun p => (bounds d E h.nonneg p).1)
    (restricted_law d E h.meas h.nonneg)

end EventKernel

section Product
variable [IsProbabilityMeasure μ] {n : ℕ} {Z : Fin (n+1) → Type}
  [∀ l, MeasurableSpace (Z l)] {τ : ∀ l, Measure (Z l)}
  {L : Fin (n+1) → X × X → ℝ} {U : Fin (n+1) → Op μ}
  {G : Fin n → Op μ} {D : Fin n → X × X → ℝ} {A B : H μ}
  {m : ℝ} {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {x : Ω → ∀ l, Z l}

def inserted (d : ∀ l, EndpointLaw (τ l) μ μ (L l))
    (h : ∀ l, Represents (L l) (U l)) (l : Fin (n+1)) :=
  (Interval.of_endpoint (d l) (h l)).insert

theorem inserted_intervals (d : ∀ l, EndpointLaw (τ l) μ μ (L l))
    (h : ∀ l, Represents (L l) (U l)) :
    Insertions τ (fun l => (d l).i) (fun l => (d l).j) (inserted d h) := by
  intro l E hE
  have := (d l).finite (h l)
  let path : EndpointLaw ((τ l).restrict E) μ μ (EventKernel.kernel (d l) E) :=
    ⟨(d l).i, (d l).j, (d l).hi, (d l).hj,
      EventKernel.restricted_law (d l) E (h l).meas (h l).nonneg⟩
  unfold inserted
  exact Interval.of_endpoint path (EventKernel.represents (d l) E (h l) hE)

/-- Full mass before division. This also works without a loop sample
space, given the single uninserted matrix element. -/
theorem mass_of_endpoints (d : ∀ l, EndpointLaw (τ l) μ μ (L l))
    (h : ∀ l, Represents (L l) (U l)) (hg : ∀ l, Represents (D l) (G l))
    (hA : Positive A) (hB : Positive B) (hm : (⟪A,compose U G B⟫_ℂ).re = m) :
    density (Measure.pi τ) (weight (fun l => (d l).i) (fun l => (d l).j) A B D) univ =
      ENNReal.ofReal m := by
  have : ∀ l, IsFiniteMeasure (τ l) := fun l => (d l).finite (h l)
  rw [density, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← hm]
  exact (matrix (fun l => Interval.of_endpoint (d l) (h l)) hg hA hB).symm

/-- The joint law with canonical inserted operators and kernels.
The local inputs only describe each uninserted interval and gap.
The loop is tested solely on rectangles. -/
theorem joint_of_endpoints (d : ∀ l, EndpointLaw (τ l) μ μ (L l))
    (h : ∀ l, Represents (L l) (U l)) (hg : ∀ l, Represents (D l) (G l))
    (hA : Positive A) (hB : Positive B) (hm : 0 < m) (hx : Measurable x)
    (hQ : RectangleLaw Q x A B (inserted d h) G m) :
    Q.map x = density (Measure.pi τ) (fun y =>
      weight (fun l => (d l).i) (fun l => (d l).j) A B D y / m) := by
  have : ∀ l, IsFiniteMeasure (τ l) := fun l => (d l).finite (h l)
  exact joint (inserted_intervals d h) hg hA hB hm hx hQ

/-- The all-space rectangle already identifies the mass, so this
normalization check needs no extra sewing identity. -/
theorem mass_of_rectangles (d : ∀ l, EndpointLaw (τ l) μ μ (L l))
    (h : ∀ l, Represents (L l) (U l)) (hg : ∀ l, Represents (D l) (G l))
    (hA : Positive A) (hB : Positive B) (hm : 0 < m)
    (hQ : RectangleLaw Q x A B (inserted d h) G m) :
    density (Measure.pi τ) (weight (fun l => (d l).i) (fun l => (d l).j) A B D) univ =
      ENNReal.ofReal m := by
  apply mass_of_endpoints d h hg hA hB
  have he := hQ (fun _ => univ) (fun _ => MeasurableSet.univ)
  have ho : (fun l => inserted d h l univ) = U :=
    funext fun l => (Interval.of_endpoint (d l) (h l)).insert_univ
  rw [ho, show {ω | ∀ l, x ω l ∈ (univ : Set (Z l))} = univ by ext; simp,
    probReal_univ, eq_div_iff hm.ne', one_mul] at he
  exact he.symm

end Product

end Ordered.SewnPath
end
