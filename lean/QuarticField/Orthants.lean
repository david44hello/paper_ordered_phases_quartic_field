-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
public import QuarticField.Ramps
public import Aesop.Main
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Orthants
open MeasurableSpace
variable {W : Set Space}

def Positive (W : Set Space) (f : Test) := f ∈ regionTests W ∧ ∀ x, 0 ≤ f x

def Split (W : Set Space) : Prop :=
  ∀ f ∈ regionTests W, ∃ g h, Positive W g ∧ Positive W h ∧ f = g - h

def events (W : Set Space) : Set (Set Field) :=
  {A | ∃ (n : ℕ) (f : Fin n → Test) (a : Fin n → ℝ), (∀ i, Positive W (f i)) ∧
    Ramp.event f a = A}

abbrev sigma (W : Set Space) : MeasurableSpace Field := generateFrom (events W)

theorem inter {A B : Set Field} (ha : A ∈ events W) (hb : B ∈ events W) :
    A ∩ B ∈ events W := by
  obtain ⟨n,f,a,hf,rfl⟩ := ha
  obtain ⟨m,g,b,hg,rfl⟩ := hb
  refine ⟨n+m, Fin.append f g, Fin.append a b, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simpa using hf j
    | right j => simpa using hg j
  ext X
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd m i),
      fun i => by simpa using h (Fin.natAdd n i)⟩
  · rintro ⟨ha, hb⟩ i
    cases i using Fin.addCases with
    | left j => simpa using ha j
    | right j => simpa using hb j

theorem piSystem (W : Set Space) : IsPiSystem (events W) :=
  fun _ ha _ hb _ => inter ha hb

theorem sigma_le (W : Set Space) : sigma W ≤ (inferInstance : MeasurableSpace Field) := by
  apply generateFrom_le
  rintro A ⟨n,f,a,_,rfl⟩
  exact Ramp.event_measurable f a

theorem positive_measurable {f : Test} (hf : Positive W f) :
    Measurable[sigma W] (fun X : Field => X f) := by
  apply measurable_of_Ioi
  intro t
  apply measurableSet_generateFrom
  refine ⟨1, fun _ => f, fun _ => t, fun _ => hf, ?_⟩
  ext X
  simp [Ramp.event]

/-- Recover the signed test coordinates using only positive-smear events.
One map works simultaneously for every distribution. -/
theorem read_signed (hs : Split W) :
    ∃ read : Field → Inside W, Measurable[sigma W] read ∧
      ∀ X : SobolevField, read X.val = observe W X.val := by
  let _ : MeasurableSpace Field := sigma W
  choose g h hg hh eq using fun i : ↥(regionTests W) => hs _ i.property
  refine ⟨fun X i => X (g i) - X (h i), Measurable.of_eval (fun i =>
    (positive_measurable (hg i)).sub (positive_measurable (hh i))), ?_⟩
  intro X
  funext i
  change X.val (g i) - X.val (h i) = X.val i.val
  have a := X.property.1 i.val (h i)
  rw [show i.val + h i = g i by rw [eq i, sub_add_cancel]] at a
  exact sub_eq_iff_eq_add.mpr a

theorem determines_event {A : Set Field} (hs : Split W)
    (ha : MeasurableSet[regionSigma W] A) :
    ∃ E : Set Field, MeasurableSet[sigma W] E ∧
      ∀ P, FieldLaw P → A =ᵐ[P.toMeasure] E := by
  obtain ⟨read, hm, he⟩ := read_signed hs
  obtain ⟨B, hb, rfl⟩ := ha
  refine ⟨read ⁻¹' B, hm hb, ?_⟩
  rintro _ ⟨ν, rfl⟩
  rw [Filter.eventuallyEqSet_iff]
  have hm' := hm.mono (sigma_le W) le_rfl
  have hmset : MeasurableSet {X | (X ∈ observe W ⁻¹' B) ↔ (X ∈ read ⁻¹' B)} := by
    exact ((measurable_observe W hb).iff (hm' hb))
  apply (ae_map_iff measurable_subtypeVal.aemeasurable hmset).mpr
  exact ae_of_all _ fun X => by simp [he X]


/-- A smooth cutoff equal to one on the support of a signed test produces
two nonnegative tests within the same open region. -/
theorem split_of_open (ho : IsOpen W) : Split W := by
  intro f hf
  obtain ⟨V, hv, hl, hr, hc⟩ := exists_open_between_and_isCompact_closure
    (show IsCompact (tsupport f) from f.hasCompactSupport) ho hf
  obtain ⟨u, hu, hrange, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hv (isClosed_tsupport _) hl
  have hku : HasCompactSupport u := by
    change IsCompact (closure (Function.support u))
    rwa [hsupp]
  let b : Test := ⟨u, hu, hku, fun _ _ => trivial⟩
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hc0 := (norm_nonneg _).trans (hC 0)
  let g : Test := C • b
  have hpos : Positive W g := by
    constructor
    · change tsupport ((fun _ : Space => C) • u) ⊆ W
      refine (tsupport_smul_subset_right (fun _ : Space => C) u).trans ?_
      rwa [tsupport, hsupp]
    · intro x
      exact mul_nonneg hc0 (hrange (mem_range_self x)).1
  refine ⟨f + g, g, ⟨?_, ?_⟩, hpos, (add_sub_cancel_right f g).symm⟩
  · exact (tsupport_add f g).trans (union_subset hf hpos.1)
  intro x
  change 0 ≤ f x + g x
  by_cases hx : x ∈ tsupport f
  · change 0 ≤ f x + C * u x
    rw [(hone x).mp hx]
    have h := hC x
    rw [Real.norm_eq_abs] at h
    linarith [neg_le_abs (f x)]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_add]
    exact hpos.2 _

theorem all_tests (A : Set Field) (hA : MeasurableSet A) :
    MeasurableSet[regionSigma Set.univ] A := by
  let r : Inside Set.univ → Field := fun X f => X ⟨f, subset_univ _⟩
  have hm : Measurable r := Measurable.of_eval fun f =>
    measurable_pi_apply (⟨f, subset_univ _⟩ : ↥(regionTests Set.univ))
  exact ⟨r ⁻¹' A, hm hA, rfl⟩

theorem determines (P Q : State) (hP : FieldLaw P) (hQ : FieldLaw Q)
    (h : ∀ F, IncreasingCylinder F → expectation P F = expectation Q F) : P = Q := by
  have eq (A) (ha : A ∈ events Set.univ) : P.toMeasure A = Q.toMeasure A := by
    obtain ⟨n, f, a, hf, rfl⟩ := ha
    have hn (i : Fin n) : ∀ x, 0 ≤ f i x := (hf i).2
    have t := Ramp.expect_tendsto P hn a
    have u := Ramp.expect_tendsto Q hn a
    apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
    exact tendsto_nhds_unique (t.congr' (Eventually.of_forall fun k =>
      h _ (Ramp.admissible_cylinder hn a k))) u
  apply Subtype.ext
  refine Measure.ext fun A ha => ?_
  obtain ⟨E, he, hE⟩ := determines_event (split_of_open isOpen_univ) (all_tests A ha)
  change P.toMeasure A = Q.toMeasure A
  rw [measure_congr (hE P hP), measure_congr (hE Q hQ)]
  exact ext_on_measurableSpace_of_generate_finite _ (events Set.univ) eq (sigma_le _) rfl
    (piSystem _) (by simp) he

theorem antisymm {P Q : State} (hP : FieldLaw P) (hQ : FieldLaw Q)
    (hpq : Below P Q) (hqp : Below Q P) : P = Q :=
  determines P Q hP hQ fun F hf =>
    le_antisymm (Below.iff_expectation.mp hpq F hf) (Below.iff_expectation.mp hqp F hf)

theorem extreme {p : Parameters} {K : Specification} {lo hi : State}
    (h : Endpoints p K lo hi) : Extreme p K lo ∧ Extreme p K hi :=
  h.extreme determines

end Orthants

end QuarticField
end
