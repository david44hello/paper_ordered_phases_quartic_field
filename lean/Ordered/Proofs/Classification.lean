-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Exhaust
public import Ordered.Proofs.Extreme

/-! Order and symmetry in Sections 2, 3 and 26. All assumptions in addition
to [G] appear explicitly, including the action on the class of Gibbs laws. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set
open scoped ENNReal

namespace Ordered

variable {p : Parameters} {K : Specification} {lo hi P Q : State}

/-- A change of coordinates preserves the stochastic order since every
nonnegative test remains nonnegative. -/
theorem below_map (hp : Below P Q) (g : O) (h : E) :
    Below (P.map (act g h)) (Q.map (act g h)) := by
  intro n f hf F hF hd hb
  have hm : Measurable (fun X : Field => F fun i => X (f i)) :=
    hd.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply _)
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_act g h).aemeasurable hm.aestronglyMeasurable,
    integral_map (measurable_act g h).aemeasurable hm.aestronglyMeasurable]
  exact hp n (fun i => pull g h (f i)) (fun i x => hf i (move g h x)) F hF hd hb

/-- The class-level conclusion of the covariance argument, before fixing the
extreme states. Equality includes surjectivity. -/
def Covariant (p : Parameters) (K : Specification) : Prop :=
  ∀ g h, Set.MapsTo (fun P : State => P.map (act g h)) {P | DLR p K P} {P | DLR p K P} ∧
    Set.SurjOn (fun P : State => P.map (act g h)) {P | DLR p K P} {P | DLR p K P}

theorem fixed_endpoints (hc : Covariant p K) (he : Endpoints p K lo hi) :
    Euclidean lo ∧ Euclidean hi := by
  constructor
  · intro g h
    obtain ⟨hm,hs⟩ := hc g h
    have hl : DLR p K (lo.map (act g h)) := hm he.1
    obtain ⟨P,hP,e⟩ := hs he.1
    refine Orthants.antisymm hl.1.1 he.1.1.1 ?_ (he.2.2 _ hl).1
    have ht := below_map (he.2.2 P hP).1 g h
    exact e ▸ ht
  · intro g h
    obtain ⟨hm,hs⟩ := hc g h
    have hh : DLR p K (hi.map (act g h)) := hm he.2.1
    obtain ⟨P,hP,e⟩ := hs he.2.1
    refine Orthants.antisymm hh.1.1 he.2.1.1.1 (he.2.2 _ hh).2 ?_
    have ht := below_map (he.2.2 P hP).2 g h
    exact e ▸ ht

theorem euclidean_mix {t : ℝ} (hm : Mix hi lo P t)
    (hh : Euclidean hi) (hl : Euclidean lo) : Euclidean P := by
  intro g h
  apply Subtype.ext
  change (P.map (act g h)).toMeasure = P.toMeasure
  rw [ProbabilityMeasure.toMeasure_map, hm, Measure.map_add _ _ (measurable_act g h),
    Measure.map_smul _ (measurable_act g h).aemeasurable,
    Measure.map_smul _ (measurable_act g h).aemeasurable,
    ← ProbabilityMeasure.toMeasure_map, ← ProbabilityMeasure.toMeasure_map, hh, hl]

/-- The uniqueness alternative at the susceptibility threshold excludes
coincident endpoints below it. -/
theorem distinct (pub : Goel p K lo hi) (hsub : p.mass < criticalMass p) : hi ≠ lo := by
  intro he
  have e := pub.endpoints
  apply (not_le.mpr hsub)
  apply pub.phase.mp
  refine ⟨lo, e.1, fun P hP => ?_⟩
  obtain ⟨ha,hb⟩ := e.2.2 P hP
  rw [he] at hb
  exact Orthants.antisymm hP.1.1 e.1.1.1 hb ha

theorem mix_value {α : ℝ} (ha : α ∈ Icc (0:ℝ) 1) (h : Mix hi lo P α)
    (A : Set Field) :
    P.toMeasure.real A = α * hi.toMeasure.real A + (1-α) * lo.toMeasure.real A := by
  rw [h]
  simp only [measureReal_def, add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]

theorem mix_unique {α β : ℝ} (hd : hi ≠ lo)
    (ha : α ∈ Icc (0:ℝ) 1) (ma : Mix hi lo P α)
    (hb : β ∈ Icc (0:ℝ) 1) (mb : Mix hi lo P β) : α = β := by
  by_contra hn
  apply hd
  apply Subtype.ext
  change hi.toMeasure = lo.toMeasure
  refine Measure.ext fun A _ => ?_
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  have e : (α-β)*(hi.toMeasure.real A - lo.toMeasure.real A) = 0 := by
    linarith only [mix_value ha ma A, mix_value hb mb A]
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hn))

/-- Identification by stochastic order after the separated-block limit
has identified the square of the mean. -/
theorem extremes_from_square {m mPlus : ℝ} (he : Endpoints p K lo hi) (hP : DLR p K P)
    (h : HasMean P m) (hh : HasMean hi mPlus) (hl : HasMean lo (-mPlus))
    (hsq : m^2 = mPlus^2) : P = hi ∨ P = lo := by
  obtain ⟨a,b⟩ := he.2.2 P hP
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | e
  · exact Or.inl (Extreme.eq_of_below_of_hasMean hP.1.1 he.2.1.1.1 b h hh)
  · rw [e] at h
    exact Or.inr (Extreme.eq_of_below_of_hasMean he.1.1.1 hP.1.1 a hl h).symm

/-- The converse uses the common trace equations and uniform comparison
of [G] with one enclosing reference. -/
theorem dlr_of_mix (pub : Goel p K lo hi) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hm : Mix hi lo P t) : DLR p K P := by
  have he := pub.endpoints
  have hc := convex_of_trace pub.common ⟨hi,(pub.box hi).mpr he.2.1⟩ pub.comparison
  obtain ⟨Q, hQ, hmix⟩ := hc hi lo he.2.1 he.1 t ht
  have eq : P = Q := Subtype.ext (hm.trans hmix.symm)
  exact eq.symm ▸ hQ

def Segment (p : Parameters) (K : Specification) (lo hi : State) : Prop :=
  ∀ P, DLR p K P → Invariant P → ∃ t ∈ Icc (0:ℝ) 1, Mix hi lo P t

/-- Section 26 from the quantitative estimate, the covariance of the Gibbs
class and the translation-invariant segment theorem. -/
theorem classification_of_segment (pub : Goel p K lo hi) (hsub : p.mass < criticalMass p)
    (cov : Covariant p K) (seg : Segment p K lo hi) (qt : Quantitative p K) :
    Classification p K lo hi := by
  obtain ⟨_,_,_,_,_,tv⟩ := qt
  obtain ⟨hl,hh⟩ := fixed_endpoints cov pub.endpoints
  intro P hp
  obtain ⟨α, ha, h⟩ := seg P hp (invariant_of_translationBound pub.common hp tv)
  exact ⟨⟨α, ⟨ha,h⟩, fun _ hb => mix_unique (distinct pub hsub) hb.1 hb.2 ha h⟩,
    euclidean_mix h hh hl⟩

end Ordered
end
