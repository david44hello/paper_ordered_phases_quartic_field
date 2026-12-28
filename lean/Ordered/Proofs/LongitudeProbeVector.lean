-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeProjection

/-! Joint convergence of the Wick interaction and any finite list of
bounded smear tests, by real projections on the free probability spaces. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real Finset
open scoped Topology RealInnerProductSpace
namespace Ordered.Longitude

variable {T : Type} [MeasurableSpace T] {k : ℕ} (p : Fin k → Probe T) (a : Fin k → ℝ)

def Probe.combine : Probe T where
  read t := ∑ i, a i * (p i).read t
  meas := Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (p i).meas
  cap := ∑ i, |a i| * (p i).cap
  bound t := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((p i).bound t) (abs_nonneg _))

namespace GaussianSites
variable {X : Interaction} {ν : Measure T} [IsProbabilityMeasure ν]
    {F : ℕ → GaussianSites T X} {B M : ℝ}

theorem Bounds.linear (h : Bounds ν F B M) :
    (field ν F (Probe.combine p a)).V =ᵐ[X.μ]
      fun z => ∑ i, a i * (field ν F (p i)).V z := by
  have hint (n : ℕ) (i : Fin k) :
      ∀ᵐ z ∂X.μ, Integrable ((F n).observed (p i) z) ν := by
    obtain ⟨_,hx⟩ := h.bounded n
    exact (F n).obs_int ν _ hx
  filter_upwards [h.field_limit (Probe.combine p a),ae_all_iff.mpr (fun i => h.field_limit (p i)),
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (hint n))] with z hz ht hi
  refine tendsto_nhds_unique hz ((tendsto_finsetSum _ (fun i _ =>
    (ht i).const_mul (a i))).congr fun n => ?_)
  simp only [smear,observed,Probe.combine,Finset.sum_mul,mul_assoc]
  erw [integral_finsetSum _ (fun i _ => (hi n i).const_mul (a i))]
  exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm

abbrev Measurements (k : ℕ) := EuclideanSpace ℝ (Unit ⊕ Fin k)

variable (ν F) in
def vector (z : X.Ω) : Measurements k :=
  WithLp.toLp 2 (Sum.elim (fun _ => X.V z) (fun i => (field ν F (p i)).V z))

theorem vector_meas (ν : Measure T) [IsProbabilityMeasure ν] (F : ℕ → GaussianSites T X) :
    Measurable (vector p ν F) := by
  unfold vector
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval ?_)
  rintro (_|i)
  · exact X.measurable
  · exact (field ν F (p i)).measurable

theorem Bounds.inner (h : Bounds ν F B M) (t : Measurements k) :
    (fun z => ⟪vector p ν F z,t⟫) =ᵐ[X.μ] fun z =>
      t (Sum.inl ()) * X.V z +
        (field ν F (Probe.combine p (fun i => t (Sum.inr i)))).V z := by
  filter_upwards [h.linear p (fun i => t (Sum.inr i))] with z hz
  rw [hz]
  simp [vector,PiLp.inner_apply,Fintype.sum_sum_type]

namespace JointLimit

variable {U : ℕ → Interaction} {Y : Interaction} (W : JointLimit ν U Y)
include W in
theorem joint : TendstoInDistribution (fun i => vector p ν (fun n => (W.fixed n).grid i))
    atTop (vector p ν (fun n => (W.fixed n).limit)) (fun i => (U i).μ) Y.μ := by
  have hg (i) := (vector_meas p ν (fun n => (W.fixed n).grid i)).aemeasurable (μ := (U i).μ)
  have hl := (vector_meas p ν (fun n => (W.fixed n).limit)).aemeasurable (μ := Y.μ)
  refine TendstoInDistribution.of_tendsto_charFun hg hl fun t => ?_
  rw [charFun_map_eq_charFun_map_inner_one hl,Measure.map_congr (W.limit.inner p t)]
  refine ((W.scalar (Probe.combine p (fun i => t (Sum.inr i))) (t (Sum.inl ()))).tendsto_charFun 1).congr
    fun i => ?_
  rw [charFun_map_eq_charFun_map_inner_one (hg i),Measure.map_congr ((W.grids i).inner p t)]
  rfl

end JointLimit
end GaussianSites
end Ordered.Longitude
end
