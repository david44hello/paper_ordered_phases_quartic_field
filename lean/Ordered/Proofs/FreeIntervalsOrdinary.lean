-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsGaussian
public import Ordered.Proofs.FreeIntervalsSmears

/-! §22. The two same-half matrices and the reflected matrix. A positive
reading at θ after pullback by α(a) is at θ−a. Its reflected partner
is at −θ−a, hence the even reflected kernel has argument θ+φ+(a−b). -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings LineOperator

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}
open scoped Real
variable {I D : Type} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
  [CompactSpace D] [Nonempty D] (σ : Measure D) [IsFiniteMeasure σ]

omit [IsProbabilityMeasure μ] in
theorem inner_mirror (S : Slice P μ ι) (i j : ι) :
    ⟪vector S true i,vector S true j⟫_ℂ = ⟪vector S false i,vector S false j⟫_ℂ := by
  let R : H μ →ₗᵢ[ℂ] H μ := Lp.compMeasurePreservingₗᵢ ℂ S.θ S.reflect
  have hv (k : ι) : vector S true k = R (vector S false k) := by
    apply Lp.ext
    exact (vector_ae S true k).trans
      ((Lp.coeFn_compMeasurePreserving _ S.reflect).trans
        (S.reflect.quasiMeasurePreserving.ae_eq_comp (vector_ae S false k))).symm
  rw [hv,hv,R.inner_map_map]

def opposite {s : Smears P I D} (v : s.Speeds) : s.Speeds where
  v i := -v.v i
  bound i j := by rw [neg_sub_neg,abs_sub_comm]; exact v.bound _ _

def B (S : Slice P μ ι) (l : I → ι) : Matrix I I ℂ :=
  Matrix.of fun i j => ⟪vector S false (l i),vector S false (l j)⟫_ℂ

namespace Flow
variable {F : Flow S ν} (G : F.GaussianReadings) (l : I → ι)
  (A : Chart E I D) (t : I → ℝ) (v : (A.smears P t).Speeds)
  (ha : ∀ b i, Packet S (vector S b (l i)) (A.ring i) (A.mode σ b i))

omit [FiniteDimensional ℂ E] [MeasurableSpace D] [BorelSpace D] [CompactSpace D] [Nonempty D] in
theorem level (i j : I) (ht : t i = t j) : v.v i = v.v j := by
  have h := v.bound i j
  change |v.v i - v.v j| ≤ |t i - t j| / P.radius at h
  rw [ht,sub_self,abs_zero,zero_div] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

include G ha in
omit [Nonempty D] in
theorem same_positive (r : ℝ) (i j : I) :
    (ProbabilityTheory.covariance (F.read false (l i) (t i) (r * v.v i))
      (F.read false (l j) (t j) (r * v.v j)) ν : ℂ) = v.same σ (B S l) r i j := by
  rw [F.read_cov G.mean,Smears.Speeds.same,Matrix.of_apply]
  by_cases ht : t i = t j
  · rw [ite_eq_left (show (A.smears P t).time i = (A.smears P t).time j from ht),
      ht,level A t v i j ht,F.same_inner]
    rfl
  rw [ite_eq_right (show (A.smears P t).time i ≠ (A.smears P t).time j from ht),
    Chart.rotated σ (ha false i) (ha false j) F ht, mul_sub]
  rfl

include G ha in
omit [Nonempty D] in
theorem same_negative (r : ℝ) (i j : I) :
    (ProbabilityTheory.covariance (F.read true (l i) (t i) (r * v.v i))
      (F.read true (l j) (t j) (r * v.v j)) ν : ℂ) = v.same σ (B S l) (-r) i j := by
  rw [F.read_cov G.mean,Smears.Speeds.same,Matrix.of_apply]
  by_cases ht : t i = t j
  · rw [ite_eq_left (show (A.smears P t).time i = (A.smears P t).time j from ht),
      ht,level A t v i j ht,F.same_inner,inner_mirror]
    rfl
  rw [ite_eq_right (show (A.smears P t).time i ≠ (A.smears P t).time j from ht),
    Chart.rotated σ (ha true i) (ha true j) F ht]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  dsimp only
  rw [show A.offset true true p - (r * v.v i - r * v.v j) =
    -(A.θ p.1 - A.θ p.2 - -r * (v.v i - v.v j)) by simp [Chart.offset,Chart.angular]; ring,
    series_even]
  rfl

include G ha in
theorem reflected (r : ℝ) (i j : I) :
    (ProbabilityTheory.covariance (F.read true (l i) (t i) (r * v.v i))
      (F.read false (l j) (t j) (r * v.v j)) ν : ℂ) = (opposite v).ordinary σ i j r := by
  rw [F.read_cov G.mean,Smears.Speeds.ordinary,Smears.Motion.ordinary]
  by_cases ht : t i = t j
  · rw [ite_eq_left (show ((opposite v).atReal zero_shift).time i =
      ((opposite v).atReal zero_shift).time j from ht),ht,level A t v i j ht,F.same_inner,
      Chart.equal_reflected σ (ha true i) (ha false j) F t ht]
    simp [Smears.covariance,Smears.integrand,Smears.point,Smears.Speeds.atReal,Chart.smears]
  rw [ite_eq_right (show ((opposite v).atReal zero_shift).time i ≠
    ((opposite v).atReal zero_shift).time j from ht),Chart.rotated_reflected σ (ha true i) (ha false j) F ht]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp only [Smears.Speeds.motion,Smears.Speeds.atReal,Chart.smears,Smears.amp,Smears.longitude,
    Chart.amp,opposite]
  rw [show A.θ p.1 + A.θ p.2 + (r * v.v i - r * v.v j) =
    A.θ p.1 + A.θ p.2 - r * (-v.v i - -v.v j) by ring]

include G ha in
theorem ordinary [Fintype I] (r : ℝ) :
    Expansion.Ordinary ν
      (fun i => F.read true (l i) (t i) (r * v.v i))
      (fun i => F.read false (l i) (t i) (r * v.v i))
      (v.same σ (B S l) (-r)) (v.same σ (B S l) r)
      (Matrix.of fun i j => (opposite v).ordinary σ i j r) where
  law := G.joint l t _
  mx _i := F.read_meas _ _ _ _
  my _i := F.read_meas _ _ _ _
  ex _i := F.read_mean G.mean _ _ _ _
  ey _i := F.read_mean G.mean _ _ _ _
  xx := same_negative σ G l A t v ha r
  yy := same_positive σ G l A t v ha r
  xy := reflected σ G l A t v ha r

end Flow

/-- Single-slice coordinates on a common compact set for each finite
choice of labels. This condition does not refer to time, shifts or joint laws. -/
def Localized (S : Slice P μ ι) : Prop :=
  ∀ (n : ℕ) (l : Fin n → ι), ∃ (D : Type) (_ : MetricSpace D) (_ : MeasurableSpace D)
    (_ : BorelSpace D) (_ : CompactSpace D) (_ : Nonempty D) (σ : Measure D)
    (_ : IsFiniteMeasure σ) (A : Chart E (Fin n) D), ∀ b i,
      Packet S (vector S b (l i)) (A.ring i) (A.mode σ b i)

end Ordered.MeridianApprox.FreeIntervals
end
