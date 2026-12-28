-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxExpansion

/-! Section 22. Ordinary Gaussian regression suffices for the shifted bound. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open ProbabilityTheory Matrix
open SlabTransfer MeridianDensity.Rings

variable {I D E : Type}
  [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {s : Smears P I D}

namespace Smears.Speeds
variable (v : s.Speeds) (ν : Measure D) [IsFiniteMeasure ν]
  (B : Matrix I I ℂ)

/-- If the positive coordinate is θ − a, the reflected one is −θ − a.
The even cross kernel therefore uses θ + φ + (a − b), while the
positive side uses θ − φ − (a − b). -/
def reflected : s.Speeds where
  v i := -v.v i
  bound i j := by rw [neg_sub_neg,abs_sub_comm]; exact v.bound _ _

/-- Same-half longitude difference. B supplies the fixed equal-time
smear covariance, including diagonal variances. -/
def side (z : ℂ) : Matrix I I ℂ := Matrix.of fun i j =>
  if s.time i = s.time j then B i j else
    shiftedAverage (ν.prod ν) (s.amp i j) (fun p => s.angle p.1 - s.angle p.2)
      (P.coeff (s.ring i) (s.ring j) (s.time i - s.time j)) (v.v i - v.v j) z

def same (t : ℝ) : Matrix I I ℂ := Matrix.of fun i j =>
  if s.time i = s.time j then B i j else
    ∫ p, s.amp i j p * series (P.coeff (s.ring i) (s.ring j) (s.time i - s.time j))
      (↑(s.angle p.1 - s.angle p.2 - t * (v.v i - v.v j) : ℝ)) ∂ν.prod ν

theorem side_analytic (i j : I) :
    AnalyticOnNhd ℂ (fun z => v.side ν B z i j) (band 1) := by
  simp only [side,Matrix.of_apply]
  split_ifs with he
  · exact analyticOnNhd_const
  exact average_analytic (P.coeff_decay _ _ (sub_ne_zero.mpr he)) (s.amp_int ν i j)
    (v.bound i j)

theorem side_rotated (t : ℝ) : v.side ν B (t * Complex.I) = v.same ν B t := by
  ext i j
  simp only [side,same,Matrix.of_apply]
  split_ifs with he
  · rfl
  exact average_rotated (P.coeff_decay _ _ (sub_ne_zero.mpr he)) (s.amp_int ν i j)
    ((s.angle.measurable.comp measurable_fst).sub (s.angle.measurable.comp measurable_snd)) _ _

theorem side_reflected (t : ℝ) : v.side ν B (conj (t * Complex.I)) = v.same ν B (-t) := by
  rw [← v.side_rotated]
  simp

end Smears.Speeds

namespace Mesh
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : Slice P μ ι} {κ b : ℝ} (L : Mesh S) (W : Window) (hb : 0 < b)

/-- Ordinary joint-law input for the repeated interval. All parameters r
are real angular rotations. X and Y are the reflected and unreflected
smear lists. No Wick orderings or twisted matrix elements occur here. -/
def GaussianRegression (L : Mesh S) (W : Window) (hb : 0 < b) : Prop :=
  ∀ (Y : Fin L.n → S.Half) (f : S.Half × S.Half) (k : ℕ), 0 < k →
    ∃ (D : Type) (_ : MetricSpace D) (_ : MeasurableSpace D) (_ : BorelSpace D)
      (_ : CompactSpace D) (_ : Nonempty D) (ν : Measure D) (_ : IsFiniteMeasure ν)
      (n m : ℕ) (s : Smears P (Fin n) D) (v : s.Speeds) (B : Matrix (Fin n) (Fin n) ℂ)
      (F : Expansion (Fin n) (Fin m)), ∀ r : ℝ,
      ∃ (Λ : Type) (_ : MeasurableSpace Λ) (η : Measure Λ) (_ : IsProbabilityMeasure η)
        (X Z : Fin n → Λ → ℝ),
        Expansion.Ordinary η X Z (v.same ν B (-r)) (v.same ν B r)
          (Matrix.of fun i j => v.reflected.ordinary ν i j r) ∧
        ∀ i j : Fin 2,
          ⟪S.testVector hb f i j,(L.ordinaryCycle W Y r ^ k) (S.testVector hb f i j)⟫_ℂ =
            ∫ x, conj (F.evaluate X i x) * F.evaluate Z j x ∂η

theorem regression (h : L.GaussianRegression W hb) : L.Regression W hb := by
  intro Y f k hk
  obtain ⟨D,md,sd,bd,cd,nd,ν,fν,n,m,s,v,B,F,hs⟩ := h Y f k hk
  refine ⟨D,md,sd,bd,cd,nd,ν,fν,n,s,v.reflected,F.powers (v.side ν B) (v.side_analytic ν B) |>.wick,?_⟩
  intro r i j
  obtain ⟨Λ,_,η,_,X,Z,hg,he⟩ := hs r
  rw [he]
  rw [← v.side_rotated ν B r, ← v.side_reflected ν B r] at hg
  exact F.ordinary_wick (v.side_analytic ν B) hg i j

theorem blockModel_of_gaussian {e : OrthonormalBasis (Index E) ℂ E}
    (hr : S.Realizes e) (h : ∀ W : Window, L.GaussianRegression W hb) :
    BlockModel (subspace S.J) L.duration P.radius (L.transfer zero_shift) :=
  L.blockModel_of_regression hb hr fun W => L.regression W hb (h W)

end Mesh

end Ordered.MeridianApprox
end
