-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxMotion
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Ordered.Proofs.MeridianApproxContinuation

/-! Section 22. Wick continuation from ordinary rotations of the free process. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open Matrix
open scoped Real Matrix.Norms.L2Operator

variable {I D E : Type} [Fintype I] [DecidableEq I]
  [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E}

namespace Smears

/-- The cumulative displacement per unit continuation parameter. -/
structure Speeds (s : Smears P I D) where
  v : I → ℝ
  bound : ∀ i j, |v i - v j| ≤ |s.time i - s.time j| / P.radius

namespace Speeds
variable {s : Smears P I D} (v : s.Speeds) {u : ℝ}

def atReal (hu : |u| < 1) : Smears P I D where
  angle := s.angle
  inside := s.inside
  ring := s.ring
  time := s.time
  shift i := u * v.v i
  compatible := Rings.Compatible.of_lipschitz P hu _ _ fun i j => by
    rw [← mul_sub,abs_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (v.bound _ _) (abs_nonneg _)
  f := s.f

def motion (hu : |u| < 1) : (v.atReal hu).Motion u :=
  ⟨v.v,v.bound,fun _ => rfl⟩

/-- This uses the real longitude displacements only. -/
def ordinary (ν : Measure D) (i j : I) (r : ℝ) :=
  (v.motion zero_shift).ordinary ν i j r

omit [Fintype I] [DecidableEq I] [BorelSpace D] [CompactSpace D] in
theorem ordinary_eq (ν : Measure D) (hu : |u| < 1) (i j : I) (r : ℝ) :
    (v.motion hu).ordinary ν i j r = v.ordinary ν i j r := by
  unfold ordinary Motion.ordinary
  change (if s.time i = s.time j then _ else _) =
    (if s.time i = s.time j then _ else _)
  split_ifs with ht
  · have he := v.bound i j
    rw [ht,sub_self,abs_zero,zero_div] at he
    have hv := sub_eq_zero.mp (abs_nonpos_iff.mp he)
    rw [covariance,covariance,Matrix.of_apply,Matrix.of_apply]
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    simp only [integrand,point,atReal,location,hv,map_add,map_mul,Complex.conj_ofReal,
      Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_zero,zero_mul,add_zero]
    congr 3
    ring
  · rfl

end Speeds
end Smears

/-- Coefficients of the two Wick-ordered half polynomials. Same-side
contractions may vary holomorphically. An expansion in covariance
entries suffices to construct these coefficients. -/
structure WickPair (I : Type) where
  degree : ℕ
  A : ℂ → ∀ m, Matrix (Fin m → I) (Fin 2) ℂ
  symm : ∀ z m, Sym (A z m)
  holo : ∀ m v j, AnalyticOnNhd ℂ (fun z => A z m v j) (band 1)

namespace WickPair

variable (F : WickPair I)

def atPoint (z : ℂ) : PairPolys I := ⟨F.degree,F.A z,F.symm z⟩

/-- For holomorphic continuation use the Schwarz reflection of the left
coefficient array. On real parameters this is precisely the adjoint. -/
def form (C : Matrix I I ℂ) (z : ℂ) : Two :=
  ∑ m ∈ Finset.range (F.degree+1), ∑ σ : Equiv.Perm (Fin m),
    (F.A (conj z) m)ᴴ * ((powerKernel C m).submatrix id (fun v => v ∘ σ) * F.A z m)

omit [DecidableEq I] in
theorem form_real (C : Matrix I I ℂ) (u : ℝ) :
    F.form C u = (F.atPoint u).gram C := by
  rw [form,Complex.conj_ofReal]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem reflected (m : ℕ) (v : Fin m → I) (j : Fin 2) :
    AnalyticOnNhd ℂ (fun z => conj (F.A (conj z) m v j)) (band 1) := by
  apply DifferentiableOn.analyticOnNhd _ (band_open _)
  intro z hz
  have h := F.holo m v j (conj z) (by simpa [band] using hz)
  exact (differentiableAt_conj_conj_iff.mpr h.differentiableAt).differentiableWithinAt

omit [DecidableEq I] in
theorem form_analytic (C : ℂ → Matrix I I ℂ)
    (hc : ∀ i j, AnalyticOnNhd ℂ (fun z => C z i j) (band 1)) (i j : Fin 2) :
    AnalyticOnNhd ℂ (fun z => F.form (C z) z i j) (band 1) := by
  simp only [form,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,Matrix.submatrix_apply,powerKernel,Matrix.of_apply]
  refine Finset.analyticOnNhd_fun_sum _ fun m _ => ?_
  refine Finset.analyticOnNhd_fun_sum _ fun σ _ => ?_
  refine Finset.analyticOnNhd_fun_sum _ fun v _ => (F.reflected m v i).mul ?_
  refine Finset.analyticOnNhd_fun_sum _ fun w _ => AnalyticOnNhd.mul ?_ (F.holo m w j)
  exact Finset.analyticOnNhd_fun_prod _ fun _ _ => hc _ _

end WickPair

open SlabTransfer MeridianDensity.Rings
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : Slice P μ ι} {κ b : ℝ}

namespace Mesh

variable (L : Mesh S) (W : Window) (hb : 0 < b)

/-- The remaining polynomial computation, entirely on the ordinary
rotation axis. The two coefficient arrays at opposite rotation
parameters come from Wick ordering in the respective halves. -/
def Regression (L : Mesh S) (W : Window) (hb : 0 < b) : Prop :=
  ∀ (Y : Fin L.n → S.Half) (f : S.Half × S.Half) (k : ℕ), 0 < k →
    ∃ (D : Type) (_ : MetricSpace D) (_ : MeasurableSpace D) (_ : BorelSpace D)
      (_ : CompactSpace D) (_ : Nonempty D) (ν : Measure D) (_ : IsFiniteMeasure ν)
      (n : ℕ) (s : Smears P (Fin n) D) (v : s.Speeds) (A : WickPair (Fin n)),
      ∀ r : ℝ, ∀ i j : Fin 2,
        ⟪S.testVector hb f i j,(L.ordinaryCycle W Y r ^ k) (S.testVector hb f i j)⟫_ℂ =
          A.form (Matrix.of (fun a b => v.ordinary ν a b r)) (r * Complex.I) i j

theorem wick_of_regression (h : L.Regression W hb) (hk : |κ| < W.r)
    (Y : Fin L.n → S.Half) (f : S.Half × S.Half) (k : ℕ) (hk' : 0 < k) :
    WickForm P (L.polynomialGram (hk.trans W.lt) hb Y f k) := by
  obtain ⟨D,md,sd,bd,cd,nd,ν,fν,n,s,v,A,hh⟩ := h Y f k hk'
  let u := κ / W.r
  have hu : |u| < 1 := W.unit hk
  let M := v.motion hu
  let C := fun z : ℂ => Matrix.of (fun a b => M.kernel ν a b z)
  have hC (i j) : AnalyticOnNhd ℂ (fun z => C z i j) (band 1) :=
    M.kernel_analytic ν i j
  have he : C u = (v.atReal hu).covariance ν := by
    ext i j
    exact M.kernel_real ν hu i j
  have hi (r : ℝ) : C (r * Complex.I) = Matrix.of (fun a b => v.ordinary ν a b r) := by
    ext i j
    exact (M.kernel_imag ν i j r).trans (v.ordinary_eq ν hu i j r)
  refine ⟨D,md,sd,bd,cd,nd,ν,fν,n,v.atReal hu,A.atPoint u,?_⟩
  rw [← he,← A.form_real]
  ext i j
  rw [← L.entry_real W Y hb f k hk]
  refine band_identity (L.entry_analytic W Y hb f k i j) (A.form_analytic C hC i j)
    ?_ (show (u:ℂ) ∈ band 1 from by simpa [band] using hu)
  intro r
  rw [Mesh.entry,L.cycle_imag,hi]
  exact hh r i j

/-- Unbounded real steps. The hypotheses mention only free kernels,
the ordinary Gaussian realization, and polynomial calculations with
ordinary real rotations. -/
theorem blockModel_of_regression {e : OrthonormalBasis (Index E) ℂ E}
    (hr : S.Realizes e) (h : ∀ W : Window, L.Regression W hb) :
    BlockModel (subspace S.J) L.duration P.radius (L.transfer zero_shift) := by
  apply L.blockModel_of_wick hr hb
  intro κ hk
  exact L.wick_of_regression (Window.around hk) hb (h _) (Window.covers hk)

end Mesh

end Ordered.MeridianApprox
end
