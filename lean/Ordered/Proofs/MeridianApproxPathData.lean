-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxPath
public import Ordered.Proofs.MeridianApproxOrdinary

/-! Section 22. Using just the upper three entries of the ordinary path expectation. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer MeridianDensity.Rings Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {Ω ι D E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι} {b κ : ℝ}

theorem hermitian {n : ℕ} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
    [CompactSpace D] [Nonempty D] (ν : Measure D) [IsFiniteMeasure ν] (s : Smears P (Fin n) D)
    (A : PairPolys (Fin n)) : (A.gram (s.covariance ν)).IsHermitian := by
  let d := Classical.arbitrary D
  have h : 0 ≤ A.gram (s.covariance ν) := by
    refine ge_of_tendsto' (s.limit ν d A) fun l => ?_
    rw [← Rings.Sample.gram_eq,Matrix.nonneg_iff_posSemidef]
    exact WickSample.gram_pos _
  exact (Matrix.nonneg_iff_posSemidef.mp h).isHermitian

omit [IsProbabilityMeasure μ] in
theorem endpoint_hermitian (T : Op μ) (k : ℕ) (e x y : H μ) :
    (endpointGram T k e x y).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> exact Complex.conj_ofReal _

theorem upper_eq {A B : Two} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : ∀ i j, i ≤ j → A i j = B i j) : A = B := by
  ext i j
  rcases le_total i j with he|he
  · exact h i j he
  · rw [← ha.eq,← hb.eq,Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,h j i he]

namespace Mesh
variable (L : Mesh S) (W : Window) (hb : 0 < b)

theorem upper_wick (hk : |κ| < W.r) (Y : Fin L.n → S.Half) (f : S.Half × S.Half) (k : ℕ)
    {n : ℕ} [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D] [Nonempty D]
    (ν : Measure D) [IsFiniteMeasure ν] (s : Smears P (Fin n) D) (v : s.Speeds)
    (A : WickPair (Fin n))
    (hh : ∀ r : ℝ, ∀ i j : Fin 2, i ≤ j →
      ⟪S.testVector hb f i j,(L.ordinaryCycle W Y r ^ k) (S.testVector hb f i j)⟫_ℂ =
        A.form (Matrix.of (fun a b => v.ordinary ν a b r)) (r * Complex.I) i j) :
    WickForm P (L.polynomialGram (hk.trans W.lt) hb Y f k) := by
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
  refine ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,ν,inferInstance,
    n,v.atReal hu,A.atPoint u,?_⟩
  refine upper_eq (endpoint_hermitian _ _ _ _ _) (hermitian ν _ _) fun i j hij => ?_
  rw [← he,← A.form_real,← L.entry_real W Y hb f k hk]
  refine band_identity (L.entry_analytic W Y hb f k i j) (A.form_analytic C hC i j)
    ?_ (show (u:ℂ) ∈ band 1 from by simpa [band] using hu)
  intro r
  rw [Mesh.entry,L.cycle_imag,hi]
  exact hh r i j hij

end Mesh

namespace Mesh
variable (L : Mesh S) (W : Window) (hb : 0 < b)

/-- All remaining conditions are on the ordinary free process. The path
law used to identify the Gaussian smears may depend on the real rotation
parameter. The two polynomials, the smears and velocities may not. -/
def PathData (L : Mesh S) (W : Window) (hb : 0 < b) : Prop :=
  ∀ (Y : Fin L.n → S.Half) (f : S.Half × S.Half) (k : ℕ), 0 < k →
    ∃ (D : Type) (_ : MetricSpace D) (_ : MeasurableSpace D) (_ : BorelSpace D)
      (_ : CompactSpace D) (_ : Nonempty D) (ν : Measure D) (_ : IsFiniteMeasure ν)
      (n m : ℕ) (s : Smears P (Fin n) D) (v : s.Speeds) (B : Matrix (Fin n) (Fin n) ℂ)
      (F : Expansion (Fin n) (Fin m)), ∀ r : ℝ,
      ∃ (Λ : Type) (_ : MeasurableSpace Λ) (η : Measure Λ) (_ : IsProbabilityMeasure η)
        (x : ℕ → Λ → Ω) (X Z : Fin n → Λ → ℝ),
        Link.Markov η x (L.path W hb Y k r) ∧
        Expansion.Ordinary η X Z (v.same ν B (-r)) (v.same ν B r)
          (Matrix.of fun i j => v.reflected.ordinary ν i j r) ∧
        ∀ i j : Fin 2, i ≤ j → ∀ᵐ ω ∂η,
          conj (S.start f i j (x 0 ω)) * Link.read x (L.path W hb Y k r) ω *
            S.start f i j (x (L.path W hb Y k r).length ω) =
          conj (F.evaluate X i ω) * F.evaluate Z j ω

theorem of_path {e : OrthonormalBasis (Index E) ℂ E} (hr : S.Realizes e)
    (hp : L.PathData W hb) (hk : |κ| < W.r) :
    L.PolynomialTests (hk.trans W.lt) hb := by
  apply L.of_wick
  intro Y f k hk'
  obtain ⟨D,md,sd,bd,cd,nd,ν,fν,n,m,s,v,B,F,h⟩ := hp Y f k hk'
  refine L.upper_wick W hb hk Y f k ν s v.reflected (F.powers _ (v.side_analytic ν B)).wick ?_
  intro r i j hij
  obtain ⟨Λ,mΛ,η,pη,x,X,Z,hm,hg,he⟩ := h r
  rw [L.expectation W hb Y k r hr hm,integral_congr_ae (he i j hij)]
  rw [← v.side_rotated ν B r,← v.side_reflected ν B r] at hg
  exact F.ordinary_wick (v.side_analytic ν B) hg i j

/-- The finite interaction satisfies the exact BlockModel interface from
PressureReflection. No path identity at imaginary longitude is required. -/
theorem blockModel_of_path {e : OrthonormalBasis (Index E) ℂ E} (hr : S.Realizes e)
    (hp : ∀ W : Window, L.PathData W hb) :
    BlockModel (subspace S.J) L.duration P.radius (L.transfer zero_shift) :=
  L.blockModel hr hb fun _ hk =>
    L.of_path (Window.around hk) hb hr (hp _) (Window.covers hk)

end Mesh

end Ordered.MeridianApprox
end
