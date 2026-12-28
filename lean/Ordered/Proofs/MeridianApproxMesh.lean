-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxStep

/-! Section 22. Propagation of Lp approximations through ordered products and moments. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer MeridianDensity.Rings
open scoped Matrix.Norms.L2Operator

variable {Ω E ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι} {κ : ℝ}

section Limits

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem moment_continuous (k : ℕ) (x : H) : Continuous (fun A : H →L[ℂ] H => moment A k x) := by
  have hd : Continuous (fun A : H →L[ℂ] H => doubleBlock A) := by
    unfold doubleBlock
    exact continuous_id.star.mul continuous_id
  have ht : Continuous (fun A => (doubleBlock A ^ k) x) :=
    (hd.pow k).clm_apply continuous_const
  exact Complex.continuous_re.comp (continuous_const.inner ht)

theorem endpoint_continuous (k : ℕ) (e x y : H) :
    Continuous (fun A : H →L[ℂ] H => endpointGram A k e x y) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [endpointGram]
  all_goals exact Complex.continuous_ofReal.comp (moment_continuous _ _)

end Limits

/-- Ordered positive-gap steps. Dividing a gap need not give equal
lengths on the two sides of any one multiplier. -/
structure Mesh (S : Slice P μ ι) where
  n : ℕ
  atStep : Fin n → S.Step

namespace Mesh

variable (L : Mesh S)

def blocks (hk : |κ| < 1) :=
  (List.finRange L.n).map fun i => (L.atStep i).block hk

def duration :=
  ((List.finRange L.n).map fun i => (L.atStep i).left + (L.atStep i).right).sum

def transfer (hk : |κ| < 1) :=
  ((List.finRange L.n).map fun i => (L.atStep i).op hk).prod

theorem duration_eq (hk : |κ| < 1) : ShiftBlock.duration (L.blocks hk) = L.duration := by
  rw [blocks,ShiftBlock.duration,List.map_map]; rfl

theorem transfer_eq (hk : |κ| < 1) :
    ShiftBlock.transfer (L.blocks hk) = L.transfer zero_shift := by
  rw [blocks,ShiftBlock.transfer,List.map_map]; rfl

theorem twist_eq (hk : |κ| < 1) : ShiftBlock.twist (L.blocks hk) = L.transfer hk := by
  rw [blocks,ShiftBlock.twist,List.map_map]; rfl

def polynomial (hk : |κ| < 1) (Y : Fin L.n → S.Half) : Op μ :=
  ((List.finRange L.n).map fun i => (L.atStep i).onPoly hk (Y i)).prod

theorem approx (hk : |κ| < 1) :
    ∃ f : ℕ → Fin L.n → S.Half, Tendsto (fun n => L.polynomial hk (f n))
      atTop (𝓝 (L.transfer hk)) := by
  choose g hg using fun i => (L.atStep i).approx hk
  exact ⟨fun n i => g i n, tendsto_list_prod _ fun i _ => hg i⟩

theorem endpoint_limit (hk : |κ| < 1) {f : ℕ → Fin L.n → S.Half}
    (h : Tendsto (fun n => L.polynomial hk (f n)) atTop (𝓝 (L.transfer hk)))
    (k : ℕ) (e x y : H μ) :
    Tendsto (fun n => endpointGram (L.polynomial hk (f n)) k e x y) atTop
      (𝓝 (endpointGram (ShiftBlock.twist (L.blocks hk)) k e x y)) := by
  rw [L.twist_eq]
  exact ((endpoint_continuous k e x y).tendsto _).comp h

end Mesh

namespace Slice

variable (S : Slice P μ ι)

def halfComplex (f : S.Half × S.Half) (x : Ω) :=
  (f.1.val x : ℂ) + (f.2.val x : ℂ) * Complex.I

theorem half_mem (f : S.Half × S.Half) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    MemLp (S.halfComplex f) p μ :=
  ((f.1.property.good S.gaussian).mem p hp).ofReal.add
    (((f.2.property.good S.gaussian).mem p hp).ofReal.mul_const Complex.I)

def boundary (f : S.Half × S.Half) : H μ :=
  (S.half_mem f 2 (by norm_num)).toLp _

theorem boundary_ae (f : S.Half × S.Half) : ⇑(S.boundary f) =ᵐ[μ] S.halfComplex f :=
  MemLp.coeFn_toLp _

/-- The product F ΘF. Complex conjugation occurs in Θ. -/
def companionFun (f : S.Half × S.Half) (x : Ω) :=
  S.halfComplex f x * conj (S.halfComplex f (S.θ x))

theorem companion_mem (f : S.Half × S.Half) : MemLp (S.companionFun f) 2 μ := by
  let := twice 2
  let := two_fact 2
  have h := S.half_mem f (2*2) (by norm_num)
  have ht := h.comp_measurePreserving S.reflect
  have hc : MemLp (fun x => conj (S.halfComplex f (S.θ x))) (2*2) μ :=
    ht.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable
      ht.aestronglyMeasurable) (ae_of_all _ fun _ => (Complex.norm_conj _).symm)
  exact h.mul hc

def companion (f : S.Half × S.Half) : H μ := (S.companion_mem f).toLp _

theorem companion_ae (f : S.Half × S.Half) :
    ⇑(S.companion f) =ᵐ[μ] S.companionFun f := MemLp.coeFn_toLp _

def one : H μ := (memLp_const (μ := μ) (p := 2) (1:ℂ)).toLp _

/-- Physical identification of the ordinary Gaussian chaos map on tests.
The two components are finite polynomials in half smears. -/
structure Realizes (e : OrthonormalBasis (Index E) ℂ E) : Prop where
  vacuum_eq : S.J (vacuum _) = one (μ := μ)
  test : ∀ p : MeridianDensity.Polynomial E, ∃ f : S.Half × S.Half,
    S.J (P.rawPolynomial e p) = S.boundary f

end Slice

namespace Mesh
variable (L : Mesh S) {b : ℝ}

/-- Only the polynomial test computation is an input here. It is evaluated
with genuine polynomial multipliers, with no rotational invariance required.
The exterior vectors are independent of the degree of the inserted polynomials. -/
def PolynomialTests (hk : |κ| < 1) (hb : 0 < b) : Prop :=
  ∀ (Y : Fin L.n → S.Half) (f : S.Half × S.Half) (k : ℕ), 0 < k →
    ∀ δ : ℝ, 0 < δ → ∃ W : P.Sample,
      dist W.gram (endpointGram (L.polynomial hk Y) k (Slice.one (μ := μ))
        (untwisted P S.J hb (S.boundary f)) (untwisted P S.J hb (S.companion f))) < δ

/-- Pass from the finite polynomial computation to the actual unbounded
step weights before taking the Fourier cutoff. -/
theorem limits (hk : |κ| < 1) (hb : 0 < b)
    {e : OrthonormalBasis (Index E) ℂ E} (hr : S.Realizes e)
    (ht : L.PolynomialTests hk hb) : ShiftBlock.TestLimits (L.blocks hk) := by
  apply P.testLimits_of_cutoffs e hb S.J _ (vacuum_mode S.J)
  intro p
  obtain ⟨f,hf⟩ := hr.test p
  refine ⟨untwisted P S.J hb (S.companion f),fun k hk' ε he => ?_⟩
  have hx : S.J ((P.free hb.le).second (P.rawPolynomial e p)) =
      untwisted P S.J hb (S.boundary f) := by
    rw [← hf,untwisted,transport_apply,S.J.symm_apply_apply]
  rw [hx,hr.vacuum_eq]
  obtain ⟨Y,hY⟩ := L.approx hk
  have hl := L.endpoint_limit hk hY k (Slice.one (μ := μ))
    (untwisted P S.J hb (S.boundary f)) (untwisted P S.J hb (S.companion f))
  have he' : 0 < ε/3 := by positivity
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hl (ε/3) he').exists
  obtain ⟨W,hw⟩ := ht (Y n) f k hk' (ε/3) he'
  refine ⟨W,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp W.gramAt_limit (ε/3) he'] with N hN
  exact (dist_triangle _ W.gram _).trans
    ((add_le_add hN.le ((dist_triangle _ _ _).trans (add_le_add hw.le hn.le))).trans (by linarith))

theorem blockModel {e : OrthonormalBasis (Index E) ℂ E} (hr : S.Realizes e)
    (hb : 0 < b) (ht : ∀ κ (hk : |κ| < 1), L.PolynomialTests hk hb) :
    BlockModel (subspace S.J) L.duration P.radius (L.transfer zero_shift) :=
  fun κ hk => ⟨L.blocks hk,L.duration_eq hk,L.transfer_eq hk,L.limits hk hb hr (ht κ hk)⟩

end Mesh

end Ordered.MeridianApprox
end
