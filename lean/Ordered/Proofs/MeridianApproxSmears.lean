-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxQuadrature
public import Ordered.Proofs.MeridianApproxMesh
public import Ordered.Proofs.MeridianApproxTensor

/-! Section 22. Smoothed finite Wick forms from cross covariance on the open half. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open Matrix
open scoped Matrix.Norms.L2Operator Real

variable {I D E : Type} [Fintype I] [DecidableEq I]
  [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {P : Rings E}

/-- Finitely many ring smears supported on a common compact subset of
the positive half. D can be a closed angular interval with volume measure.
Time and the cumulative shift may differ between smears. -/
structure Smears (P : Rings E) (I D : Type) [TopologicalSpace D] where
  angle : C(D,ℝ)
  inside : ∀ x, angle x ∈ Ioo 0 π
  ring : I → E
  time : I → ℝ
  shift : I → ℝ
  compatible : P.Compatible time shift
  f : I → C(D,ℂ)

namespace Smears

variable (s : Smears P I D) (ν : Measure D) [IsFiniteMeasure ν]

def point (i j : I) (z : D × D) :=
  P.spectrum.image (s.ring i) (s.ring j) (s.time i - s.time j)
    (location (s.angle z.1) (s.shift i) + conj (location (s.angle z.2) (s.shift j)))

omit [Fintype I] [DecidableEq I] [MeasurableSpace D] [BorelSpace D] in
theorem point_continuous (i j : I) : Continuous (s.point i j) := by
  apply (P.spectrum.image_analytic (s.ring i) (s.ring j) (s.time i - s.time j)).continuousOn.comp_continuous
  · unfold location
    fun_prop
  · intro z
    simp only [MeridianDensity.slab,mem_ofPred_eq,location,Complex.add_re,Complex.conj_re,Complex.mul_re,
      Complex.I_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_mul,sub_zero,add_zero]
    exact ⟨add_pos (s.inside _).1 (s.inside _).1,by linarith [(s.inside z.1).2,(s.inside z.2).2]⟩

def integrand (i j : I) (z : D × D) := conj (s.f i z.1) * s.point i j z * s.f j z.2

omit [Fintype I] [DecidableEq I] [MeasurableSpace D] [BorelSpace D] in
theorem integrand_cont (i j : I) : Continuous (s.integrand i j) :=
  ((Complex.continuous_conj.comp ((s.f i).continuous.comp continuous_fst)).mul
    (s.point_continuous i j)).mul ((s.f j).continuous.comp continuous_snd)

def covariance (ν : Measure D) : Matrix I I ℂ :=
  Matrix.of fun i j => ∫ z, s.integrand i j z ∂ν.prod ν

variable (q : SimpleFunc D D)

abbrev count (I : Type) [Fintype I] (q : SimpleFunc D D) := Fintype.card (I × ↥q.range)

def enum (I : Type) [Fintype I] (q : SimpleFunc D D) :
    Fin (count I q) ≃ I × ↥q.range := (Fintype.equivFin _).symm

def quadrature : Matrix (Fin (count I q)) I ℂ :=
  mix (enum I q) (fun i a => (weight ν q a : ℂ) * s.f i a.val)

def rings (a : Fin (count I q)) := s.ring (enum I q a).1
def times (a : Fin (count I q)) := s.time (enum I q a).1
def angles (s : Smears P I D) (q : SimpleFunc D D) (a : Fin (count I q)) :=
  s.angle (enum I q a).2.val
def shifts (a : Fin (count I q)) := s.shift (enum I q a).1

omit [DecidableEq I] [BorelSpace D] [CompactSpace D] [FiniteDimensional ℂ E] in
theorem half (a) : s.angles q a ∈ Ioo 0 π := s.inside _
omit [DecidableEq I] [BorelSpace D] [CompactSpace D] [FiniteDimensional ℂ E] in
theorem compat : P.Compatible (s.times q) (s.shifts q) := fun i j =>
  s.compatible (enum I q i).1 (enum I q j).1

def Cq := P.crossMatrix (s.rings q) (s.times q) (s.angles q) (s.shifts q)

omit [DecidableEq I] [BorelSpace D] [CompactSpace D] in
theorem Cq_entry (i j : I) (a b : ↥q.range) :
    s.Cq q ((enum I q).symm (i,a)) ((enum I q).symm (j,b)) = s.point i j (a.val,b.val) := by
  rw [Cq,← P.spectrum.image_cross _ _ _ _ (s.half q) (s.compat q)]
  simp only [point,rings,times,angles,shifts,Equiv.apply_symm_apply]

theorem quadrature_entry (i j : I) :
    ((s.quadrature ν q)ᴴ * s.Cq q * s.quadrature ν q) i j =
      ∫ z, s.integrand i j (q z.1,q z.2) ∂ν.prod ν := by
  rw [quadrature,mix_entry,sum_formula ν q]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [s.Cq_entry,integrand,map_mul,Complex.conj_ofReal]
  ring

def discrete (p : PairPolys I) : P.Sample where
  labels := count I q
  x := s.rings q
  t := s.times q
  θ := s.angles q
  c := s.shifts q
  half := s.half q
  ok := s.compat q
  degree := p.degree
  coeff := (p.expand (s.quadrature ν q)).coeff
  symmetric := (p.expand (s.quadrature ν q)).symmetric

omit [IsFiniteMeasure ν] [BorelSpace D] [CompactSpace D] in
theorem discrete_gram (p : PairPolys I) :
    (s.discrete ν q p).gram =
      p.gram ((s.quadrature ν q)ᴴ * s.Cq q * s.quadrature ν q) :=
  p.gram_expand _ _

theorem limit (d : D) (p : PairPolys I) :
    Tendsto (fun n => (s.discrete ν (grid d n) p).gram) atTop (𝓝 (p.gram (s.covariance ν))) := by
  simp_rw [s.discrete_gram]
  apply (p.gram_continuous.tendsto _).comp
  suffices h : Tendsto (fun n i j => ((s.quadrature ν (grid d n))ᴴ * s.Cq (grid d n) *
    s.quadrature ν (grid d n)) i j) atTop (@nhds (I → I → ℂ) Pi.topologicalSpace
      (fun i j => s.covariance ν i j)) from h
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp_rw [s.quadrature_entry]
  exact grid_integral ν d (s.integrand_cont i j)

end Smears

abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

/-- The joint Wick rule on genuine finite polynomials in smooth half
smears. The compact parameter space can be a closed angular interval. -/
def WickForm (P : Rings E) (A : Two) : Prop :=
  ∃ (D : Type) (_ : MetricSpace D) (_ : MeasurableSpace D) (_ : BorelSpace D)
    (_ : CompactSpace D) (_ : Nonempty D) (ν : Measure D) (_ : IsFiniteMeasure ν)
    (n : ℕ) (s : Smears P (Fin n) D) (p : PairPolys (Fin n)),
      A = p.gram (s.covariance ν)

theorem WickForm.discretize {A : Two} (h : WickForm P A) {ε : ℝ} (he : 0 < ε) :
    ∃ W : P.Sample, dist W.gram A < ε := by
  obtain ⟨D,_,_,_,_,⟨d⟩,ν,_,n,s,p,rfl⟩ := h
  obtain ⟨N,hN⟩ := (Metric.tendsto_nhds.mp (s.limit ν d p) ε he).exists
  exact ⟨s.discrete ν (grid d N) p,hN⟩

open SlabTransfer MeridianDensity.Rings
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : Slice P μ ι} {κ b : ℝ}

namespace Mesh
variable (L : Mesh S)

def polynomialGram (hk : |κ| < 1) (hb : 0 < b) (Y : Fin L.n → S.Half)
    (f : S.Half × S.Half) (k : ℕ) :=
  endpointGram (L.polynomial hk Y) k (Slice.one (μ := μ))
    (untwisted P S.J hb (S.boundary f)) (untwisted P S.J hb (S.companion f))

theorem of_wick (hk : |κ| < 1) (hb : 0 < b)
    (h : ∀ Y f k, 0 < k → WickForm P (L.polynomialGram hk hb Y f k)) :
    L.PolynomialTests hk hb :=
  fun Y f k hk' _ he => (h Y f k hk').discretize he

theorem blockModel_of_wick {e : OrthonormalBasis (Index E) ℂ E} (hr : S.Realizes e)
    (hb : 0 < b)
    (h : ∀ κ (hk : |κ| < 1) Y f k, 0 < k → WickForm P (L.polynomialGram hk hb Y f k)) :
    BlockModel (subspace S.J) L.duration P.radius (L.transfer zero_shift) :=
  L.blockModel hr hb (fun κ hk => L.of_wick hk hb (h κ hk))

end Mesh

end Ordered.MeridianApprox
end
