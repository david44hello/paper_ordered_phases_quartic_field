-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxWindow
public import Ordered.Proofs.MeridianApproxSmears

/-! Section 22. Holomorphy of the repeated interval with unbounded polynomial insertions. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer MeridianDensity.Rings

variable {Ω E ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι} {κ b : ℝ}

omit [IsProbabilityMeasure μ] in
theorem moment_complex (A : Op μ) (k : ℕ) (v : H μ) :
    ⟪v,(doubleBlock A ^ k) v⟫_ℂ = (moment A k v : ℂ) := by
  let T := doubleBlock A ^ k
  have ht : T.adjoint = T := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    simp only [T,doubleBlock,star_pow,star_mul,star_star]
  have hr : conj ⟪v,T v⟫_ℂ = ⟪v,T v⟫_ℂ := by
    rw [inner_conj_symm,← ContinuousLinearMap.adjoint_inner_right,ht]
  have hi := congrArg Complex.im hr
  rw [Complex.conj_im] at hi
  change ⟪v,T v⟫_ℂ = (↑(⟪v,T v⟫_ℂ).re : ℂ)
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    linarith

omit [IsProbabilityMeasure μ] in
theorem reverse_prod {I : Type} (l : List I) (A : I → Op μ) :
    (l.reverse.map fun i => (A i).adjoint).prod = star (l.map A).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.reverse_cons,List.map_append,List.prod_append,ih]
    simp only [List.map_cons,List.map_nil,List.prod_nil,List.prod_cons,mul_one,star_mul,
      ContinuousLinearMap.star_eq_adjoint]

omit [IsProbabilityMeasure μ] in
theorem ordered_diff {I : Type} (l : List I) (A : I → ℂ → Op μ)
    (h : ∀ i, DifferentiableOn ℂ (A i) (band 1)) :
    DifferentiableOn ℂ (fun z => (l.map fun i => A i z).prod) (band 1) := by
  induction l with
  | nil => exact differentiableOn_const _
  | cons i l ih => exact (h i).mul ih

namespace Mesh
variable (L : Mesh S) (W : Window) (Y : Fin L.n → S.Half)

/-- The reversed list uses the same complex parameter, not its conjugate.
Only when the parameter is real do we identify it with the adjoint. -/
def cycle (z : ℂ) : Op μ :=
  ((List.finRange L.n).reverse.map fun i => (L.atStep i).flip.hol W (Y i) z).prod *
    ((List.finRange L.n).map fun i => (L.atStep i).hol W (Y i) z).prod

def ordinaryCycle (s : ℝ) : Op μ :=
  ((List.finRange L.n).reverse.map fun i => (L.atStep i).flip.rotated W (Y i) s).prod *
    ((List.finRange L.n).map fun i => (L.atStep i).rotated W (Y i) s).prod

theorem cycle_real (hk : |κ| < W.r) :
    L.cycle W Y (κ / W.r : ℝ) = doubleBlock (L.polynomial (hk.trans W.lt) Y) := by
  simp only [cycle,Slice.Step.hol_real W _ _ hk,Slice.Step.flip_eq,polynomial,doubleBlock,
    reverse_prod]

theorem cycle_imag (s : ℝ) : L.cycle W Y (s * Complex.I) = L.ordinaryCycle W Y s := by
  simp only [cycle,Slice.Step.hol_imag,ordinaryCycle]

theorem cycle_diff : DifferentiableOn ℂ (L.cycle W Y) (band 1) := by
  exact (ordered_diff (μ := μ) (List.finRange L.n).reverse
    (fun i => (L.atStep i).flip.hol W (Y i)) (fun i => (L.atStep i).flip.hol_diff W (Y i))).mul
      (ordered_diff _ (fun i => (L.atStep i).hol W (Y i)) (fun i => (L.atStep i).hol_diff W (Y i)))

end Mesh

namespace Slice
variable (S : Slice P μ ι)

def testVector (hb : 0 < b) (f : S.Half × S.Half) (i j : Fin 2) : H μ :=
  if i = j then
    if i = 0 then Slice.one (μ := μ) else untwisted P S.J hb (S.companion f)
  else untwisted P S.J hb (S.boundary f)

theorem testVector_eval (hb : 0 < b) (f : S.Half × S.Half) (A : Op μ) (k : ℕ) (i j : Fin 2) :
    ⟪S.testVector hb f i j,(doubleBlock A ^ k) (S.testVector hb f i j)⟫_ℂ =
      endpointGram A k (Slice.one (μ := μ)) (untwisted P S.J hb (S.boundary f))
        (untwisted P S.J hb (S.companion f)) i j := by
  rw [moment_complex]
  fin_cases i <;> fin_cases j <;> rfl
end Slice

namespace Mesh
variable (L : Mesh S) (W : Window) (Y : Fin L.n → S.Half)
  (hb : 0 < b) (f : S.Half × S.Half) (k : ℕ)

def entry (i j : Fin 2) (z : ℂ) :=
  ⟪S.testVector hb f i j,(L.cycle W Y z ^ k) (S.testVector hb f i j)⟫_ℂ

theorem entry_analytic (i j : Fin 2) : AnalyticOnNhd ℂ (L.entry W Y hb f k i j) (band 1) := by
  let x := S.testVector hb f i j
  have h : DifferentiableOn ℂ (fun z => (L.cycle W Y z ^ k) x) (band 1) :=
    ((L.cycle_diff W Y).pow k).clm_apply (differentiableOn_const x)
  exact ((innerSL ℂ x).differentiable.comp_differentiableOn h).analyticOnNhd (band_open 1)

theorem entry_real (hk : |κ| < W.r) (i j : Fin 2) :
    L.entry W Y hb f k i j (κ / W.r : ℝ) =
      L.polynomialGram (hk.trans W.lt) hb Y f k i j := by
  rw [entry,L.cycle_real W Y hk,S.testVector_eval]
  rfl

end Mesh

end Ordered.MeridianApprox
end
