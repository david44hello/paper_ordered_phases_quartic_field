-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxSlice

/-! Section 22. Unbounded step multipliers and their polynomial approximations. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer MeridianDensity.Rings
variable {Ω E ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι} {κ : ℝ}

theorem zero_shift : |(0:ℝ)| < 1 := by simp

namespace Slice.Step

variable (b : Step S)

def rightVec (hk : |κ| < 1) : Lp ℝ (S.gain b.rpos hk).exponent μ :=
  (b.moments _ (S.gain b.rpos hk).exponent_ne_top).toLp _

def leftVec (hk : |κ| < 1) : Lp ℝ (S.gain b.lpos hk).exponent μ :=
  (b.moments _ (S.gain b.lpos hk).exponent_ne_top).toLp _

def ins (hk : |κ| < 1) := (S.gain b.rpos hk).insert S.reflect (b.rightVec hk)
def revIns (hk : |κ| < 1) := (S.gain b.lpos hk).insert S.reflect (b.leftVec hk)

theorem ins_acts (hk : |κ| < 1) :
    Acts (b.ins hk) (doubled S.θ b.half) (gap P S.J b.rpos hk) :=
  (S.gain b.rpos hk).acts S.reflect (MemLp.coeFn_toLp _)

theorem rev_acts (hk : |κ| < 1) :
    Acts (b.revIns hk) (doubled S.θ b.half) (gap P S.J b.lpos hk) :=
  (S.gain b.lpos hk).acts S.reflect (MemLp.coeFn_toLp _)

def op (hk : |κ| < 1) := (gap P S.J b.lpos hk).comp (b.ins hk)
def reverseOp (hk : |κ| < 1) := (gap P S.J b.rpos hk).comp (b.revIns hk)

theorem reverse_eq (hk : |κ| < 1) : (b.op hk).adjoint = b.reverseOp hk :=
  (b.ins_acts hk).adjoint (b.rev_acts hk) (gap_adj _ _ _ _) (gap_adj _ _ _ _)

theorem input_mode (hk : |κ| < 1) (n : ℤ) :
    ActsByShift (subspace S.J n) (κ*n*b.right/P.radius) (b.ins zero_shift) (b.ins hk) :=
  (b.ins_acts zero_shift).shift (b.ins_acts hk) S.preserves S.rotate b.invariant
    (gap_mode P S.J b.rpos hk n)

theorem reverse_mode (hk : |κ| < 1) (n : ℤ) :
    ActsByShift (subspace S.J n) (κ*n*b.left/P.radius)
      (b.revIns zero_shift) (b.revIns hk) :=
  (b.rev_acts zero_shift).shift (b.rev_acts hk) S.preserves S.rotate b.invariant
    (gap_mode P S.J b.lpos hk n)

theorem mode (hk : |κ| < 1) (n : ℤ) :
    ActsByShift (subspace S.J n) (κ*n*(b.left+b.right)/P.radius)
      (b.op zero_shift) (b.op hk) := by
  rw [mul_add,add_div]
  exact (gap_mode P S.J b.lpos hk n).mul (b.input_mode hk n)

theorem adj_preserves (hk : |κ| < 1) (v : H μ) (hv : v ∈ subspace S.J 0) :
    (b.op hk).adjoint v ∈ subspace S.J 0 := by
  rw [b.reverse_eq hk]
  have hm := (gap_mode P S.J b.rpos hk 0).mul (b.reverse_mode hk 0)
  change (gap P S.J b.rpos hk * b.revIns hk) v ∈ subspace S.J 0
  rw [hm.2 _ hv]
  exact Submodule.smul_mem _ _ (hm.1 _ hv)

def block (hk : |κ| < 1) : ShiftBlock (subspace S.J) P.radius κ where
  d := b.left+b.right
  base := b.op zero_shift
  twisted := b.op hk
  mode := b.mode hk
  base_adj := b.adj_preserves zero_shift
  twisted_adj := b.adj_preserves hk

/-- Insertion of a positive-half polynomial and its reflection. -/
def onPoly (hk : |κ| < 1) (f : S.Half) : Op μ :=
  (gap P S.J b.lpos hk).comp ((S.gain b.rpos hk).insert S.reflect (S.polyWeight b.rpos hk f))

theorem poly_acts (hk : |κ| < 1) (f : S.Half) :
    Acts ((S.gain b.rpos hk).insert S.reflect (S.polyWeight b.rpos hk f))
      (doubled S.θ f.val) (gap P S.J b.rpos hk) :=
  (S.gain b.rpos hk).acts S.reflect (S.polyWeight_ae b.rpos hk f)

theorem poly_adj (hk : |κ| < 1) (f : S.Half) :
    (b.onPoly hk f).adjoint = (gap P S.J b.rpos hk).comp
      ((S.gain b.lpos hk).insert S.reflect (S.polyWeight b.lpos hk f)) :=
  (b.poly_acts hk f).adjoint
    ((S.gain b.lpos hk).acts S.reflect (S.polyWeight_ae b.lpos hk f))
    (gap_adj _ _ _ _) (gap_adj _ _ _ _)

/-- Each side may use its own smoothing exponent. Only the right exponent
is needed to obtain norm convergence, including convergence of adjoints. -/
theorem approx (hk : |κ| < 1) :
    ∃ f : ℕ → S.Half,
      Tendsto (fun n => b.onPoly hk (f n)) atTop (𝓝 (b.op hk)) := by
  let D := S.gain b.rpos hk
  obtain ⟨F,hF,h⟩ := S.gaussian.functions b.measurable D.exponent_ne_top
    (b.moments D.exponent D.exponent_ne_top)
  let f := fun n => (⟨F n,hF n⟩ : S.Half)
  have ht : Tendsto (fun n => S.polyWeight b.rpos hk (f n)) atTop (𝓝 (b.rightVec hk)) := h
  have hs := ((D.insert_continuous S.reflect).tendsto _).comp ht
  have hc : Continuous (fun U : Op μ => (gap P S.J b.lpos hk).comp U) :=
    continuous_const.clm_comp continuous_id
  exact ⟨f, (hc.tendsto _).comp hs⟩

end Slice.Step

end Ordered.MeridianApprox
end
