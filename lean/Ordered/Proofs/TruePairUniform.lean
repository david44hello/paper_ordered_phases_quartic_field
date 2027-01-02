-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairHigh

/-! All numerical requirements on the mass shift are eventually
satisfied uniformly in the graph. The high-mass estimates on the
physical family are hypotheses here. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
open Ordered.TruePair.Block
namespace Reference

variable {I : Type} [Fintype I] {d τ lmin : ℝ}

/-- The high-mass part of the input, specialized to a single mass and
the indicated uniform positive field. -/
structure HighInput (a : Data I d) (b : Block.Path a.model) (τ lmin : ℝ) : Prop where
  lower : 0 < lmin
  coupling : ∀ i, lmin ≤ a.ref.lam i
  reference : ∀ i j, |gamma a b τ i j - b.C τ i j| ≤ 1
  rows : ∀ i, row a.ref.w (gamma a b τ i) ≤ 2/(1+τ)
  third : Third a b τ (fieldSize lmin (span d τ))

structure Large (d τ : ℝ) : Prop where
  shift : 1 ≤ τ
  large : lowCost d ≤ Real.sqrt τ
  small : 36*d*budget d τ ≤ 1/2
  positive : 12*d + 288*d^2*budget d τ ≤ 1+τ

theorem eventually_large (d : ℝ) : ∀ᶠ τ : ℝ in atTop, Large d τ := by
  have hb : Tendsto (budget d) atTop (𝓝 0) := by
    have he := (tendsto_const_nhds (x := freeConst d)).div_atTop Real.tendsto_sqrt_atTop
    have hf := (tendsto_const_nhds (x := (4:ℝ))).div_atTop (tendsto_atTop_add_const_left _ 1
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
    simpa only [zero_add] using! he.add hf
  have h₁ := hb.const_mul (36*d)
  have h₂ := hb.const_mul (288*d^2)
  rw [mul_zero] at h₁ h₂
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop (lowCost d)),h₁.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    h₂.eventually (ge_mem_nhds (zero_lt_one : (0:ℝ) < 1)),eventually_ge_atTop (12*d)]
    with τ ht hbig hsmall hrem hbase
  exact ⟨ht,hbig,hsmall,by linarith⟩

variable {a : Data I d} {b : Block.Path a.model}

theorem HighInput.high (h : HighInput a b τ lmin) (ht : Large d τ) :
    High a b τ lmin :=
  ⟨ht.shift,ht.large,ht.small,ht.positive,h.lower,h.coupling,h.reference,h.rows⟩

def fieldLevel (d τ lmin : ℝ) := fieldSize lmin (span d τ)
def meanBound (d τ lmin : ℝ) := 2 * starting lmin (span d τ)

theorem HighInput.criterion (h : HighInput a b τ lmin) (ht : Large d τ) :
    Criterion a b τ (fieldLevel d τ lmin) (meanBound d τ lmin) :=
  (h.high ht).criterion h.third

end Reference
end Ordered.TruePair
end
