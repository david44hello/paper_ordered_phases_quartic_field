-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairControl

/-! Realize the actual scale norm as the norm of a continuous linear
operator, in the type required by Scale.StoppedModel. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block
namespace Heat

variable {I Ω : Type} [Fintype I] {g : Model I} (p : Heat g)
  {s q c : ℝ}

theorem formula (hs : 0 < s) (x : I → ℝ) :
    p.size s x ^ 128 = (∑ i, g.w i * |x i| ^ 128) +
      s ^ (-(1:ℝ)/4) * ∫ u in Ioc 0 s⁻¹, u ^ (-(5:ℝ)/4) *
        avg g.w (p.H u) (fun i j => |x i - x j| ^ 128) := by
  simp only [(show Even 128 by decide).pow_abs]
  rw [p.size_pow hs,p.exact_cost]
  rw [(p.weighted hs (f := fun i j => (x i-x j)^128) (by intro i; simp)).2]

instance factPower : Fact (1 ≤ (128 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Target (I : Type) := PiLp 128 (fun _ : Index I => ℝ)

def linear (s : ℝ) : (I → ℝ) →ₗ[ℝ] Target I :=
  ((WithLp.linearEquiv 128 ℝ (Index I → ℝ)).symm.toLinearMap).comp
    (LinearMap.pi (fun k => (p.weight s k ^ ((1:ℝ)/128)) • coord k))

def J (s : ℝ) : (I → ℝ) →L[ℝ] Target I :=
  ⟨p.linear s, (p.linear s).continuous_of_finiteDimensional⟩

theorem J_apply (s : ℝ) (x : I → ℝ) (k : Index I) :
    p.J s x k = p.weight s k ^ ((1:ℝ)/128) * coord k x := rfl

theorem norm_J (hs : 0 < s) (x : I → ℝ) : ‖p.J s x‖ = p.size s x := by
  rw [PiLp.norm_eq_of_nat 128 (by norm_num),size,cost]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [p.J_apply,Real.norm_eq_abs,(show Even 128 by decide).pow_abs,mul_pow,
      ← Real.rpow_mul_natCast (p.weight_pos hs k)]
    norm_num

theorem decreasingNorm : Scale.DecreasingNorm p.J := by
  intro r t hr ht x
  have hr' := zero_lt_one.trans_le hr
  rw [p.norm_J (hr'.trans_le ht),p.norm_J hr']
  exact Real.rpow_le_rpow (p.cost_pos (hr'.trans_le ht) x) (p.decreasing hr' ht x) (by norm_num)

variable [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → I → ℝ}

theorem norm_block (hq : 1 ≤ q)
    (h : Scale.BlockMoment μ q c (fun t ω => p.size t (X t ω))) :
    Scale.BlockMoment μ q c (fun t ω => ‖p.J t (X t ω)‖) := by
  intro a ha
  obtain ⟨B,hi,hb,he,hm⟩ := h a ha
  refine ⟨B,hi,hb,fun ω t ht => ?_,hm⟩
  change ‖p.J t (X t ω)‖ ^ 128 ≤ B ω
  rw [p.norm_J (zero_lt_one.trans_le (hq.trans (ha.trans ht.1)))]
  exact he ω t ht

end Heat
end Block
end Ordered.TruePair
end
