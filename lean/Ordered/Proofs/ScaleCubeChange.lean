-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientFirst

/-! Logarithmic bound on the weighted cubic subtraction. Differentiate the row in scale before bounding it. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Real
namespace Site
variable (a : Reference.Data I d) (b : TruePair.Block.Path a.model)
variable {M s : ℝ}

def derivativeCost (d M : ℝ) := 3*d*M^2

def loss (i : I) (s : ℝ) :=
  ∑ j, a.ref.w j * (a.ref.lam j * (3*b.C s i j ^ 2 * b.sqC s i j))

theorem loss_le (reg : b.Regular M) (hs : 1 ≤ s) (i : I) :
    loss a b i s ≤ derivativeCost d M * s⁻¹ := by
  have hd := a.heat.sizes.nonneg
  have hm := reg.nonneg
  have hp := zero_lt_one.trans_le hs
  calc
    _ ≤ 3*d*(M / √s) * TruePair.square a.model.w (b.C s i) := by
      rw [TruePair.square,Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hl := (abs_le.mp (a.heat.sizes.lam j)).2
      have hc : b.sqC s i j ≤ M / √s :=
        comp_le (fun k => (a.volume k).le) (b.sym s hs) (reg.square s hs) i j
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul hl (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 3*b.C s i j^2))
          (mul_nonneg (by positivity) (b.sq_pos hs i j)) hd) (a.volume j).le).trans_eq ?_
      change _ = 3*d*(M / √s) * (a.ref.w j * b.C s i j ^ 2)
      ring
    _ ≤ 3*d*(M / √s) * (M / √s) :=
      mul_le_mul_of_nonneg_left (reg.square s hs i) (by positivity)
    _ = _ := by
      rw [mul_assoc,← sq,div_pow,sq_sqrt hp.le,derivativeCost]
      ring

theorem growing (reg : b.Regular M) (i : I) :
    MonotoneOn (fun s => derivativeCost d M * log s + Reference.cubeRow a.ref (b.C s) i)
      (Ici 1) := by
  have hd (t : ℝ) (ht : t ∈ Ici (1:ℝ)) : HasDerivAt
      (fun s => derivativeCost d M * log s + Reference.cubeRow a.ref (b.C s) i)
      (derivativeCost d M * t⁻¹ - loss a b i t) t := by
    have hp := zero_lt_one.trans_le (mem_Ici.mp ht)
    have hk := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (((b.deriv t ht i j).pow 3).const_mul (a.ref.lam j)).const_mul (a.ref.w j)
    rw [sub_eq_add_neg]
    refine (((hasDerivAt_log hp.ne').const_mul _).add ?_)
    convert! hk using 1
    rw [loss,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    norm_num [Path.sqC]
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  exact sub_nonneg.mpr (loss_le a b reg (interior_subset ht) i)

def initialCost (d : ℝ) := 3*d*freeConst d*Reference.sqBound d
def changeCost (d : ℝ) := initialCost d / log 2 + derivativeCost d (freeConst d)

theorem change (hs : 1 ≤ s) (i : I) :
    let r := Reference.cubeRow a.ref a.ref.C i - Reference.cubeRow a.ref (b.C s) i
    0 ≤ r ∧ r ≤ changeCost d * log (2*s) := by
  have reg := regular b a.heat rfl rfl
  have hp := zero_lt_one.trans_le hs
  have hd := a.heat.sizes.nonneg
  have hm := reg.nonneg
  have he := Reference.cube a.heat a.coupling (K := b.C s)
    (fun j k => ⟨b.cpos hs j k,b.c_le hs j k⟩)
    (mul_nonneg hm (sqrt_nonneg s)) (reg.change s hs) i
  refine ⟨he.1,?_⟩
  have h0 := (Reference.cube a.heat a.coupling (K := b.C 1)
    (fun j k => ⟨b.cpos le_rfl j k,b.c_le le_rfl j k⟩)
    hm (fun j k => by simpa using! reg.change 1 le_rfl j k) i).2
  change Reference.cubeRow a.ref a.ref.C i - Reference.cubeRow a.ref (b.C 1) i ≤ initialCost d at h0
  have h1 := growing a b reg i (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  simp only [log_one,mul_zero,zero_add] at h1
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have ha : 0 ≤ initialCost d := by
    unfold initialCost Reference.sqBound Scale.Graph.sliceBound
    positivity
  have hc : 0 ≤ derivativeCost d (freeConst d) := by unfold derivativeCost; positivity
  rw [changeCost,log_mul (by norm_num) hp.ne',add_mul,mul_add,div_mul_cancel₀ _ h2.ne',mul_add]
  linarith only [h0,h1,mul_nonneg (div_nonneg ha h2.le) (log_nonneg hs),mul_nonneg hc h2.le]

end Site

end Ordered.ScaleEvolution
end
