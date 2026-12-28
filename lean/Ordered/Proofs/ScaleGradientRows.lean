-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientLocal

/-! Write the second gradient as three volume functions. The first is a fixed linear operator applied to the field. -/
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
variable {s : ℝ} (B : Concrete I d q)

def localOne (s : ℝ) (x : I → ℝ) (i : I) := (current B s).deriv₁ i (x i)
def localTwo (s : ℝ) (x : I → ℝ) (i : I) := (current B s).deriv₂ i (x i)
def localThree (x : I → ℝ) (i : I) := 12*B.a.ref.lam i * x i

def convolve (K : I → I → ℝ) (x : I → ℝ) (i : I) :=
  ∑ j, B.a.ref.w j * (K i j * x j)

def one (s : ℝ) := convolve B (B.path.C s)
def two (s : ℝ) := convolve B (fun i j => B.path.C s i j ^ 2)

def changeRow (s : ℝ) (i : I) :=
  Reference.cubeRow B.a.ref B.a.ref.C i - Reference.cubeRow B.a.ref (B.path.C s) i

def weightedDiff (s : ℝ) (x : I → ℝ) (i : I) :=
  ∑ j, B.a.ref.w j * (B.a.ref.lam j * (B.path.C s i j ^ 3 * (x i-x j)))

def correction (s : ℝ) (x : I → ℝ) (i : I) :=
  96 * B.a.ref.lam i * (changeRow B s i * x i + weightedDiff B s x i)

def productOne (s : ℝ) (x : I → ℝ) := localTwo B s x * one B s (localOne B s x)
def productTwo (s : ℝ) (x : I → ℝ) := localThree B x * two B s (localTwo B s x)

theorem decompose (s : ℝ) (x : I → ℝ) :
    derivativeRow (current B s) x = correction B s x - productOne B s x - productTwo B s x := by
  ext i
  simp only [derivativeRow,correction,changeRow,Reference.cubeRow,Scale.single,weightedDiff,
    productOne,productTwo,Pi.sub_apply,Pi.mul_apply,one,two,convolve,Finset.mul_sum,
    Finset.sum_mul,sub_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change B.a.ref.w j * edgeGrad (current B s) i j (x i) (x j) = _
  unfold edgeGrad localTwo localOne localThree
  simp only [current,graph,Concrete.path,Modes.path]
  ring

variable {p : ℝ}
theorem one_norm (hs : 1 ≤ s) (hp : 1 ≤ p) (x : I → ℝ) :
    Volume.lp B.a.ref.w p (one B s x) ≤ (1/s) * Volume.lp B.a.ref.w p x := by
  have hp' := zero_lt_one.trans_le hs
  refine Volume.schur B.a.volume hp (B.path.cpos hs) (B.path.sym _ hs) (by positivity) ?_ x
  intro i
  rw [le_div_iff₀' hp']
  exact B.path.c_small hs i

theorem two_norm (hs : 1 ≤ s) (hp : 1 ≤ p) (x : I → ℝ) :
    Volume.lp B.a.ref.w p (two B s x) ≤ (freeConst d / √s) * Volume.lp B.a.ref.w p x := by
  have h := regular B.path B.a.heat rfl rfl
  have hm := h.nonneg
  refine Volume.schur B.a.volume hp (K := fun i j => B.path.C s i j ^ 2)
    (fun i j => sq_nonneg _) (fun i j => by rw [B.path.sym s hs i j])
    (by positivity) (h.square s hs) x

theorem three_norm (hp : 0 < p) (x : I → ℝ) :
    Volume.lp B.a.ref.w p (localThree B x) ≤ 12*d * Volume.lp B.a.ref.w p x := by
  have hd := B.a.heat.sizes.nonneg
  refine Volume.bound B.a.volume hp (by positivity) fun i => ?_
  rw [localThree,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<12)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (B.a.heat.sizes.lam i) (by norm_num)) (abs_nonneg _)

end Site

end Ordered.ScaleEvolution
end
