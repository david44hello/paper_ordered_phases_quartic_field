-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineWalkPeriod
public import Ordered.Proofs.LineWalkVariance
public import Ordered.Proofs.ThermalWindings

@[expose] public section
noncomputable section

namespace Ordered.LineWalk

open Filter Topology Finset Real

/-! ## Discrete time on the line and periodization

The time walk is defined for nonnegative heat times by a limit of
cycles of increasing size. `LineWalkCover` gives exact projection
from a common multiple and the uniform error bound used in
`LineWalkLimit`. The semigroup, conservation and moments are in
`LineWalkSummation` and `LineWalkVariance`. `LineWalkPeriod` proves
the sum over every residue class, even for the one-site quotient.

Use `productHeatData he h` for a supplied spatial heat kernel.
`fold he h hP` gives the folding input with B = 6. Use `winding_sum`
directly as the last argument of `Thermal.Varying.Winding.green`,
or `image_sum` for the integrated kernel of the explicit product.
-/

open Thermal FiniteParts Thermal.Varying MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {L : I → I → ℝ}
  {p : ℝ → I → I → ℝ} {C ε : ℝ} {N : ℕ}

/-- Attach the actual nearest-neighbor time walk on the entire line
to the given spatial kernel. -/
def productHeatData (he : 0 < ε) (h : SpatialGraphHeat w L p C) : ProductHeatData I where
  w := w
  ε := ε
  C_sp := C
  C_tm := 3
  hw_pos := h.hw
  hε_pos := he
  hC_sp_pos := h.hC₀
  hC_tm_pos := by norm_num
  pSpace := p
  hpSpace_nn _ hs := h.nonneg _ hs.le
  hpSpace_markov _ hs := h.markov _ hs.le
  hpSpace_le := h.heat_bound
  hpSpace_cont i j s _ := (h.hasDeriv i j s).continuousAt.continuousWithinAt
  pTime := heat ε
  hpTime_nn _ hs := nonneg he hs.le
  hpTime_even _ hs := even he hs.le
  hpTime_markov _ hs := markov he hs.le
  hpTime_le _ hs := diagonal he hs
  hpTime_mom2_sum _ hs := (second_moment he hs.le).1
  hpTime_mom2_le _ hs := (second_moment he hs.le).2
  hpTime_cont := continuousOn_heat he

theorem fold_of_le (he : 0 < ε) (h : SpatialGraphHeat w L p C)
    (hP : 1 ≤ (N:ℝ)*ε) {B : ℝ} (hb : 6 ≤ B) :
    Thermal.Varying.Fold (productHeatData he h) N B := by
  have : NeZero N := ⟨by intro hn; norm_num [hn] at hP⟩
  refine ⟨by linarith,?_,?_⟩
  · intro u hu n
    have hh := convolution he (half_pos hu).le (half_pos hu).le n
    rw [add_halves] at hh
    exact hh
  · intro u hu m F
    exact (bound he hP hu m F).trans (mul_le_mul_of_nonneg_right hb (by positivity))

/-- Uniform over all perimeter lengths at least one. -/
theorem fold (he : 0 < ε) (h : SpatialGraphHeat w L p C) (hP : 1 ≤ (N:ℝ)*ε) :
    Thermal.Varying.Fold (productHeatData he h) N 6 :=
  fold_of_le he h hP le_rfl

theorem time_sum [NeZero N] (he : 0 < ε) (h : SpatialGraphHeat w L p C)
    {u : ℝ} (hu : 0 < u) (m : ℤ) :
    HasSum (fun j : ℤ => (productHeatData he h).pTime u (m+j*N))
      (TimeWalk.heat ε u (0:ZMod N) (m:ZMod N)) :=
  periodization N he hu.le m

/-- Periodic product heat in the `Fin N × I` coordinates of the winding lemmas. -/
def periodHeat (N : ℕ) [NeZero N] (ε : ℝ) (p : ℝ → I → I → ℝ)
    (u : ℝ) (x y : Fin N × I) :=
  TimeWalk.heat ε u (x.1.val : ZMod N) (y.1.val : ZMod N) * p u x.2 y.2

theorem delta_cast [NeZero N] (t v : Fin N) :
    ((Winding.delta t v : ℤ) : ZMod N) = (v.val : ZMod N) - (t.val : ZMod N) := by
  simp [Winding.delta]

theorem shift [NeZero N] (he : 0 < ε) (u : ℝ) (x y : ZMod N) :
    TimeWalk.heat ε u x y = TimeWalk.heat ε u 0 (y-x) := by
  by_cases hN : 2 ≤ N
  · exact TimeWalk.trans_inv hN he u x y
  have h₁ : N = 1 := by have := NeZero.pos N; omega
  subst N
  rw [Subsingleton.elim x 0, sub_zero]

/-- This is the exact time-image hypothesis of `Winding.green`. -/
theorem winding_sum [NeZero N] (he : 0 < ε) (h : SpatialGraphHeat w L p C)
    (x y : Fin N × I) (u : ℝ) (hu : 0 < u) :
    HasSum (fun j : ℤ => (productHeatData he h).pProd u x.2 y.2
      (Winding.delta x.1 y.1 + j*N)) (periodHeat N ε p u x y) := by
  have hh := (time_sum (N := N) he h hu (Winding.delta x.1 y.1)).mul_right (p u x.2 y.2)
  rw [delta_cast, ← shift he] at hh
  exact hh

theorem winding_green [NeZero N] (he : 0 < ε) (h : SpatialGraphHeat w L p C)
    {ω : Fin N × I → ℝ} {A : ℝ} {D : Fin N × I → Fin N × I → ℝ}
    (hp : MarkovHeatSemigroup ω D (periodHeat N ε p) A) (x y : Fin N × I) :
    HasSum (Winding.image (productHeatData he h) x y)
      (freeResolvent (periodHeat N ε p) 1 x y) :=
  Winding.green hp x y (winding_sum he h x y)

theorem periodHeat_le [NeZero N] (he : 0 < ε) (h : SpatialGraphHeat w L p C)
    (x y : Fin N × I) {u : ℝ} (hu : 0 < u) :
    periodHeat N ε p u x y ≤ ε⁻¹ * (1 / w y.2) := by
  have hm : TimeWalk.heat ε u (x.1.val : ZMod N) (y.1.val : ZMod N) ≤ ε⁻¹ := by
    rw [shift he]
    let m := (y.1.val:ℤ) - (x.1.val:ℤ)
    have ht := hasSum_le (residue_le (nonneg he hu.le) N m)
      (residue_sum N he hu.le m) (mass he hu.le)
    simpa [cyclic,m] using! ht
  exact mul_le_mul hm ((productHeatData he h).pSpace_le_inv_weight hu x.2 y.2)
    (h.nonneg _ hu.le _ _) (inv_nonneg.mpr he.le)

theorem integrable_periodHeat [NeZero N] (he : 0 < ε) (h : SpatialGraphHeat w L p C)
    (x y : Fin N × I) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun u => exp (-v*u) * periodHeat N ε p u x y) (Set.Ioi (0:ℝ)) := by
  have h₁ : Continuous (fun u => TimeWalk.heat ε u (x.1.val : ZMod N) (y.1.val : ZMod N)) :=
    continuous_iff_continuousAt.mpr fun u => (TimeWalk.heat_deriv ε _ _ u).continuousAt
  have h₂ : Continuous (fun u => p u x.2 y.2) :=
    continuous_iff_continuousAt.mpr fun u => (h.hasDeriv _ _ u).continuousAt
  have h₃ : Continuous (fun u => exp (-v*u) * periodHeat N ε p u x y) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).mul (h₁.mul h₂)
  refine Integrable.mono'
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hv) 0).const_mul (ε⁻¹ * (1 / w y.2)))
    (h₃.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hn : 0 ≤ periodHeat N ε p u x y :=
    mul_nonneg (TimeWalk.heat_nonneg he hu.le _ _) (h.nonneg u hu.le _ _)
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hn), mul_comm]
  exact mul_le_mul_of_nonneg_right (periodHeat_le he h x y hu) (exp_pos _).le

/-- Image formula for any positive mass. Direct integration needs only
the finite product bound, so even a one-site time quotient is allowed. -/
theorem green_sum [NeZero N] (he : 0 < ε) (h : SpatialGraphHeat w L p C)
    {v : ℝ} (hv : 0 < v) (x y : Fin N × I) :
    HasSum (fun j : ℤ => (productHeatData he h).lineGreen v x.2 y.2
      (Winding.delta x.1 y.1 + j*N)) (freeResolvent (periodHeat N ε p) v x y) := by
  let H := productHeatData he h
  let f (j : ℤ) (u : ℝ) := exp (-v*u) * H.pProd u x.2 y.2 (Winding.delta x.1 y.1 + j*N)
  let g (u : ℝ) := exp (-v*u) * periodHeat N ε p u x y
  have hs : ∀ᵐ u ∂volume.restrict (Set.Ioi (0:ℝ)), HasSum (fun j => f j u) (g u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (winding_sum he h x y u hu).mul_left _
  refine hasSum_integral_of_dominated_convergence (F := f) (f := g) f
    (fun j => (H.integrableOn_lineGreen_integrand hv x.2 y.2
      (Winding.delta x.1 y.1 + j*N)).aestronglyMeasurable) ?_
    (hs.mono fun _ hu => hu.summable)
    ((integrable_periodHeat he h x y hv).congr (hs.mono fun _ hu => hu.tsum_eq.symm)) hs
  intro j
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact le_of_eq (Real.norm_of_nonneg (show 0 ≤ f j u from
    mul_nonneg (exp_pos _).le (mul_nonneg (H.hpTime_nn u hu _) (H.hpSpace_nn u hu _ _))))

theorem image_sum [NeZero N] (he : 0 < ε) (h : SpatialGraphHeat w L p C)
    (x y : Fin N × I) :
    HasSum (Winding.image (productHeatData he h) x y)
      (freeResolvent (periodHeat N ε p) 1 x y) :=
  green_sum he h zero_lt_one x y

end Ordered.LineWalk
