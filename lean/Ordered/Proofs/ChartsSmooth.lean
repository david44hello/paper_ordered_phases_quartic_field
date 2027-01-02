-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsPotential
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smoothing the two time corners
The two linear
expressions for the logarithm are blended near the midpoint. The height
vanishes in collars of the endpoints before periodization.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Real
open scoped ContDiff

namespace Ordered.Charts

/-- Periodize a function with equal flat collars. This avoids differentiating
the discontinuous choice of a lift across a period boundary. -/
theorem smooth_periodize {T r c : ℝ} {u : ℝ → ℝ}
    (hr : 0 < r) (hrT : r < T) (hu : ContDiff ℝ ∞ u)
    (hL : ∀ x ≤ r, u x = c) (hR : ∀ x ≥ T - r, u x = c) :
    ContDiff ℝ ∞ (fun t => u (toIcoMod (hr.trans hrT) 0 t)) := by
  have hp := hr.trans hrT
  rw [contDiff_iff_contDiffAt]
  intro t
  let n := toIcoDiv hp 0 t
  have hm : t - n • T ∈ Ico 0 T := by
    have he := toIcoMod_add_toIcoDiv_zsmul hp 0 t
    rw [← eq_sub_iff_add_eq.mpr he]
    exact toIcoMod_mem_Ico' hp t
  have hmod : ∀ y : ℝ, toIcoMod hp 0 y = toIcoMod hp 0 (y - n • T) :=
    fun y => (toIcoMod_sub_zsmul hp 0 y n).symm
  have heq : ∀ y ∈ Ico 0 T, toIcoMod hp 0 y = y := by
    intro y hy
    exact (toIcoMod_eq_self hp).mpr (by simpa using hy)
  have hc : ContinuousAt (fun y => y - n • T) t := by fun_prop
  rcases hm.1.eq_or_lt with h | h
  · have hm' : t - n • T ∈ Ioo (-r) r := by rw [← h]; exact ⟨neg_neg_of_pos hr, hr⟩
    refine (contDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    filter_upwards [hc (isOpen_Ioo.mem_nhds hm')] with y hy
    change y - n • T ∈ Ioo (-r) r at hy
    rw [hmod]
    by_cases hn : 0 ≤ y - n • T
    · rw [heq _ ⟨hn, hy.2.trans hrT⟩, hL _ hy.2.le]
    · rw [← toIcoMod_periodic hp 0 (y - n • T),
        heq _ ⟨by linarith [hy.1], by linarith⟩, hR _ (by linarith [hy.1])]
  · have hm' : t - n • T ∈ Ioo 0 T := ⟨h,hm.2⟩
    have hf : ContDiffAt ℝ ∞ (fun y => u (y - n • T)) t := by fun_prop
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [hc (isOpen_Ioo.mem_nhds hm')] with y hy
    change y - n • T ∈ Ioo 0 T at hy
    rw [hmod, heq _ ⟨hy.1.le, hy.2⟩]

namespace Physical

variable (P : Physical)

def gate (ℓ x : ℝ) := smoothTransition ((2*x - ℓ) / ℓ)
def blend (ℓ x : ℝ) := smoothTransition ((x - P.period/2 + ℓ) / (2*ℓ))
def height (ℓ x : ℝ) := gate ℓ x * gate ℓ (P.period - x) *
  (x + (P.period - 2*x) * P.blend ℓ x)

theorem gate_off {ℓ x : ℝ} (hℓ : 0 < ℓ) (hx : x ≤ ℓ/2) : gate ℓ x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hℓ.le)

theorem gate_on {ℓ x : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) : gate ℓ x = 1 :=
  smoothTransition.one_of_one_le ((one_le_div hℓ).mpr (by linarith))

def arcs (ℓ : ℝ) := Ioo ℓ (P.period/2 - ℓ) ∪ Ioo (P.period/2 + ℓ) (P.period - ℓ)

theorem exact_height {ℓ x : ℝ} (hℓ : 0 < ℓ) (hx : x ∈ P.arcs ℓ) :
    P.height ℓ x = min x (P.period - x) := by
  have hl : ℓ ≤ x := by rcases hx with ⟨h,-⟩ | ⟨h,-⟩ <;> linarith [P.period_pos]
  have hr : ℓ ≤ P.period - x := by rcases hx with ⟨-,h⟩ | ⟨-,h⟩ <;> linarith [P.period_pos]
  rw [height, gate_on hℓ hl, gate_on hℓ hr, blend]
  rcases hx with ⟨-,h⟩ | ⟨h,-⟩
  · rw [smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
      min_eq_left (by linarith)]
    ring
  · rw [smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith)),
      min_eq_right (by linarith)]
    ring

def smoothRoot (ℓ t : ℝ) := exp ((P.height ℓ (toIcoMod P.period_pos 0 t) / P.R) / 2)

theorem smooth_root {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) :
    ContDiff ℝ ∞ (P.smoothRoot ℓ) := by
  have hg : ContDiff ℝ ∞ (gate ℓ) := by
    exact (smoothTransition.contDiff (n := ⊤)).comp
      (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => (2*x - ℓ)/ℓ))
  have hb : ContDiff ℝ ∞ (P.blend ℓ) := by
    exact (smoothTransition.contDiff (n := ⊤)).comp
      (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => (x - P.period/2 + ℓ)/(2*ℓ)))
  have hh : ContDiff ℝ ∞ (P.height ℓ) := by unfold height; fun_prop
  have hc : ContDiff ℝ ∞ (fun t => P.height ℓ (toIcoMod P.period_pos 0 t)) := by
    apply smooth_periodize (c := 0) (half_pos hℓ) (by linarith) hh
    · intro x hx; simp [height, gate_off hℓ hx]
    · intro x hx; simp [height, gate_off hℓ (by linarith : P.period - x ≤ ℓ/2)]
  exact ((hc.div_const P.R).div_const 2).exp

def smoothFactor (ℓ : ℝ) (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) : Factor P :=
  let h := P.smooth_root hℓ hT
  let h' : ContDiff ℝ ∞ (deriv (P.smoothRoot ℓ)) := (contDiff_infty_iff_deriv.mp h).2
  { u := P.smoothRoot ℓ
    v := deriv (P.smoothRoot ℓ)
    w := deriv (deriv (P.smoothRoot ℓ))
    pos := fun _ => exp_pos _
    periodic := by intro t; unfold smoothRoot; rw [toIcoMod_periodic]
    first := fun t => (h.differentiable (by simp) t).hasDerivAt
    second := fun t => (h'.differentiable (by simp) t).hasDerivAt
    cont := h'.continuous_deriv (by simp) }

theorem smooth_exact {ℓ t : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) (ht : t ∈ P.arcs ℓ) :
    (P.smoothFactor ℓ hℓ hT).f t = P.profile t := by
  have hm : t ∈ Ico 0 (0 + P.period) := by
    rcases ht with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> constructor <;> linarith
  change P.smoothRoot ℓ t ^ 2 = _
  rw [smoothRoot, (toIcoMod_eq_self P.period_pos).mpr hm, P.exact_height hℓ ht,
    Real.exp_half, Real.sq_sqrt (exp_pos _).le]
  rfl

theorem smooth_potential {ℓ t : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) (ht : t ∈ P.arcs ℓ) :
    (P.smoothFactor ℓ hℓ hT).potential t = P.V (P.profile t) := by
  apply Factor.on_arc
  · rcases ht with ⟨-,h⟩ | ⟨h,-⟩ <;> linarith
  · filter_upwards [(isOpen_Ioo.union isOpen_Ioo).mem_nhds ht] with x hx
    exact P.smooth_exact hℓ hT hx

end Physical

end Ordered.Charts
