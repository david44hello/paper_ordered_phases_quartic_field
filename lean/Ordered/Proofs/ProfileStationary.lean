-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileDiagonal
public import Ordered.Proofs.ProfileCharts
public import Ordered.Proofs.ProfileCurvature

/-!
# Fixed-ring row quadrature and the chart mass

Sections 18 to 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Profile

open Filter Topology MeasureTheory Set

open Ordered.Collars Ordered.Curvature Ordered.Pressure

variable {R lam mu h t x : ℝ} {D : Traces} {F G : LocalRows}

/-- Time stationarity of the two line rows on one sequence of grids.
mark j sends cylinder time to its sampled cell endpoint. The identities
are ordinary time quadrature, with h₀ and t₀ the spatial row sums. -/
structure Stationary (P : ℕ → Ring R lam) (h t : ℝ) where
  mark : ℕ → ℝ → ℝ
  meas : ∀ j, Measurable (mark j)
  inside : ∀ j s, s ∈ Ioc 0 (period R) → mark j s ∈ Icc 0 (period R)
  approach : ∀ s ∈ Ioc 0 (period R), Tendsto (fun j => mark j s) atTop (𝓝 s)
  h₀ : ℕ → ℝ
  t₀ : ℕ → ℝ
  fourth : ∀ j (f : ℝ → ℝ), Continuous f →
    (∑ i, (P j).G.w i * f ((P j).time i) * ((P j).F i).h) =
      h₀ j * ∫ s in Ioc 0 (period R), f (mark j s)
  triangle : ∀ j (f : ℝ → ℝ), Continuous f →
    (∑ i, (P j).G.w i * f ((P j).time i) * ((P j).F i).t) =
      t₀ j * ∫ s in Ioc 0 (period R), f (mark j s)
  fourthLimit : Tendsto h₀ atTop (𝓝 h)
  triangleLimit : Tendsto t₀ atTop (𝓝 t)

namespace Stationary

variable {P : ℕ → Ring R lam} (S : Stationary P h t)

theorem powers (n : ℕ) :
    Tendsto (fun j => ∫ s in Ioc 0 (period R), profile R (S.mark j s)^n)
      atTop (𝓝 (moment R n)) := by
  have hi : IntegrableOn (fun _ => (5:ℝ)^n) (Ioc 0 (period R)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine tendsto_integral_of_dominated_convergence _ (fun j =>
    (((continuous_profile R).measurable.comp (S.meas j)).pow_const n).aestronglyMeasurable)
    hi ?_ ?_
  · intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hmem := profile_mem (P j).hR (S.inside j s hs)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (zero_le_one.trans hmem.1) _)]
    exact pow_le_pow_left₀ (zero_le_one.trans hmem.1) hmem.2 _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (((continuous_profile R).tendsto s).comp (S.approach s hs)).pow n

/-- The fixed-ring analytic inputs reduce to convergence of the raw
trace integrals with the same normalization and of the two spatial
rows. No quadrature assumption on the reflected profile remains. -/
def refinements (norm : ℕ → ℝ)
    (hf : Tendsto (fun j => norm j + (P j).logIntegral (fun _ => x)) atTop (𝓝 (D.logT x)))
    (hp : Tendsto (fun j => norm j + (P j).logIntegral (profile R)) atTop (𝓝 (Real.log D.loop))) :
    Refinements R lam h t x D where
  P := P
  norm := norm
  frozen := hf
  physical := hp
  fourth := by
    refine (S.fourthLimit.const_mul (period R)).congr fun j => ?_
    have he := S.fourth j (fun _ => 1) continuous_const
    simp only [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le
      (period_pos (P j).hR).le,sub_zero,mul_one] at he
    simpa only [Ring.fourth,one_pow,mul_one,mul_comm (period R)] using he.symm
  triangle := by
    refine (S.triangleLimit.const_mul (period R)).congr fun j => ?_
    have he := S.triangle j (fun _ => 1) continuous_const
    simp only [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le
      (period_pos (P j).hR).le,sub_zero,mul_one] at he
    simpa only [Ring.triangle,one_pow,mul_one,mul_comm (period R)] using he.symm
  fourth_loop := (S.fourthLimit.mul (S.powers 2)).congr fun j =>
    (S.fourth j _ ((continuous_profile R).pow 2)).symm
  triangle_loop := (S.triangleLimit.mul (S.powers 3)).congr fun j =>
    (S.triangle j _ ((continuous_profile R).pow 3)).symm

end Stationary

/-- The conformal potential on an exact chart. -/
def potential (R p : ℝ) := (1-1/(4*R^2))/p^2

theorem coefficient (K : CylinderCurvatureKernelBounds F G R) {p : ℝ} (hp : 0 < p)
    (lam mu a : ℝ) :
    (potential R p - 1 + mass R lam mu K.BR1 K.JR1 a/p^2)/2 =
    exactChartB R lam mu K.BR1 K.JR1 p a := by
  unfold exactChartB chartQuadraticB potential mass
  field_simp
  ring

/-- The quadratic term at Euclidean mass one is independent of B_R
and J_R. This also identifies the reference used by the flat tori. -/
theorem physical_mass (L : Lattices lam mu) (K : CylinderCurvatureKernelBounds F G R)
    {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    transferResidual (physicalRows F p) (euclidean L G p) (lam*a/p)
      ((potential R p - 1 + mass R lam mu K.BR1 K.JR1 a/p^2)/2) = dFlat lam mu (a/p)/2 := by
  rw [coefficient K hp]
  exact chart_mass L K hp ha

/-- Along samples converging in an exact chart, only the potential,
dilation, and line residual have to be matched. -/
theorem coeff_limit (K : CylinderCurvatureKernelBounds F G R)
    {p a : ℝ} (hp : 0 < p) {f V d α : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 p)) (hV : Tendsto V atTop (𝓝 (potential R p)))
    (hd : Tendsto d atTop (𝓝 (mass R lam mu K.BR1 K.JR1 a)))
    (ha : Tendsto α atTop (𝓝 a)) :
    Tendsto (fun i => lam*α i/f i) atTop (𝓝 (lam*a/p)) ∧
    Tendsto (fun i => (V i-1+d i/f i^2)/2) atTop (𝓝 (exactChartB R lam mu K.BR1 K.JR1 p a)) := by
  rw [← coefficient K hp]
  exact ⟨(ha.const_mul _).div hf hp.ne',
    ((hV.sub_const 1).add (hd.div (hf.pow 2) (by positivity))).div_const _⟩

end Ordered.Profile
