-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileRing

/-!
# Removing the auxiliary ring grids by a single diagonal

Sections 18 to 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Profile

open Filter Topology MeasureTheory Set

open Ordered.Collars Ordered.Curvature Ordered.Pressure

variable {R lam x h t : ℝ}

namespace Ring

variable (P : Ring R lam)

/-- The two stationary counterterm sums in cylinder units. -/
def fourth (a : ℝ → ℝ) := ∑ i, P.G.w i * (a (P.time i))^2 * (P.F i).h
def triangle (a : ℝ → ℝ) := ∑ i, P.G.w i * (a (P.time i))^3 * (P.F i).t

theorem vacuum_formula (a : ℝ → ℝ) :
    P.vacuumSum a = (-12*lam^2)*P.fourth a + 288*lam^3*P.triangle a := by
  unfold vacuumSum localVacuumSum fourth triangle
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold localVacuumDensity k
  ring

theorem constant_formula (x : ℝ) :
    P.vacuumSum (fun _ => x) = (-12*(lam*x)^2)*P.fourth (fun _ => 1) +
      288*(lam*x)^3*P.triangle (fun _ => 1) := by
  unfold vacuumSum localVacuumSum fourth triangle
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [localVacuumDensity,k]; ring

end Ring

def moment (R : ℝ) (n : ℕ) := ∫ s in Ioc 0 (period R), profile R s ^ n

theorem integrated_line (R lam h t : ℝ) :
    (∫ s in Ioc 0 (period R), line lam h t (profile R s)) =
    (-12*lam^2)*(h*moment R 2) + 288*lam^3*(t*moment R 3) := by
  have hi (a : ℝ) (j : ℕ) : IntegrableOn (fun s => a * profile R s ^ j) (Ioc 0 (period R)) :=
    (continuous_const.mul ((continuous_profile R).pow j)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have he (s) : line lam h t (profile R s) =
      (-12*lam^2*h)*profile R s^2 + (288*lam^3*t)*profile R s^3 := by
    unfold line vacuum
    ring
  simp_rw [he]
  rw [integral_add (hi _ _) (hi _ _),integral_const_mul,integral_const_mul,moment,moment]
  ring

/-- Refinements for one fixed ring count. norm is the common free
normalization. The limits of the two stationary spatial rows are h,t. -/
structure Refinements (R lam h t x : ℝ) (D : Traces) where
  P : ℕ → Ring R lam
  norm : ℕ → ℝ
  frozen : Tendsto (fun j => norm j + (P j).logIntegral (fun _ => x)) atTop (𝓝 (D.logT x))
  physical : Tendsto (fun j => norm j + (P j).logIntegral (profile R)) atTop (𝓝 (Real.log D.loop))
  fourth : Tendsto (fun j => (P j).fourth (fun _ => 1)) atTop (𝓝 (period R*h))
  triangle : Tendsto (fun j => (P j).triangle (fun _ => 1)) atTop (𝓝 (period R*t))
  fourth_loop : Tendsto (fun j => (P j).fourth (profile R)) atTop (𝓝 (h*moment R 2))
  triangle_loop : Tendsto (fun j => (P j).triangle (profile R)) atTop (𝓝 (t*moment R 3))

namespace Refinements

variable {D : Traces} (Q : Refinements R lam h t x D)

def frozenError (j : ℕ) := D.logT x + period R * line lam h t x -
  (Q.norm j + (Q.P j).total (fun _ => x))

def physicalError (j : ℕ) := Real.log D.loop + (∫ s in Ioc 0 (period R), line lam h t (profile R s)) -
  (Q.norm j + (Q.P j).total (profile R))

theorem frozen_zero : Tendsto Q.frozenError atTop (𝓝 0) := by
  have he := Q.frozen.add ((Q.fourth.const_mul (-12*(lam*x)^2)).add
    (Q.triangle.const_mul (288*(lam*x)^3)))
  have hz := he.const_sub (D.logT x + period R * line lam h t x)
  rw [show D.logT x + period R * line lam h t x -
      (D.logT x + (-12*(lam*x)^2*(period R*h) + 288*(lam*x)^3*(period R*t))) = 0 by
      unfold line vacuum; ring] at hz
  refine hz.congr fun i => ?_
  unfold frozenError
  rw [Ring.split,Ring.constant_formula]
  ring

theorem physical_zero : Tendsto Q.physicalError atTop (𝓝 0) := by
  have he := Q.physical.add ((Q.fourth_loop.const_mul (-12*lam^2)).add
    (Q.triangle_loop.const_mul (288*lam^3)))
  have hz := he.const_sub (Real.log D.loop +
    (∫ s in Ioc 0 (period R), line lam h t (profile R s)))
  rw [integrated_line,sub_self] at hz
  refine hz.congr fun i => ?_
  unfold physicalError
  rw [Ring.split,Ring.vacuum_formula,integrated_line]
  ring

end Refinements

/-- Both values are approximated on the same diagonal. Any lower
bound on the grid precision depending on the ring count is allowed. -/
theorem diagonal {D : ℕ → Traces} {h t a : ℕ → ℝ}
    (Q : ∀ i, Refinements R lam (h i) (t i) (a i) (D i)) (lower : ℕ → ℕ) :
    ∃ m : ℕ → ℕ, (∀ i, lower i ≤ m i) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun i => (Q i).frozenError (m i)) atTop (𝓝 0) ∧
      Tendsto (fun i => (Q i).physicalError (m i)) atTop (𝓝 0) := by
  let ε := fun i : ℕ => 1/((i:ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs (i : ℕ) : ∃ j : ℕ, lower i ≤ j ∧ i ≤ j ∧
      dist ((Q i).frozenError j) 0 < ε i ∧ dist ((Q i).physicalError j) 0 < ε i := by
    have hp : 0 < ε i := by unfold ε; positivity
    exact ((eventually_ge_atTop (lower i)).and ((eventually_ge_atTop i).and
      ((Metric.tendsto_nhds.mp (Q i).frozen_zero _ hp).and
       (Metric.tendsto_nhds.mp (Q i).physical_zero _ hp)))).exists
  choose m hm using hs
  refine ⟨m,fun i => (hm i).1,tendsto_atTop_mono (fun i => (hm i).2.1) tendsto_id,?_,?_⟩
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    exact (hε.eventually (gt_mem_nhds hδ)).mono fun i hi => (hm i).2.2.1.trans hi
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    exact (hε.eventually (gt_mem_nhds hδ)).mono fun i hi => (hm i).2.2.2.trans hi

end Ordered.Profile
