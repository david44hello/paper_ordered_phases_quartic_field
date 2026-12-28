-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesIndependence
public import Ordered.Proofs.RingModesSites

/-!
# Closing the finite inputs of the two-period comparison
Every finite spectral
quantity comes from the latitude operator. Spin comparisons and Gaussian
hypercontractivity are kept separate.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Finset Thermal MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Continuum input to the fixed-ring theorem. -/
structure CircleData {T ι E : Type} [MeasurableSpace T] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Rings T ι E) (M : Meridian E) (ν : Measure T) (P : ℝ) where
  Y : Interaction
  sites : ℕ → GaussianSites T Y
  data : ∀ l, G.OnCircle M P l (sites l)
  action : ∀ l, Y.cut l =ᵐ[Y.μ] (sites l).action ν
  increments : ∀ n : ℕ, 1 ≤ n → ∀ m, n ≤ m → (sites m).IncrementIndependent (sites n)
  value : Y.V =ᵐ[Y.μ] Y.cutoffValue

namespace Model

variable {n : ℕ} {R b : ℝ} (P : Model n R b) (g : ℕ → Grid b R)

/-- Use the actual N and 2N samples, including their prescribed angular
projections and the original Lebesgue-coordinate Z normalization. -/
def firstSeries (i : ℕ) : Interaction :=
  let _ : NeZero (g i).N := ⟨(g i).hN.ne'⟩
  P.interaction (g i) (g i).N

def secondSeries (i : ℕ) : Interaction :=
  let _ : NeZero (2*(g i).N) := ⟨(Nat.mul_pos (by decide) (g i).hN).ne'⟩
  P.interaction (g i) (2*(g i).N)

variable (Y : CircleData P.data P.M P.labels b)
    (Y' : CircleData P.data.double P.M P.labels (2*b))

def firstW (hn : ∀ i, 2 ≤ (g i).N) :
    P.data.Realizes P.M P.labels g b (P.firstSeries g) Y.Y where
  grid l i :=
    let _ : NeZero (g i).N := ⟨(g i).hN.ne'⟩
    P.sites (g i) (g i).N 1 l
  limit := Y.sites
  grid_data l i := by
    let _ : NeZero (g i).N := ⟨(g i).hN.ne'⟩
    exact P.first_grid (g i) (hn i) (g i).period l
  limit_data := Y.data
  grid_action l i := by
    let _ : NeZero (g i).N := ⟨(g i).hN.ne'⟩
    exact ae_of_all _ fun x => (P.grid_action (g i) one_pos
      ((g i).period.trans (one_mul b).symm) l x).symm
  limit_action := Y.action

theorem double_steps (g : Grid b R) : ((2*g.N : ℕ) : ℝ) * g.e = 2*b := by
  push_cast
  rw [mul_assoc,g.period]

def secondW (hn : ∀ i, 2 ≤ (g i).N) :
    P.data.double.Realizes P.M P.labels g (2*b) (P.secondSeries g) Y'.Y where
  grid l i :=
    let _ : NeZero (2*(g i).N) := ⟨(Nat.mul_pos (by decide) (g i).hN).ne'⟩
    P.sites (g i) (2*(g i).N) 2 l
  limit := Y'.sites
  grid_data l i := by
    let _ : NeZero (2*(g i).N) := ⟨(Nat.mul_pos (by decide) (g i).hN).ne'⟩
    exact P.second_grid (g i) (by have := hn i; omega) (double_steps _) l
  limit_data := Y'.data
  grid_action l i := by
    let _ : NeZero (2*(g i).N) := ⟨(Nat.mul_pos (by decide) (g i).hN).ne'⟩
    exact ae_of_all _ fun x => (P.grid_action (g i) two_pos (double_steps _) l x).symm
  limit_action := Y'.action

end Model

end Ordered.RingModes
