-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeCube
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Identification of the cube sums with angular quadratures

Fourier coefficients below include their normalization. Cubing is
ordinary multiplication, with no conjugation. The cyclic average keeps
all triples of total frequency divisible by the grid size. The circle
average keeps just those of total frequency zero.
-/

open MeasureTheory

namespace Cube

def synth (s : Finset ℤ) (a : ℤ → ℝ) (z : ℂ) := ∑ k ∈ s, (a k : ℂ) * z ^ k

def term (a : ℤ → ℝ) (r : Triple) := a r.1 * a r.2.1 * a r.2.2

theorem synth_cube (s : Finset ℤ) (a : ℤ → ℝ) {z : ℂ} (hz : z ≠ 0) :
    synth s a z ^ 3 = ∑ r ∈ s ×ˢ s ×ˢ s, (term a r : ℂ) * z ^ total r := by
  unfold synth
  rw [pow_succ', sq, sum_product]
  simp_rw [sum_mul, mul_sum, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [term, total, Complex.ofReal_mul, zpow_add₀ hz]
  ring

private theorem cyclic_sum {m : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z m) (k : ℤ) :
    ∑ j ∈ range m, (z ^ j) ^ k = if (m : ℤ) ∣ k then (m : ℂ) else 0 := by
  have he (j : ℕ) : (z ^ j) ^ k = (z ^ k) ^ j := by
    rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]
  simp_rw [he]
  split
  next h => simp [(hz.zpow_eq_one_iff_dvd k).mpr h]
  next h =>
    have h₁ : (z ^ k) ^ m = 1 := by
      rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast, hz.pow_eq_one, one_zpow]
    rw [geom_sum_eq (mt (hz.zpow_eq_one_iff_dvd k).mp h), h₁, sub_self, zero_div]

theorem cyclic_cube {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : IsPrimitiveRoot z m)
    (a : ℤ → ℝ) :
    (∑ j ∈ range m, synth (basic m) a (z ^ j) ^ 3) / (m : ℂ) =
      ((∑ r ∈ modes m, term a r : ℝ) : ℂ) := by
  have h₀ := hz.ne_zero hm.ne'
  simp_rw [synth_cube _ _ (pow_ne_zero _ h₀)]
  rw [sum_comm, sum_div, modes, Complex.ofReal_sum, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_sum, cyclic_sum hz]
  split <;> simp [hm.ne']

theorem circle_sum (k : ℤ) :
    (∫ θ : ℝ in 0..2*π, Complex.exp (θ * Complex.I) ^ k) =
      if k = 0 then ((2*π : ℝ) : ℂ) else 0 := by
  split
  next h => simp [h]
  next h =>
    have he (θ : ℝ) : Complex.exp (θ * Complex.I) ^ k =
        Complex.exp ((k * Complex.I) * θ) := by
      rw [← Complex.exp_intCast_mul]
      congr 1
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero)]
    push_cast
    rw [show (k : ℂ) * Complex.I * (2 * π) = k * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
    simp

def zeroModes (s : Finset ℤ) := (s ×ˢ s ×ˢ s).filter (fun r => total r = 0)

theorem circle_cube (s : Finset ℤ) (a : ℤ → ℝ) :
    (∫ θ : ℝ in 0..2*π, synth s a (Complex.exp (θ * Complex.I)) ^ 3) /
      ((2 * π : ℝ) : ℂ) = ((∑ r ∈ zeroModes s, term a r : ℝ) : ℂ) := by
  simp_rw [synth_cube _ _ (Complex.exp_ne_zero _)]
  rw [intervalIntegral.integral_finsetSum, sum_div, zeroModes, Complex.ofReal_sum, sum_filter]
  · refine sum_congr rfl fun r _ => ?_
    rw [intervalIntegral.integral_const_mul, circle_sum]
    split <;> simp [pi_ne_zero]
  · intro r _
    apply Continuous.intervalIntegrable
    simp_rw [← Complex.exp_intCast_mul]
    fun_prop

variable {b R : ℝ}

/-- The actual angular samples at the mth roots of unity. -/
def gridAverage (m : ℕ) (a : ℤ → ℝ) :=
  ((∑ j ∈ range m, synth (basic m) a (Complex.exp (2 * π * Complex.I / m) ^ j) ^ 3) /
    (m : ℂ)).re

/-- Truncated angular average on the continuum circle. -/
def circleAverage (s : Finset ℤ) (a : ℤ → ℝ) :=
  ((∫ θ : ℝ in 0..2*π, synth s a (Complex.exp (θ * Complex.I)) ^ 3) /
    ((2 * π : ℝ) : ℂ)).re

theorem gridAverage_eq {m : ℕ} (hm : 0 < m) (a : ℤ → ℝ) :
    gridAverage m a = ∑ r ∈ modes m, term a r := by
  rw [gridAverage, cyclic_cube hm (Complex.isPrimitiveRoot_exp m hm.ne'), Complex.ofReal_re]

theorem circleAverage_eq (s : Finset ℤ) (a : ℤ → ℝ) :
    circleAverage s a = ∑ r ∈ zeroModes s, term a r := by
  rw [circleAverage, circle_cube, Complex.ofReal_re]

theorem gridCube_average (g : Grid b R) (K : ℤ → ℝ → ℝ) {H s : ℝ}
    (hs : 0 < s) (h : Envelope (samples g K) H s) :
    gridCube g K = ∑' j : ℤ, g.e * gridAverage g.m (fun k => K k (j*g.e)) := by
  let f (t : ℝ) := gridAverage g.m (fun k => K k t)
  have he : (fun t => f (cell g.e t)) =
      (fun t => ∑ r ∈ modes g.m, product (samples g K) r t) := by
    funext t
    rw [show f (cell g.e t) = _ from gridAverage_eq g.hm _]
    refine sum_congr rfl fun r hr => ?_
    simp only [modes, mem_filter, mem_product] at hr
    simp [term, product, samples, hr.1.1, hr.1.2.1, hr.1.2.2]
  have hi (r : Triple) (_ : r ∈ modes g.m) : Integrable (product (samples g K) r) := by
    have hm := samples_measurable g K
    exact (bound_integrable H hs r).mono' (by unfold product; fun_prop)
      (Eventually.of_forall (h.product_bound r))
  have hi' : Integrable (fun t => f (cell g.e t)) := by
    rw [he]
    exact integrable_finsetSum _ hi
  refine Eq.trans ?_ (cell_integral g.he f hi')
  rw [he, integral_finsetSum _ hi, gridCube_eq g K hs h, cube,
    tsum_eq_sum (f := mode (fun r => r ∈ modes g.m) (samples g K)) (s := modes g.m)
      (fun r hr => ite_eq_right hr)]
  exact sum_congr rfl fun r hr => ite_eq_left hr

theorem circle_truncation {K : ℤ → ℝ → ℝ} {H s : ℝ} (hs : 0 < s)
    (h : Envelope K H s) (hm : ∀ k, Measurable (K k)) (u : Finset ℤ) :
    (∫ t, circleAverage u (fun k => K k t)) = cube (fun r => r ∈ zeroModes u) K := by
  have hi (r : Triple) (_ : r ∈ zeroModes u) : Integrable (product K r) :=
    (bound_integrable H hs r).mono' (by unfold product; fun_prop)
      (Eventually.of_forall (h.product_bound r))
  simp_rw [circleAverage_eq]
  change (∫ t, ∑ r ∈ zeroModes u, product K r t) = _
  rw [integral_finsetSum _ hi, cube, tsum_eq_sum (f := mode (fun r => r ∈ zeroModes u) K)
    (s := zeroModes u) (fun r hr => ite_eq_right hr)]
  exact sum_congr rfl fun r hr => (ite_eq_left hr).symm

theorem circle_limit {K : ℤ → ℝ → ℝ} {H s : ℝ} (hs : 0 < s)
    (h : Envelope K H s) (hm : ∀ k, Measurable (K k)) :
    Tendsto (fun n : ℕ => ∫ t, circleAverage (basic (2*n+1)) (fun k => K k t)) atTop
      (𝓝 (cube (fun r => total r = 0) K)) := by
  simp_rw [circle_truncation hs h hm]
  have hn : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  refine tendsto_cube (K := fun _ => K)
    (mark := fun n r => r ∈ zeroModes (basic (2*n+1))) hs (fun _ => h) (fun _ => hm)
    (fun _ _ => tendsto_const_nhds) ?_
  intro r
  filter_upwards [eventually_basic hn r.1, eventually_basic hn r.2.1,
    eventually_basic hn r.2.2] with n h₁ h₂ h₃
  simp [zeroModes, h₁, h₂, h₃]

end Cube

namespace Meridian

open Ordered.Longitude.Cube Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Meridian E) {b R : ℝ} {ι : Type*} [Fintype ι]

theorem gridJ_quadrature (g : Grid b R) (x : ι → E) (w L : ι → ℝ) (i : ι) :
    M.gridJ g x w L i = 2 * π * ∑ j, w j * L j *
      ∑' p : ℤ, g.e * gridAverage g.m (fun k => M.gridLine g k (p*g.e) (x i) (x j)) := by
  have hs := M.decay_pos g.R_pos
  unfold gridJ
  congr 1
  refine sum_congr rfl fun j _ => congrArg (fun z => w j * L j * z) ?_
  exact gridCube_average g _ hs (cell_envelope g hs
    (H := (finrank ℝ E : ℝ) * ‖x i‖ * ‖x j‖ / (2 * M.decay R)) (by positivity)
    (fun _ hk t => M.sharp_line_bound g hk t _ _))

theorem contLine_measurable (x y : E) (k : ℤ) :
    Measurable (fun t => M.contLine k t x y) := by
  unfold contLine entry profile
  fun_prop

/-- Identification with the Fourier-truncated continuum angular integral.
The refining sequence supplies a decay constant through the aspect bound. -/
theorem contJ_quadrature {g : ℕ → Grid b R} (hm : Tendsto (fun n => (g n).m) atTop atTop)
    (x : ι → E) (w L : ι → ℝ) (i : ι) :
    Tendsto (fun n : ℕ => 2 * π * ∑ j, w j * L j *
      ∫ t, circleAverage (basic (2*n+1)) (fun k => M.contLine k t (x i) (x j))) atTop
      (𝓝 (M.contJ x w L i)) := by
  have hs := M.decay_pos (g 0).R_pos
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_)
  refine circle_limit hs (K := fun k t => M.contLine k t (x i) (x j))
    (H := (finrank ℝ E : ℝ) * ‖x i‖ * ‖x j‖ / (2 * M.decay R)) ?_ (M.contLine_measurable _ _)
  intro k t
  exact le_of_tendsto (M.tendsto_line hm k (tendsto_const_nhds (x := t)) (x i) (x j)).norm
    ((eventually_basic hm k).mono fun n hn => M.sharp_line_bound (g n) hn t _ _)

end Meridian

end Ordered.Longitude
