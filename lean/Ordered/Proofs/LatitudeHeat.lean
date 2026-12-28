-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatConnected

/-!
# Uniform heat bounds on the physical latitude mesh
The spatial heat
lemma of §6 and its use in the ring chart in §§16 and 17 of the paper.

## Proof of (rh:heat)

* `Latitude.section_energy` below gives the actual longitude and meridian
  edge form of §6. `Latitude.thermal_weight` gives the site volumes in
  terms of the exact cell integral in Thermal. The matrix has zero row
  sums and its application is `Mesh.lap`. Its heat density is the
  exponential applied to the corresponding mass-normalized point source.
  `Latitude.connected` and `Latitude.positive_heat` also prove connectivity
  and strict heat positivity.
* The argument for Sobolev is discrete throughout. Write H for the chord
  of a meridian cell. The identity w_i = H r_i is `Latitude.weight_eq`.
  A bounded primitive for H, up to the weighted area term, is given by
  R sin θ cos θ at the meridian edges. Its two endpoint values vanish.
  `chord_flux`, `summation_by_parts` and `flat_bound` give the needed
  polar estimate. `column_bound` controls the weighted meridian maximum.
  Combining it with `longitude_bound` gives `Latitude.sobolev`.
* Apply this to the square and charge the two edge terms to their
  endpoints by Cauchy-Schwarz. See `edge_square` and `fourth_power`.
  The estimate `Latitude.nash` follows by interpolation. Its constant
  3456 is independent of radius, counts and aspect ratio. `Mesh.Valid.L1L2`
  proves the damped semigroup estimate. Thermal's semigroup theorem
  then gives `Latitude.thermal_spatial` and `Latitude.section_heat`.
  No continuum Sobolev hypothesis is needed.

## Product and chart

* `CircleHeat.periodic` gives all of Thermal's time-kernel inputs on a
  period in [1,4], using the actual shortest distance. `thermal_product`
  uses the two Thermal matrices. `Mesh.Valid.thermal_matrix` and
  `Mesh.Valid.kernel_product` identify those data on the Charts product.
  `Latitude.product_short` works on every period at least one. This is
  the input needed for the long physical ring. `Physical.chart_heat`
  proves a uniform Markov heat bound for the actual smoothed graph.
* `Physical.changed_displacement` bounds the first time moment,
  `quartic_energy` and `quartic_rows` bound the transformed quartic
  energy and the weighted cube rows, including the short heat tail.
* `Physical.partition` uses the coordinate measure with density
  f(t)³ R sin(s/R) on the fundamental box. Time and longitude cells
  are centered and wrap around their cuts. `density_uniform`,
  `cell_span`, `sampled_time`, `coordinate_potential` are unconditional.
  To pass the diameter bound to a quotient metric use `shrinking_image`
  with its path length estimate.

## Continuum dependence

`Physical.coordinate_heat` derives both strong kernel limits from
positive-time operator convergence. `coordinate_rows` derives strong L²
convergence of the untruncated resolvent and L¹ convergence of the
quartic increment row on the same space. These last two statements
require the limiting heat kernel, its half-time law and the operator
estimate `HeatApproximation`. The row theorem also requires joint
measurability of that kernel and the displayed profile convergence
and bounds. The identification of the coordinate box modulo null sets with the
physical manifold and the weak continuum resolvent limit on it
are not part of this file.
-/
@[expose] public section
noncomputable section

namespace Ordered.Charts

open Real Ordered.Thermal

namespace Latitude

variable {R : ℝ} {n m : ℕ} [NeZero m]

/-- Thermal's volume convention at an angular site. -/
def volumeAt (R : ℝ) (x : Sites n m) := longitude m * latitudeCellWeight R n x.1

/-- Section 6 in zero-based indexing. Only the n−1 interior meridian
faces appear. The longitude forward difference is divided by δ. -/
def sectionForm (R : ℝ) (x : Sites n m → ℝ) :=
  ∑ j : ZMod m, longitude m *
    ((∑ i : Fin n, latitudeCellWeight R n i / radius R i ^ 2 *
      ((x (i,j+1) - x (i,j)) / longitude m)^2) +
     ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < n),
       rim R n (i.val+1) / width R n * (x (finRotate n i,j) - x (i,j))^2)

theorem section_energy (hR : 0 < R) (hn : 2 ≤ n) (x : Sites n m → ℝ) :
    (sphere R n m).energy x = sectionForm R x := by
  have hw (i : Fin n) : latitudeCellWeight R n i = weight R i := weight_integral hR i
  rw [energy_eq R hn, add_comm, sectionForm]
  simp only [edgeEnergy, Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change weight R i / (longitude m * radius R i ^ 2) * (x (i,j) - x (i,j+1)) ^ 2 = _
    rw [hw, sub_sq_comm]
    have hm := longitude_pos m
    have hr := radius_pos hR hn i
    field_simp
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    change longitude m * (rim R n (i.val+1) / width R n) *
      (x (i,j) - x (finRotate n i,j)) ^ 2 = _
    split
    · rw [sub_sq_comm, mul_assoc]
    · rename_i h
      rw [show i.val+1=n by omega, rim_pole R hn]
      ring

theorem thermal_nash (hR : 1 ≤ R) (hn : 2 ≤ n) (x : Sites n m → ℝ) :
    wL2Sq (volumeAt R) x ^ 2 ≤ 3456 * wL1 (volumeAt R) x ^ 2 *
      (sectionForm R x + wL2Sq (volumeAt R) x) := by
  have hp := zero_lt_one.trans_le hR
  have hw : (sphere R n m).w = volumeAt R := funext (thermal_weight hp)
  rw [← hw, ← section_energy hp hn x]
  exact nash hR hn m x

theorem matrix_energy (hR : 0 < R) (hn : 2 ≤ n) (x : Sites n m → ℝ) :
    wInner (volumeAt R) x (matAct (sphere R n m).matrix x) = sectionForm R x := by
  have hw : (sphere R n m).w = volumeAt R := funext (thermal_weight hR)
  rw [← hw, ← section_energy hR hn x, funext ((sphere R n m).matrix_action x)]
  exact (sphere_valid hR n m).lap_pair x x

omit [NeZero m] in
/-- Uniform heat statement at precisely the radii and mesh counts in §6. -/
theorem section_heat (hR : 1 ≤ R) (hn : 2 ≤ n) (hm : 3 ≤ m) :
    letI : NeZero m := ⟨by omega⟩
    let p := (sphere R n m).kernel
    SpatialGraphHeat (volumeAt R) (sphere R n m).matrix p (exp 1 * 3456) ∧
    ∀ t > 0, ∀ x y, 0 < p t x y ∧ p t x y ≤ exp 1 * 3456 * (1 + t⁻¹) := by
  let _ : NeZero m := ⟨by omega⟩
  intro p
  exact ⟨thermal_spatial hR hn m, fun t ht x y =>
    ⟨positive_heat (zero_lt_one.trans_le hR) hn ht x y, (heat hR hn m ht x y).2⟩⟩

end Latitude

namespace Latitude

variable {R : ℝ} {n m : ℕ} [NeZero m]

/-- The signed version of the discrete BV inequality used in the proof. -/
theorem sobolev_real (hR : 1 ≤ R) (hn : 2 ≤ n) (x : Sites n m → ℝ) :
    (sphere R n m).L2sq x ≤ 48 * ((sphere R n m).L1 x + merTV R x + lonTV R x)^2 := by
  let y := fun i => |x i|
  have hp := zero_lt_one.trans_le hR
  have hm : merTV R y ≤ merTV R x := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => ?_) (longitude_pos m).le
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le ..) (rim_nonneg hp i).2
  have hl : lonTV R y ≤ lonTV R x := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => ?_) (chord_pos hp hn).le
    exact abs_abs_sub_abs_le ..
  have he : (sphere R n m).L2sq y = (sphere R n m).L2sq x := by
    simp only [Mesh.L2sq, y, sq_abs]
  rw [← he]
  refine (sobolev hR hn (u := y) (fun _ => abs_nonneg _)).trans ?_
  have ha : 0 ≤ (sphere R n m).mass y :=
    (sphere_valid hp n m).mass_nn fun _ => abs_nonneg _
  have hb := merTV_nonneg hp y
  have hc := lonTV_nonneg hp hn y
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl hm) hl) 2) (by norm_num)

end Latitude

namespace Physical

/-- The actual physical triangular profile on both arcs. The only inputs
beyond the counts and geometry are those of the ambient heat operators. -/
theorem physical_rows (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
    {n m N : ℕ → ℕ} [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)]
    (hn : ∀ r, 2 ≤ n r) (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    (H : ℝ → Heat.Kernel Coordinates)
    (hsemi : ∀ s > 0, ((H s).mix (H s) (P.coordMeasure (P.smoothFactor ℓ hℓ hT))).val =
      (H (s+s)).val)
    (hop : P.HeatApproximation hℓ hT n m N H)
    (hm : Measurable (fun p : (Coordinates × Coordinates) × ℝ => (H p.2).val p.1)) :
    let F := P.smoothFactor ℓ hℓ hT
    let μ := P.coordMeasure F
    let R := fun r => P.ringModel F (n r) (m r) (N r)
    let Q := fun r => P.partition hℓ hT (n r) (m r) (N r)
    let k := fun x => P.k (P.profile (P.clock x)) (F.f (P.clock x))
    let C := Heat.resolventCut (fun s => (H s).val) 0
    Strong (μ.prod μ) 2 (Cells.kernel Q fun r => (R r).C) C ∧
    Strong μ 1 (fun r x =>
      (R r).deltaRow P (fun i => P.profile (P.instant i.1)) ((Q r).site x))
      (fun x => ∫ y, (k x - k y) * C (x,y)^3 ∂μ) := by
  have hc : Continuous P.profile := by unfold profile; fun_prop
  exact P.coordinate_rows hℓ hT hn hN H hsemi hop hm
    (u := fun _ => P.profile) (a := P.profile) hc.continuousOn
    (Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
      Filter.Eventually.of_forall fun _ _ _ => by simpa using he) (B := 5) (L := 5)
    (by norm_num) (by norm_num) (fun _ => P.physical_bounds)

end Physical

end Ordered.Charts
