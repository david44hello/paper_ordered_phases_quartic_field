-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatLaplace
public import Aesop.Main

/-!
# Strong convergence of the mass-one resolvents on the common space
The hypotheses are a
uniform heat bound, positive-time kernel convergence and a lower bound on
the cell densities. In particular no resolvent limit is needed as input.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Topology Ordered.Thermal
open scoped ENNReal

namespace Ordered.Charts

namespace Cells

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {ι : Type*} [Fintype ι] {G : Mesh ι} (Q : Cells μ G)

theorem measurable_time (p : ℝ → ι → ι → ℝ) (hp : ∀ i j, Continuous (fun t => p t i j)) :
    Measurable (fun z : (X × X) × ℝ => p z.2 (Q.site z.1.1) (Q.site z.1.2)) := by
  classical
  let S := fun i j => {z : (X × X) × ℝ | Q.site z.1.1 = i ∧ Q.site z.1.2 = j}
  have hS (i j : ι) : MeasurableSet (S i j) :=
    ((Q.measurable i).preimage measurable_fst.fst).inter
      ((Q.measurable j).preimage measurable_fst.snd)
  have he : (fun z : (X × X) × ℝ => p z.2 (Q.site z.1.1) (Q.site z.1.2)) =
      (fun z => ∑ i, ∑ j, (S i j).indicator (fun w => p w.2 i j) z) := by
    funext z
    simp [S, Set.indicator, ite_and]
  rw [he]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    ((hp i j).measurable.comp measurable_snd).indicator (hS i j)

variable [IsFiniteMeasure μ]

theorem pair_mem (F : ι → ι → ℝ) (p : ℝ≥0∞) :
    MemLp (fun x : X × X => F (Q.site x.1) (Q.site x.2)) p (μ.prod μ) := by
  apply MemLp.of_bound (Q.measurable_pair F).aestronglyMeasurable
    (∑ i, ∑ j, ‖F i j‖)
  filter_upwards with x
  exact (Finset.single_le_sum (f := fun j => ‖F (Q.site x.1) j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ _)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖F i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ _))

/-- Convert uniform bounds on graph rows to a product integral bound. -/
theorem integral_bound {D B : ℝ} (hD : 0 ≤ D) (hd : ∀ i, 1 ≤ D * Q.density i)
    (F : ι → ι → ℝ) (hF : ∀ i j, 0 ≤ F i j)
    (h : ∀ i, ∑ j, G.w j * F i j ≤ B) :
    (∫ x : X × X, F (Q.site x.1) (Q.site x.2) ∂μ.prod μ) ≤ μ.real univ * (D*B) := by
  have hp := memLp_one_iff_integrable.mp (Q.pair_mem F 1)
  rw [integral_prod _ hp]
  have h0 : μ.real univ * (D*B) = ∫ _x : X, D*B ∂μ := by rw [integral_const, smul_eq_mul]
  rw [h0]
  apply integral_mono hp.integral_prod_left (integrable_const _)
  intro x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h (Q.site x)) hD)
  rw [← Q.sum_eq (F (Q.site x)), ← integral_const_mul]
  have hi := Q.integrable_step (fun j => Q.density j * F (Q.site x) j)
  apply integral_mono (Q.integrable_step (F (Q.site x))) (hi.const_mul D)
  intro y
  dsimp only
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (hF _ _) (hd _)

variable [DecidableEq ι] {A D : ℝ}

theorem heat_mass (hp : MarkovHeatSemigroup G.w G.matrix G.kernel A)
    (hD : 0 ≤ D) (hd : ∀ i, 1 ≤ D * Q.density i) {t : ℝ} (ht : 0 < t) :
    (∫ x : X × X, ‖G.kernel t (Q.site x.1) (Q.site x.2)‖ ∂μ.prod μ) ≤ μ.real univ * (D*1) := by
  simp only [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg t ht.le _ _)]
  exact Q.integral_bound hD hd (G.kernel t) (hp.nonneg t ht.le)
    (fun i => (hp.markov t ht.le i).le)

theorem cut_mass (hp : MarkovHeatSemigroup G.w G.matrix G.kernel A)
    (hD : 0 ≤ D) (hd : ∀ i, 1 ≤ D * Q.density i) {η : ℝ} (hη : 0 ≤ η) :
    (∫ x : X × X, ‖G.cut η (Q.site x.1) (Q.site x.2)‖ ^ ((8:ℝ)/3) ∂μ.prod μ) ≤
      μ.real univ * (D * (24 * (3*A)^((5:ℝ)/3))) := by
  simp only [Real.norm_eq_abs, abs_of_nonneg (Mesh.cut_nonneg hp hη _ _)]
  refine Q.integral_bound hD hd (fun i j => G.cut η i j ^ ((8:ℝ)/3))
    (fun i j => Real.rpow_nonneg (Mesh.cut_nonneg hp hη i j) _) ?_
  intro i
  refine le_trans ?_ (freeResolvent_row_L8_3 hp (v := 1) le_rfl i)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Mesh.cut_nonneg hp hη i j) (Mesh.cut_le hp hη i j)
      (by norm_num)) (hp.hω j).le

/-- The right side is uniform also at cutoff zero. -/
theorem cut_norm (hp : MarkovHeatSemigroup G.w G.matrix G.kernel A)
    (hD : 0 ≤ D) (hd : ∀ i, 1 ≤ D * Q.density i) {η : ℝ} (hη : 0 ≤ η) :
    eLpNorm (fun x : X × X => G.cut η (Q.site x.1) (Q.site x.2))
      (ENNReal.ofReal ((8:ℝ)/3)) (μ.prod μ) ≤
    ENNReal.ofReal ((μ.real univ * (D * (24 * (3*A)^((5:ℝ)/3)))) ^ ((8:ℝ)/3)⁻¹) := by
  rw [(Q.pair_mem (G.cut η) _).eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness),
    ENNReal.toReal_ofReal (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity))
    (Q.cut_mass hp hD hd hη) (by positivity)

end Cells

namespace Cells

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
  {G : ∀ n, Mesh (I n)} (Q : ∀ n, Cells μ (G n))
  {A D : ℝ} {P : ℝ → X × X → ℝ}

/-- Strong L² convergence of the actual resolvents, including the
untruncated case η=0, from positive-time strong heat convergence. -/
theorem cut_limit (hp : ∀ n, MarkovHeatSemigroup (G n).w (G n).matrix (G n).kernel A)
    (hD : 0 ≤ D) (hd : ∀ n i, 1 ≤ D * (Q n).density i)
    (hm : Measurable (fun x : (X × X) × ℝ => P x.2 x.1))
    (hs : ∀ t > 0, Strong (μ.prod μ) 2 (kernel Q fun n => (G n).kernel t) (P t))
    {η : ℝ} (hη : 0 ≤ η) :
    Strong (μ.prod μ) 2 (kernel Q fun n => (G n).cut η) (Heat.resolventCut P η) := by
  have hl := Heat.laplace_L1 (μ := μ.prod μ)
    (fun n t x => (G n).kernel t ((Q n).site x.1) ((Q n).site x.2)) P
    (fun n => (Q n).measurable_time _ (hp n).continuous_p) hm hs
    (fun n t ht => (Q n).heat_mass (hp n) hD (hd n) ht) hη
  have hb := fun n => (Q n).cut_norm (hp n) hD (hd n) hη
  apply Strong.two_of_higher (hl.conv one_ne_zero) _ _ ENNReal.ofReal_ne_top hb
  · rw [← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal; norm_num
  · rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num

theorem inverse_limit (hv : ∀ n, (G n).Valid)
    (hp : ∀ n, MarkovHeatSemigroup (G n).w (G n).matrix (G n).kernel A)
    (hD : 0 ≤ D) (hd : ∀ n i, 1 ≤ D * (Q n).density i)
    (hm : Measurable (fun x : (X × X) × ℝ => P x.2 x.1))
    (hs : ∀ t > 0, Strong (μ.prod μ) 2 (kernel Q fun n => (G n).kernel t) (P t)) :
    Strong (μ.prod μ) 2 (kernel Q fun n => (hv n).C) (Heat.resolventCut P 0) := by
  have he : (fun n => (hv n).C) = fun n => (G n).cut 0 :=
    funext fun n => ((hv n).free_eq (hp n)).symm
  rw [he]
  exact cut_limit Q hp hD hd hm hs le_rfl

end Cells

end Ordered.Charts
