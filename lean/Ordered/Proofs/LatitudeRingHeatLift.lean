-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatApplication

/-! Operators of a finite graph on the common L² space. The isometric cell embedding, its adjoint, and the lifts of the heat flow and the resolvent. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal RealInnerProductSpace
namespace Ordered.Charts.RingHeat

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {ι : Type*} [Fintype ι] {G : Mesh ι} (Q : Cells μ G)

abbrev Space (μ : Measure X) := Lp ℝ 2 μ

omit [IsFiniteMeasure μ] in
theorem step_meas (u : ι → ℝ) : Measurable (fun z => √(Q.density (Q.site z)) * u (Q.site z)) :=
  Q.step (fun i => √(Q.density i) * u i)

theorem step_mem (u : ι → ℝ) :
    MemLp (fun z => √(Q.density (Q.site z)) * u (Q.site z)) 2 μ :=
  MemLp.of_bound (step_meas Q u).aestronglyMeasurable (∑ i, ‖√(Q.density i) * u i‖)
    (ae_of_all _ fun z => Finset.single_le_sum
      (f := fun i => ‖√(Q.density i) * u i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ (Q.site z)))

def lift : (ι → ℝ) →ₗ[ℝ] Space μ where
  toFun u := (step_mem Q u).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    congr 1
    funext z
    simp [mul_add]
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    congr 1
    funext z
    simp [mul_left_comm]

theorem lift_ae (u : ι → ℝ) :
    ⇑(lift Q u) =ᵐ[μ] fun z => √(Q.density (Q.site z)) * u (Q.site z) :=
  (step_mem Q u).coeFn_toLp

theorem lift_inner (h : G.Valid) (u v : ι → ℝ) : ⟪lift Q u, lift Q v⟫ = G.pair u v := by
  rw [MeasureTheory.L2.inner_def]
  have he : (∫ z, ⟪(lift Q u) z, (lift Q v) z⟫ ∂μ) =
      ∫ z, Q.density (Q.site z) * (u (Q.site z) * v (Q.site z)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [lift_ae Q u, lift_ae Q v] with z hu hv
    rw [hu, hv, Real.inner_apply, mul_mul_mul_comm, mul_self_sqrt (Q.density_pos h _).le]
  rw [he, Q.sum_eq (fun i => u i * v i)]
  simp only [Mesh.pair, mul_assoc]

theorem lift_norm (h : G.Valid) (u : ι → ℝ) : ‖lift Q u‖ ^ 2 = G.L2sq u := by
  rw [← real_inner_self_eq_norm_sq, lift_inner Q h]
  simp only [Mesh.pair, Mesh.L2sq, Mesh.mass, sq, mul_assoc]

def up : (ι → ℝ) →L[ℝ] Space μ := LinearMap.toContinuousLinearMap (lift Q)

theorem up_apply (u : ι → ℝ) : up Q u = lift Q u := rfl

/-- The adjoint for the graph volume. -/
def down : Space μ →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => innerSL ℝ (lift Q (G.delta i))

theorem down_apply (x : Space μ) (i : ι) : down Q x i = ⟪lift Q (G.delta i), x⟫ := rfl

omit [IsFiniteMeasure μ] in
theorem expand (h : G.Valid) (u : ι → ℝ) : u = ∑ i, (G.w i * u i) • G.delta i := by
  classical
  funext j
  have := (h.pos j).ne'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Mesh.delta]
  rw [Finset.sum_eq_single j]
  · simp; field_simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem up_down (h : G.Valid) (u : ι → ℝ) (x : Space μ) :
    ⟪up Q u, x⟫ = G.pair u (down Q x) := by
  conv_lhs => rw [expand h u]
  rw [map_sum, sum_inner]
  unfold Mesh.pair
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, real_inner_smul_left]
  rfl

theorem down_up (h : G.Valid) (u : ι → ℝ) : down Q (up Q u) = u := by
  funext i
  rw [down_apply, up_apply, lift_inner Q h, G.pair_comm, h.delta_pair]

theorem up_norm (h : G.Valid) (u : ι → ℝ) : ‖up Q u‖ ^ 2 = G.L2sq u := lift_norm Q h u

theorem down_norm (h : G.Valid) (x : Space μ) : ‖up Q (down Q x)‖ ≤ ‖x‖ := by
  have h1 : ‖up Q (down Q x)‖ ^ 2 ≤ ‖up Q (down Q x)‖ * ‖x‖ := by
    calc _ = ⟪up Q (down Q x), x⟫ := by
          rw [up_down Q h, ← real_inner_self_eq_norm_sq, up_down Q h, down_up Q h]
      _ ≤ _ := real_inner_le_norm _ _
  rcases (norm_nonneg (up Q (down Q x))).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · rw [sq] at h1
    exact le_of_mul_le_mul_left h1 h0

theorem down_sq (h : G.Valid) (x : Space μ) : G.L2sq (down Q x) ≤ ‖x‖ ^ 2 := by
  rw [← up_norm Q h]
  exact pow_le_pow_left₀ (norm_nonneg _) (down_norm Q h x) 2

def conj (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) : Space μ →L[ℝ] Space μ := (up Q).comp (A.comp (down Q))

theorem conj_apply (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (x : Space μ) :
    conj Q A x = up Q (A (down Q x)) := rfl

theorem conj_comp (h : G.Valid) (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (x : Space μ) :
    conj Q A (conj Q B x) = conj Q (A.comp B) x := by
  simp only [conj_apply, down_up Q h, ContinuousLinearMap.comp_apply]

theorem conj_norm (h : G.Valid) (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ u, G.L2sq (A u) ≤ c ^ 2 * G.L2sq u) : ‖conj Q A‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [conj_apply, up_norm Q h, mul_pow]
  exact (hA _).trans (mul_le_mul_of_nonneg_left (down_sq Q h x) (sq_nonneg _))

theorem conj_symm (h : G.Valid) (A : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (hA : ∀ u v, G.pair (A u) v = G.pair u (A v)) (x y : Space μ) :
    ⟪conj Q A x, y⟫ = ⟪x, conj Q A y⟫ := by
  rw [conj_apply, up_down Q h, hA, real_inner_comm, conj_apply, up_down Q h, G.pair_comm]

/-- The heat operator on the common space. -/
def heatOp (t : ℝ) := conj Q (G.flow t)

/-- The mass-one resolvent on the common space. -/
def solveOp (h : G.Valid) := conj Q (LinearMap.toContinuousLinearMap h.iso.symm.toLinearMap)

theorem solveOp_apply (h : G.Valid) (x : Space μ) :
    solveOp Q h x = up Q (h.iso.symm (down Q x)) := rfl

theorem down_integral (x : Space μ) (j : ι) :
    down Q x j = ∫ z, √(Q.density (Q.site z)) * G.delta j (Q.site z) * x z ∂μ := by
  rw [down_apply, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lift_ae Q (G.delta j)] with z hz
  rw [hz, Real.inner_apply]

theorem heat_represents (h : G.Valid) (t : ℝ) : (Q.embedded t).Represents (heatOp Q t) := by
  intro v hv
  refine (lift_ae Q _).trans (ae_of_all _ fun x => ?_)
  classical
  dsimp only
  have hz : (∫ z, (Q.embedded t).val (x, z) * v z ∂μ) =
      ∫ z, ∑ j, √(Q.density (Q.site x)) * (G.w j * G.kernel t (Q.site x) j) *
        (√(Q.density (Q.site z)) * G.delta j (Q.site z) * (hv.toLp v) z) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with z hz
    rw [hz, Finset.sum_eq_single (Q.site z)]
    · have := (h.pos (Q.site z)).ne'
      simp only [Cells.embedded, Cells.siteKernel, Mesh.delta, ite_true]
      field_simp
    · intro j _ hj
      simp [Mesh.delta, Ne.symm hj]
    · simp
  have hi (j : ι) : Integrable (fun z => √(Q.density (Q.site z)) * G.delta j (Q.site z) *
      (hv.toLp v) z) μ :=
    memLp_one_iff_integrable.mp ((step_mem Q (G.delta j)).mul' (Lp.memLp (hv.toLp v)))
  rw [hz, integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
  simp only [integral_const_mul, ← down_integral]
  have hk := (h.kernel_action t (down Q (hv.toLp v)) (Q.site x)).symm
  change √(Q.density (Q.site x)) * (G.flow t (down Q (hv.toLp v)) (Q.site x)) = _
  rw [hk]
  unfold Thermal.kAct
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end Ordered.Charts.RingHeat
end
