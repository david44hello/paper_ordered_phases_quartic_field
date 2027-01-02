-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsRefinement

/-! §22. Strong continuity on the ordinary free line follows from the
diagonal Fock multipliers. In particular one may check regularity of the
interaction on the single Gaussian slice. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings LineOperator

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}

section Continuity

def evolution (P : Rings E) (t : ℝ) := P.free (abs_nonneg t)

theorem evolution_zero (P : Rings E) (v : Space E) : (evolution P 0).second v = v := by
  apply MeridianDensity.Symbol.ext
  intro m w
  rw [MeridianDensity.Symbol.second_apply]
  simp [MeridianDensity.Symbol.multiplier,evolution,free_value]

theorem multiplier_continuous (P : Rings E) {m : ℕ} (w : Word (Index E) m) :
    Continuous (fun t => (evolution P t).multiplier w) := by
  simp only [MeridianDensity.Symbol.multiplier,evolution,free_value]
  fun_prop

theorem square_sum {I : Type} {A : I → Type} [∀ i, NormedAddCommGroup (A i)]
    (v : lp A 2) : Summable (fun i => ‖v i‖ ^ 2) := by
  simpa using (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) v).summable

theorem matrix_continuous (P : Rings E) (v : Space E) :
    Continuous (fun t => ⟪v,(evolution P t).second v⟫_ℂ) := by
  simp_rw [lp.inner_eq_tsum]
  refine continuous_tsum (fun m => ?_) (square_sum v) (fun m t => ?_)
  · change Continuous (fun t => ⟪(v m).val,
      (evolution P t).tensor m (v m).val⟫_ℂ)
    simp_rw [lp.inner_eq_tsum, MeridianDensity.Symbol.tensor_apply]
    refine continuous_tsum (fun w => ?_) (square_sum (v m).val) (fun w t => ?_)
    · exact continuous_const.inner ((multiplier_continuous P w).mul continuous_const)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_mul,sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) ((evolution P t).norm_le w)) (norm_nonneg _)
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left ((evolution P t).symmetricPower_bound _) (norm_nonneg _)

end Continuity

namespace Flow
variable (F : Flow S ν) {a b : ℝ}

def pull (t : ℝ) : H μ →ₗᵢ[ℂ] H ν :=
  Lp.compMeasurePreservingₗᵢ ℂ (F.x t) (F.stationary t)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem pull_ae (t : ℝ) (v : H μ) : ⇑(F.pull t v) =ᵐ[ν] ⇑v ∘ F.x t :=
  Lp.coeFn_compMeasurePreserving _ _

theorem pull_inner (h : a < b) (u v : H μ) :
    ⟪F.pull a u,F.pull b v⟫_ℂ = ⟪u,untwisted P S.J (sub_pos.mpr h) v⟫_ℂ := by
  let d : EndpointLaw ν μ μ (S.kernel _ (sub_pos.mpr h)).K :=
    ⟨F.x a,F.x b,(F.stationary a).measurable,(F.stationary b).measurable,F.endpoints h⟩
  rw [d.matrix (S.kernel _ (sub_pos.mpr h)).rows.represents, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.pull_ae a u,F.pull_ae b v] with x hx hy
  rw [hx,hy,RCLike.inner_apply']
  rfl

theorem correlation (a b : ℝ) (v : H μ) :
    (⟪F.pull a v,F.pull b v⟫_ℂ).re =
      (⟪S.J.symm v,(evolution P (b-a)).second (S.J.symm v)⟫_ℂ).re := by
  have aux (x y : ℝ) (h : x < y) :
      ⟪F.pull x v,F.pull y v⟫_ℂ =
        ⟪S.J.symm v,(P.free (sub_pos.mpr h).le).second (S.J.symm v)⟫_ℂ := by
    rw [F.pull_inner h,untwisted,transport_apply,← S.J.symm.inner_map_map v,
      S.J.symm_apply_apply]
  rcases lt_trichotomy a b with h|rfl|h
  · simpa only [evolution,abs_of_pos (sub_pos.mpr h)] using congrArg Complex.re (aux a b h)
  · rw [sub_self,evolution_zero,(F.pull a).inner_map_map,S.J.symm.inner_map_map]
  have he : |b-a| = a-b := (abs_sub_comm b a).trans (abs_of_pos (sub_pos.mpr h))
  rw [← inner_conj_symm,Complex.conj_re,aux b a h]
  simp only [evolution,he]

theorem continuous_pull (v : H μ) : Continuous (fun t => F.pull t v) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hc := Complex.continuous_re.comp ((matrix_continuous P (S.J.symm v)).comp
    ((continuous_const : Continuous (fun _ : ℝ => a)).sub continuous_id))
  have hd : Continuous (fun t => dist (F.pull t v) (F.pull a v)) := by
    have he (t : ℝ) : dist (F.pull t v) (F.pull a v) =
        Real.sqrt (‖v‖^2 - 2 * (⟪S.J.symm v,(evolution P (a-t)).second (S.J.symm v)⟫_ℂ).re +
          ‖v‖^2) := by
      rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),norm_sub_sq (𝕜 := ℂ),
        LinearIsometry.norm_map,LinearIsometry.norm_map]
      rw [show RCLike.re ⟪F.pull t v,F.pull a v⟫_ℂ =
        (⟪S.J.symm v,(evolution P (a-t)).second (S.J.symm v)⟫_ℂ).re from F.correlation t a v]
    simp_rw [he]
    exact (continuous_const.sub (continuous_const.mul hc) |>.add continuous_const).sqrt
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa using hd.tendsto a)

theorem continuous_joint {u : ℝ → H μ} (hu : Continuous u) :
    Continuous (fun p : ℝ × ℝ => F.pull p.2 (u p.1)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine ((F.continuous_pull (u p.1)).comp continuous_snd |>.tendsto p).congr_dist ?_
  simp only [Function.comp_def,LinearIsometry.dist_map]
  have hc : Continuous (fun q : ℝ × ℝ => dist (u p.1) (u q.1)) :=
    continuous_const.dist (hu.comp continuous_fst)
  simpa using hc.tendsto p

end Flow

end Ordered.MeridianApprox.FreeIntervals
end
