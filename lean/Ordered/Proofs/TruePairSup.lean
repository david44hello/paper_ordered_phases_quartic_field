-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairDoob

/-! Passage to all times for continuous sample paths. Suprema are
measurable limits of finite maxima. Only a filtration and scalar
martingales are required, not a maximal inequality as an assumption. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Classical ENNReal Topology
namespace Ordered.TruePair.Maximal

variable {Ω T : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}

lemma limit_bound {f : ℕ → Ω → ℝ} {F : Ω → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hh : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (F ω)))
    (hi : ∀ n, Integrable (f n) μ) (hp : ∀ n ω, 0 ≤ f n ω)
    (he : ∀ n, (∫ ω, f n ω ∂μ) ≤ B) :
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ B := by
  have hv : (∫⁻ ω, ‖F ω‖ₑ ∂μ) ≤ ENNReal.ofReal B := by
    have ht := lintegral_liminf_le' (u := atTop) (μ := μ) (f := fun n ω => ‖f n ω‖ₑ)
      (fun n => (hi n).aemeasurable.eNorm)
    simp only [show ∀ ω, liminf (fun n => ‖f n ω‖ₑ) atTop = ‖F ω‖ₑ from
      fun ω => (hh ω).eNorm.liminf_eq] at ht
    refine ht.trans (liminf_le_of_frequently_le' ?_)
    refine Frequently.of_forall fun n => ?_
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    simp only [Real.norm_eq_abs,abs_of_nonneg (hp n _)]
    exact ENNReal.ofReal_le_ofReal (he n)
  have ha : Integrable F μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).aestronglyMeasurable)
      (ae_of_all _ hh), hv.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨ha, (le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_norm_eq_lintegral_eNorm ha.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq (ENNReal.toReal_ofReal hb)

variable [TopologicalSpace T] [SecondCountableTopology T] [CompactSpace T] [Nonempty T]
  [LinearOrder T]

def top (X : T → Ω → ℝ) (ω : Ω) := ⨆ t, X t ω

omit m [SecondCountableTopology T] [LinearOrder T] [Nonempty T] in
lemma upper {X : T → Ω → ℝ} (hc : ∀ ω, Continuous (fun t => X t ω)) (t : T) (ω : Ω) :
    X t ω ≤ top X ω := le_ciSup (isCompact_range (hc ω)).bddAbove t

def sets (T : Type) [LinearOrder T] [TopologicalSpace T] [SecondCountableTopology T] [Nonempty T]
    (n : ℕ) := (Finset.range n).image (denseSeq T)

omit m in
lemma peak_limit {X : T → Ω → ℝ} (hp : ∀ t ω, 0 ≤ X t ω)
    (hc : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) :
    Tendsto (fun n => peak X (sets T n) ω) atTop (𝓝 (top X ω)) := by
  let F := fun n => peak X (sets T n) ω
  have hle (n) : F n ≤ top X ω :=
    peak_le ((hp (Classical.arbitrary T) ω).trans (upper hc _ _)) (fun t _ => upper hc t ω)
  have hmon : Monotone F := by
    intro i j hij
    exact peak_le (peak_nonneg _ _) fun t ht =>
      peak_mem ((Finset.image_mono (denseSeq T) (Finset.range_mono hij)) ht) _
  have hb : BddAbove (range F) := ⟨top X ω,forall_mem_range.mpr hle⟩
  have he : (⨆ n, F n) = top X ω := by
    refine le_antisymm (ciSup_le hle) (ciSup_le fun t => ?_)
    have hd := denseRange_denseSeq T
    exact hd.induction_on t (isClosed_le (hc ω) continuous_const)
      (fun n => (peak_mem (F := sets T (n+1)) (X := X)
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self n))) ω).trans
          (le_ciSup hb (n+1)))
  rw [← he]
  exact tendsto_atTop_ciSup hmon hb

lemma measurable_top {X : T → Ω → ℝ} (hp : ∀ t ω, 0 ≤ X t ω)
    (hc : ∀ ω, Continuous (fun t => X t ω)) (hm : ∀ t, Measurable (X t)) :
    Measurable (top X) := by
  apply measurable_of_tendsto_metrizable _ (tendsto_pi_nhds.mpr (peak_limit hp hc))
  intro n
  induction sets T n using Finset.induction_on with
  | empty => rw [peak_empty]; exact measurable_const
  | insert t F _ ih => rw [peak_insert]; exact (hm t).sup ih

variable [IsProbabilityMeasure μ] {ℱ : Filtration T m}

theorem doob {X : T → Ω → ℝ} (hx : Submartingale X ℱ μ)
    (hl : ∀ t, MemLp (X t) 2 μ) (hp : ∀ t ω, 0 ≤ X t ω)
    (hc : ∀ ω, Continuous (fun t => X t ω)) (b : T) (hb : ∀ t, t ≤ b) :
    Integrable (fun ω => top X ω ^ 2) μ ∧
      (∫ ω, top X ω ^ 2 ∂μ) ≤ 4 * ∫ ω, X b ω ^ 2 ∂μ :=
  limit_bound (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))
    (fun ω => (peak_limit hp hc ω).pow 2) (fun n => (peak_lp hl (sets T n)).integrable_sq)
    (fun _ _ => sq_nonneg _) (fun n => finite_max hx hl _ (fun i _ => hb i))

end Ordered.TruePair.Maximal
end
