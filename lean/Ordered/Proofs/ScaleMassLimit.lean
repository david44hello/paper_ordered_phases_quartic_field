-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleNoiseShift

/-! Convergence of the mass-one kernels in the common volume space, with both density factors retained. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : ℕ → Grid ν d a b)

lemma weighted {μ : Measure X} [IsFiniteMeasure μ] {f : ℕ → X → ℝ} {g : X → ℝ}
    {w : ℕ → X → ℝ} {C : ℝ}
    (hf : Strong μ 2 f g) (hw : Converges μ w (fun _ => 1)) (hc : ∀ n x, |w n x| ≤ C)
    (hh : ∀ n, MemLp (fun x => w n x*f n x) 2 μ) :
    Strong μ 2 (fun n x => w n x*f n x) g := by
  have h := hw.mul (hf.conv (by norm_num))
  simp only [one_mul] at h
  have hu : UnifIntegrable (fun n x => w n x*f n x) 2 μ := by
    rw [unifIntegrable_iff_tendsto]
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
      (unifIntegrable_iff_tendsto.mp (hf.ui (by norm_num) (by norm_num)))
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    refine tendsto_nhds_bot_mono ht (Eventually.of_forall fun ε => ?_)
    refine iSup_le fun n => iSup_le fun s => iSup_le fun hs => iSup_le fun he => ?_
    refine (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (φ := w n) (f := f n)
      (μ := μ.restrict s) 2 (by norm_num)).trans ?_
    refine mul_le_mul' ?_ (le_iSup_of_le n (le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le he le_rfl))))
    rw [eLpNorm_exponent_top (hw.meas n).aestronglyMeasurable.restrict]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => by simpa using hc n x)
  exact ⟨h.meas,hh,hf.limit,tendsto_Lp_finite_of_tendstoInMeasure (by norm_num)
    (by norm_num) (fun n => (h.meas n).aestronglyMeasurable) hf.limit hu h.lim⟩

structure HeatLimit (P : ℝ → X × X → ℝ) where
  D : ℝ
  pos : 0 ≤ D
  lower : ∀ n i, 1 ≤ D * (G n).cells.density i
  upper : ∀ n i, √((G n).cells.density i) ≤ D
  densities : ∀ x, Tendsto (fun n => (G n).cells.density ((G n).cells.site x)) atTop (𝓝 1)
  meas : Measurable (fun x : (X × X) × ℝ => P x.2 x.1)
  heat : ∀ t > 0, Strong (ν.prod ν) 2 (fun n => ((G n).cells.embedded t).val) (P t)

namespace HeatLimit
variable {G} {P : ℝ → X × X → ℝ} (h : HeatLimit G P)
include h

theorem raw :
    Strong (ν.prod ν) 2
      (Cells.kernel (fun n => (G n).cells) (fun n => (G n).mesh.valid.C))
      (Heat.resolventCut P 0) :=
  Cells.inverse_limit (fun n => (G n).cells) (fun n => (G n).mesh.valid)
    (fun n => (G n).mesh.heat) h.pos h.lower h.meas
    (fun t ht => Cells.raw_heat (fun n => (G n).cells)
      (fun n => (G n).mesh.valid) (fun n => (G n).mesh.heat) h.densities ht (h.heat t ht))

theorem matrix :
    Strong (ν.prod ν) 2 (fun n => CellModes.kernel (G n).cells (G n).mesh.valid.C)
      (Heat.resolventCut P 0) := by
  let w (n : ℕ) (z : X × X) := √((G n).cells.density ((G n).cells.site z.1)) *
    √((G n).cells.density ((G n).cells.site z.2))
  have hw : Converges (ν.prod ν) w (fun _ => 1) := by
    refine Converges.ae (fun n => (G n).cells.measurable_pair
      (fun i j => √((G n).cells.density i) * √((G n).cells.density j))) ?_
    filter_upwards with z
    simpa using! (h.densities z.1).sqrt.mul (h.densities z.2).sqrt
  have hb (n : ℕ) (z : X × X) : |w n z| ≤ h.D*h.D := by
    unfold w
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (h.upper n _) (h.upper n _) (sqrt_nonneg _) h.pos
  have he : (fun n => CellModes.kernel (G n).cells (G n).mesh.valid.C) =
      fun n z => w n z * Cells.kernel (fun k => (G k).cells) (fun k => (G k).mesh.valid.C) n z := by
    funext n z
    unfold CellModes.kernel w Cells.kernel
    ring
  have hm (n) := CellModes.kernel_mem (G n).cells (G n).mesh.valid.C
  rw [he]
  apply weighted h.raw hw hb
  intro n
  exact (congrFun he n) ▸ hm n

theorem limit : ∃ C, Tendsto (fun n => (G n).resolvent 0) atTop (𝓝 C) := by
  have hv := h.matrix
  refine ⟨hv.limit.toLp _,?_⟩
  simp_rw [resolvent,Grid.mass_one]
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hv.mem _ hv.limit).mpr hv.norm

end HeatLimit
end Grid

end Ordered.ScaleEvolution
end
