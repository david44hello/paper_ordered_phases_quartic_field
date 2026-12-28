-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsProducts

/-! §22. Reversing a time-dependent coefficient profile takes the
adjoint on the original slice Hilbert space. Only the profiles on the
specified intervals have to match. -/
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

theorem reversed_index (m : ℕ) :
    (List.finRange (m+1)).reverse = (List.finRange (m+1)).map Fin.rev := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  apply Fin.ext
  simp [List.getElem_reverse,Fin.rev]

theorem reverse_mid (a b : ℝ) {m : ℕ} (i : Fin (m+1)) :
    mid a (width a b m) i.rev.val = a+b - mid a (width a b m) i.val := by
  have he : (i.rev.val : ℝ) + i.val = m := by
    exact_mod_cast (show i.rev.val + i.val = m by simp [Fin.rev]; omega)
  unfold mid width
  rw [show (i.rev.val : ℝ) = m-i.val by linarith]
  field_simp
  push_cast
  ring

theorem product_reverse {V W : ℝ → Energy S} {a b : ℝ} (h : a < b)
    (he : ∀ t ∈ Icc a b, W t = V (a+b-t)) (m : ℕ) :
    (Mesh.product V a (sub_pos.mpr h) m).adjoint = Mesh.product W a (sub_pos.mpr h) m := by
  let K := fun (Y : ℝ → Energy S) (i : Fin (m+1)) =>
    ((Y (mid a (width a b m) i.val)).step (width_pos h m)).op zero_shift
  change ((List.finRange (m+1)).map (K V)).prod.adjoint =
    ((List.finRange (m+1)).map (K W)).prod
  rw [← ContinuousLinearMap.star_eq_adjoint,← reverse_prod,reversed_index,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,K,reverse_mid,he _ (mid_mem h i.isLt)]
  exact ((V (a+b-mid a (width a b m) i.val)).step (width_pos h m)).reverse_eq zero_shift

namespace Flow

theorem reverse (F : Flow S ν) {V W : ℝ → Energy S}
    (D : Profile ν (F.density V)) (G : Profile ν (F.density W)) {a b : ℝ} (h : a < b)
    (he : ∀ t ∈ Icc a b, W t = V (a+b-t)) :
    (F.U D a b).adjoint = F.U G a b := by
  have hc : Tendsto (fun m => (Mesh.product V a (sub_pos.mpr h) m).adjoint)
      atTop (𝓝 (F.U D a b).adjoint) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto _).comp (F.convergence D h).2
  exact tendsto_nhds_unique (hc.congr (product_reverse h he)) (F.convergence G h).2

end Flow

end Ordered.MeridianApprox.FreeIntervals
end
