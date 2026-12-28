-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsInterface

/-! §22. The physical transfer depends only on the L¹ class of the
interaction at each time. In particular no common exceptional set over
uncountably many times or agreement outside the interval is required. -/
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

namespace Flow

variable (F : Flow S ν) {V W : ℝ → Energy S}
  (D : Profile ν (F.density V)) (G : Profile ν (F.density W)) {a b : ℝ}
  (he : ∀ t ∈ Icc a b, potential (V t) =ᵐ[μ] potential (W t))

include he in
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem integral_congr (h : a ≤ b) :
    D.integral a b = G.integral a b := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h]
  intro t ht
  have h₁ : F.density V t =ᵐ[ν] F.density W t :=
    (F.stationary t).quasiMeasurePreserving.ae_eq_comp (he t ht)
  exact Lp.ext ((D.version t).trans (h₁.trans (G.version t).symm))

include he in
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem weight_congr (h : a ≤ b) : D.weight a b = G.weight a b := by
  funext ω
  rw [Profile.weight,Profile.weight,F.integral_congr D G he h]

include he in
theorem transfer_congr (h : a ≤ b) : F.U D a b = F.U G a b := by
  rcases h.eq_or_lt with rfl|h
  · rw [F.diag D,F.diag G]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [F.matrix D h,F.matrix G h,F.weight_congr D G he h.le]

include he in
theorem kernel_congr (h : a < b) : F.kernel D h = F.kernel G h := by
  have hw : D.exactWeight h = G.exactWeight h := by
    have hW : (D.exactWeight h).W = (G.exactWeight h).W := F.weight_congr D G he h.le
    generalize D.exactWeight h = x at *
    generalize G.exactWeight h = y at *
    cases x
    cases y
    congr
  rw [kernel,kernel,hw]

include he in
theorem partition_congr (h : a < b) :
    F.reflectedPartition D h = F.reflectedPartition G h := by
  rw [F.reflected_eq,F.reflected_eq,F.kernel_congr D G he h]

omit [IsProbabilityMeasure μ] in
theorem potential_ae {u v : Energy S} (h : u.V =ᵐ[μ] v.V) :
    potential u =ᵐ[μ] potential v := by
  filter_upwards [h,S.reflect.quasiMeasurePreserving.ae_eq_comp h] with x hx hy
  exact congrArg₂ (· + ·) hx hy

/-- The same ordinary coefficient class identifies every finite cell. -/
theorem one_step {u v : Energy S} {d : ℝ} (hd : 0 < d)
    (h : potential u =ᵐ[μ] potential v) :
    (u.step hd).op zero_shift = (v.step hd).op zero_shift := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [((u.step hd).matrix zero_shift f g).2,((v.step hd).matrix zero_shift f g).2]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  have he : doubled S.θ (u.half d) x = doubled S.θ (v.half d) x := by
    rw [← u.factorization,← v.factorization]
    exact congrArg (fun y => Real.exp (-d * y)) hx
  unfold Slice.Step.integrand
  change conj (untwisted P S.J (half_pos hd) f x) *
    ((doubled S.θ (u.half d) x : ℂ) * untwisted P S.J (half_pos hd) g x) =
    conj (untwisted P S.J (half_pos hd) f x) *
    ((doubled S.θ (v.half d) x : ℂ) * untwisted P S.J (half_pos hd) g x)
  rw [he]

include he in
theorem product_congr (h : a < b) (n : ℕ) :
    Mesh.product V a (sub_pos.mpr h) n = Mesh.product W a (sub_pos.mpr h) n := by
  let K := fun (Y : ℝ → Energy S) (i : Fin (n+1)) =>
    ((Y (mid a (width a b n) i.val)).step (width_pos h n)).op zero_shift
  change ((List.finRange (n+1)).map (K V)).prod = ((List.finRange (n+1)).map (K W)).prod
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  exact one_step _ (he _ (mid_mem h i.isLt))

end Flow

namespace Couplings.Data
variable {R : ℝ} {C : Couplings R} (Y : C.Data S)

/-- Identify an independently named limit of the physical half cutoffs.
Only convergence in probability is needed for this identification. -/
theorem version {t : ℝ} (hR : 0 < R) (ht : t ∈ Icc 0 (halfTime R)) {v : Ω → ℝ}
    (hv : TendstoInMeasure μ (fun n x =>
      C.interaction (rise R t) (Y.quartic n x) (Y.cube n x) (Y.second n x)) atTop v) :
    (Y.V t).V =ᵐ[μ] v := tendstoInMeasure_ae_unique (Y.physical hR ht) hv

theorem transfer (F : Flow S ν) {W : ℝ → Energy S} (G : Profile ν (F.density W))
    (hR : 0 < R) {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (hb : b ≤ halfTime R)
    (hv : ∀ t ∈ Icc a b, TendstoInMeasure μ (fun n x =>
      C.interaction (rise R t) (Y.quartic n x) (Y.cube n x) (Y.second n x))
      atTop (W t).V) :
    F.U (Y.mixture.regular F).profile a b = F.U G a b :=
  F.transfer_congr _ _ (fun t ht => Flow.potential_ae
    (Y.version hR ⟨ha.trans ht.1,ht.2.trans hb⟩ (hv t ht))) h

end Couplings.Data

end Ordered.MeridianApprox.FreeIntervals
end
