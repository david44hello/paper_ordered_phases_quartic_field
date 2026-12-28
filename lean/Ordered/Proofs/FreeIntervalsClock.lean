-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsPath

/-! §22. The actual alternating list of free jumps is a single stationary
line sampled at increasing times and rotated by cumulative real angles. -/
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

/-- A duration with a fraction spent rotating. A collar has fraction zero. -/
structure Part where
  d : ℝ
  pos : 0 < d
  q : ℝ
  nn : 0 ≤ q
  le : q ≤ 1

namespace Part
variable (L : List Part)

def time (n : ℕ) := ∑ i ∈ Finset.range n, if h : i < L.length then L[i].d else 0
def turn (n : ℕ) := ∑ i ∈ Finset.range n, if h : i < L.length then L[i].d * L[i].q else 0
def speed (P : Rings E) (i : ℕ) := turn L i / P.radius

theorem time_step {i : ℕ} (hi : i < L.length) : time L (i+1) = time L i + L[i].d := by
  simp [time,Finset.sum_range_succ,hi]

theorem turn_step {i : ℕ} (hi : i < L.length) :
    turn L (i+1) = turn L i + L[i].d * L[i].q := by
  simp [turn,Finset.sum_range_succ,hi]

theorem monotone : Monotone (time L) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < L.length
  · rw [time_step L hi]
    exact le_add_of_nonneg_right L[i].pos.le
  simp [time,Finset.sum_range_succ,hi]

theorem turns {i j : ℕ} (h : i ≤ j) :
    0 ≤ turn L j - turn L i ∧ turn L j - turn L i ≤ time L j - time L i := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    by_cases hj : j < L.length
    · rw [time_step L hj,turn_step L hj]
      have hq := mul_nonneg L[j].pos.le L[j].nn
      have hq' := mul_le_of_le_one_right L[j].pos.le L[j].le
      constructor <;> linarith [ih.1,ih.2]
    · simpa [time,turn,Finset.sum_range_succ,hj] using ih

omit [FiniteDimensional ℂ E] in
theorem bound (P : Rings E) (i j : ℕ) :
    |speed L P i - speed L P j| ≤ |time L i - time L j| / P.radius := by
  rw [speed,speed,← sub_div,abs_div,abs_of_pos P.positive]
  apply div_le_div_of_nonneg_right _ P.positive.le
  rcases le_total j i with h|h
  · rw [abs_of_nonneg (turns L h).1]
    exact (turns L h).2.trans (le_abs_self _)
  rw [abs_sub_comm,abs_of_nonneg (turns L h).1,abs_sub_comm (time L i)]
  exact (turns L h).2.trans (le_abs_self _)

def jump (S : Slice P μ ι) (r : ℝ) (p : Part) : Op μ :=
  (untwisted P S.J p.pos).comp (rotateOp S.J (r * (p.d*p.q) / P.radius))

end Part

section Algebra
variable (J : Space E ≃ₗᵢ[ℂ] H μ)

omit [FiniteDimensional ℂ E] [IsProbabilityMeasure μ] in
theorem rotate_zero (v : H μ) : rotateOp J 0 v = v := by
  rw [rotateOp,transport_apply]
  suffices he : (MeridianDensity.rotation (Index E) 0).second (J.symm v) = J.symm v by
    rw [he,J.apply_symm_apply]
  apply MeridianDensity.Symbol.ext
  intro m w
  rw [MeridianDensity.Symbol.second_apply,rotation_multiplier]
  simp

omit [FiniteDimensional ℂ E] [IsProbabilityMeasure μ] in
theorem rotation_add (a b : ℝ) (v : H μ) :
    rotateOp J (a + b) v = rotateOp J a (rotateOp J b v) := by
  have he : (MeridianDensity.rotation (Index E) (a+b)).second =
      (MeridianDensity.rotation (Index E) a).second *
      (MeridianDensity.rotation (Index E) b).second := by
    apply MeridianDensity.Symbol.mul
    intro u
    simp only [MeridianDensity.rotation,wave,Complex.ofReal_add,add_mul,Complex.exp_add]
  simp only [rotateOp,transport_apply,J.symm_apply_apply,he]
  rfl

omit [IsProbabilityMeasure μ] in
theorem rotate_comm (P : Rings E) {d : ℝ} (hd : 0 < d) (s : ℝ) (v : H μ) :
    untwisted P J hd (rotateOp J s v) = rotateOp J s (untwisted P J hd v) := by
  have he : (P.free hd.le).second * (MeridianDensity.rotation (Index E) s).second =
      (MeridianDensity.rotation (Index E) s).second * (P.free hd.le).second := by
    apply ContinuousLinearMap.ext
    intro u
    change (P.free hd.le).second ((MeridianDensity.rotation (Index E) s).second u) =
      (MeridianDensity.rotation (Index E) s).second ((P.free hd.le).second u)
    apply MeridianDensity.Symbol.ext
    intro m w
    simp only [MeridianDensity.Symbol.second_apply]
    ring
  simp only [untwisted,rotateOp,transport_apply,J.symm_apply_apply]
  exact congrArg J (DFunLike.congr_fun he (J.symm v))

end Algebra

namespace Flow
open Ordered.MeridianApprox.FreeIntervals.Part
variable (F : Flow S ν) (L : List Part) (r : ℝ)

def rotated (i : ℕ) := S.α (r * speed L P i) ∘ F.x (time L i)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem stationary_rotated (i : ℕ) : MeasurePreserving (F.rotated L r i) ν μ :=
  (S.preserves _).comp (F.stationary _)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem rotate_pull (i : ℕ) (v : H μ) :
    (⇑v ∘ F.rotated L r i) =ᵐ[ν]
      ⇑(rotateOp S.J (r * speed L P i) v) ∘ F.x (time L i) :=
  (F.stationary _).quasiMeasurePreserving.ae_eq_comp (S.rotate _ v).symm

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem past_le (i : ℕ) : Link.past (F.rotated L r) i ≤ F.past (time L i) := by
  refine iSup_le fun j => ?_
  have hm := (F.adapted (time L j)).mono
    (F.mono (Part.monotone L (Nat.le_of_lt_succ j.isLt))) le_rfl
  exact ((S.preserves _).measurable.comp hm).comap_le

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem rotated_step {i : ℕ} (hi : i < L.length) (v : H μ) :
    ν[(⇑v ∘ F.rotated L r (i+1)) | F.past (time L i)] =ᵐ[ν]
      (jump S r L[i] v) ∘ F.rotated L r i := by
  have he : time L (i+1) - time L i = L[i].d := by rw [time_step L hi]; ring
  have h : time L i < time L (i+1) := sub_pos.mp (he.symm ▸ L[i].pos)
  refine (condExp_congr_ae (F.rotate_pull L r (i+1) v)).trans
    ((F.regress _ _ h _).trans (EventuallyEq.trans ?_ (F.rotate_pull L r i _).symm))
  have ha : r * speed L P (i+1) = r * speed L P i + r * (L[i].d * L[i].q) / P.radius := by
    rw [speed,speed,turn_step L hi]
    ring
  have hgap : untwisted P S.J (sub_pos.mpr h) = untwisted P S.J L[i].pos := by
    congr 1
  rw [ha,rotation_add,rotate_comm,hgap]
  exact EventuallyEq.rfl

omit [IsProbabilityMeasure μ] in
/-- No Markov hypothesis on a rotated process is used. The tower property
reduces the finite rotated past to the original process filtration. -/
theorem freeChain :
    FreeChain ν (F.rotated L r) (L.map (jump S r)) := by
  refine ⟨F.stationary_rotated L r,?_⟩
  intro i hi v
  rw [List.getElem_map]
  have hi' : i < L.length := by simpa using hi
  have hs := F.past_le L r i
  have hm := F.sub (time L i)
  refine (condExp_condExp_of_le hs hm).symm.trans
    ((condExp_congr_ae (F.rotated_step L r hi' v)).trans ?_)
  have hy := (Lp.memLp (jump S r L[i] v)).comp_measurePreserving (F.stationary_rotated L r i)
  rw [condExp_of_stronglyMeasurable (hs.trans hm)
    ((Lp.stronglyMeasurable _).comp_measurable (Link.past_meas _ le_rfl))
    (hy.integrable (by norm_num))]

end Flow

def stepParts (W : Window) (s : S.Step) : List Part :=
  [⟨s.left,s.lpos,W.r,W.pos.le,W.lt.le⟩,⟨s.right,s.rpos,W.r,W.pos.le,W.lt.le⟩]

def schedule (M : Mesh S) (W : Window) {b : ℝ} (hb : 0 < b) (k : ℕ) : List Part :=
  let endGap : Part := ⟨b,hb,0,le_rfl,zero_le_one⟩
  let cycle := ((List.finRange M.n).reverse.flatMap fun i => stepParts W (M.atStep i).flip) ++
    ((List.finRange M.n).flatMap fun i => stepParts W (M.atStep i))
  [endGap] ++ ((List.replicate k cycle).flatten ++ [endGap])

theorem jumps (M : Mesh S) (W : Window) {b : ℝ} (hb : 0 < b) (k : ℕ) (r : ℝ) :
    M.jumps W hb k r = (schedule M W hb k).map (Part.jump S r) := by
  have he : Link.jump (Link.bare (untwisted P S.J hb)) =
      Part.jump S r ⟨b,hb,0,le_rfl,zero_le_one⟩ := by
    apply ContinuousLinearMap.ext
    intro v
    simp [Link.bare,Part.jump,rotate_zero]
  have hs (s : S.Step) : (S.stepLinks W s S.unit r).map Link.jump =
      (stepParts W s).map (Part.jump S r) := rfl
  simp only [Mesh.jumps,Mesh.path,Mesh.ordinaryLinks,schedule,List.map_append,
    List.map_flatten,List.map_replicate,List.map_flatMap,hs,List.map_cons,List.map_nil,he]

end Ordered.MeridianApprox.FreeIntervals
end
