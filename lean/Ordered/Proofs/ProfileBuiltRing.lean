-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingFree
public import Ordered.Proofs.ProfileBuiltRingTraces

/-! The free change of metric on the ring graph and the identification of the traces. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular

variable {lam mu : ℝ}

/-- The Gaussian change of variables on the ring graph. -/
theorem ring_conformal {R : ℝ} {B : Budget} (K : Kernel R B) {n : ℕ} (hn : 2 ≤ n)
    (hl : 0 < lam) (mu : ℝ) (j : ℕ) :
    ∃ Z : (graph K hn hl mu j).Conformal, RingLaw (metric K hl mu) Z := by
  have h := ring_graph_free K hn hl mu j
  obtain ⟨Z,hf,hz⟩ := ring_change (graph K hn hl mu j) h
    (f := fun i => (factor (metric K hl mu)).f ((graph K hn hl mu j).time i))
    (fun i => (factor (metric K hl mu)).positive _)
  exact ⟨Z,hf,_,h,hz⟩

theorem exists_traces {R : ℝ} {B : Budget} (K : Kernel R B) {n : ℕ} (hn : 2 ≤ n)
    (hl : 0 < lam) (mu : ℝ) (laws : Thermal.Laws) :
    ∃ D : Traces, Identified K hn hl mu D := by
  classical
  let S := fun x : Icc (1:ℝ) 5 => Longitude.circleZ (ringAt K hn hl mu x).M.band (halfTime R)
    (ringAt K hn hl mu x).firstLoop.Y
  let T := fun x : Icc (1:ℝ) 5 => Longitude.circleZ (ringAt K hn hl mu x).M.band (2*halfTime R)
    (ringAt K hn hl mu x).secondLoop.Y
  let P := model K hn hl mu
  have hp := (ringAt K hn hl mu ⟨1,by norm_num⟩).period
  have hS (x : Icc (1:ℝ) 5) : 0 < (ringAt K hn hl mu x).firstLoop.Y.weight :=
    ((ringAt K hn hl mu x).ring_single_limit (fine P.pos) (steps P.pos) laws.gaussian).positive.2
  have hT (x : Icc (1:ℝ) 5) : 0 < (ringAt K hn hl mu x).secondLoop.Y.weight :=
    ((ringAt K hn hl mu x).double_limit (fine P.pos) (steps P.pos) laws.gaussian).positive.2
  have cS : Continuous S := by
    have hc := (Real.continuous_exp.comp (ring_short_continuous K hn hl mu laws)).const_mul
      (Longitude.freeProduct P.M.band (halfTime R))
    exact hc.congr fun x => congrArg (Longitude.freeProduct P.M.band (halfTime R) * ·)
      (Real.exp_log (hS x))
  have cT : Continuous T := by
    have hc := (Real.continuous_exp.comp (ring_full_continuous K hn hl mu laws)).const_mul
      (Longitude.freeProduct P.M.band (2*halfTime R))
    exact hc.congr fun x => congrArg (Longitude.freeProduct P.M.band (2*halfTime R) * ·)
      (Real.exp_log (hT x))
  refine ⟨{
    short := fun x => if hx : x ∈ Icc (1:ℝ) 5 then S ⟨x,hx⟩ else 1
    full := fun x => if hx : x ∈ Icc (1:ℝ) 5 then T ⟨x,hx⟩ else 1
    loop := trace K hn hl mu
    short_pos := fun x hx => ?_
    full_pos := fun x hx => ?_
    loop_pos := ?_
    short_cont := ?_
    full_cont := ?_ },⟨fun x hx => ⟨dite_eq_left hx,dite_eq_left hx⟩,rfl⟩⟩
  · rw [dite_eq_left hx]
    exact mul_pos (Longitude.freeProduct_pos _ hp) (hS ⟨x,hx⟩)
  · rw [dite_eq_left hx]
    exact mul_pos (Longitude.freeProduct_pos _ (mul_pos two_pos hp)) (hT ⟨x,hx⟩)
  · exact mul_pos (Longitude.freeProduct_pos _ P.period)
      (P.varying_loop (variableMass K hl mu) false (fine_full P.pos) (steps_full P.pos)
        laws.gaussian).positive.2
  · rw [continuousOn_iff_continuous_domRestrict]
    refine cS.congr fun x => ?_
    change S x = if hx : (x:ℝ) ∈ Icc (1:ℝ) 5 then S ⟨x,hx⟩ else 1
    rw [dite_eq_left x.2]
  · rw [continuousOn_iff_continuous_domRestrict]
    refine cT.congr fun x => ?_
    change T x = if hx : (x:ℝ) ∈ Icc (1:ℝ) 5 then T ⟨x,hx⟩ else 1
    rw [dite_eq_left x.2]

end Ordered.Profile.Built
end
