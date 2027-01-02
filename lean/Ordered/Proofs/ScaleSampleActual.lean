-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleFieldSmear
public import Ordered.Proofs.ScaleGraphMatch

/-! Take the Gaussian sample literally on every grid, with the law of the same modes and with the potential centered at the origin. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts ScaleMatching
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b : ℝ}
namespace Grid
variable (G : ℕ → Grid ν d a b) (F : Realization G)

def cutoffSize (hq : 1 ≤ q) (n : ℕ) (z : Sample G) :=
  ((G n).mesh.concrete hq).heat.size q (noise G n 0 q z)

def centered (hq : 1 ≤ q) (n : ℕ) (z : Sample G) :=
  let D := (G n).mesh.concrete hq
  D.potential (noise G n 0 q z) - D.potential 0

theorem measurable_size (hq : 1 ≤ q) (n : ℕ) : Measurable (cutoffSize G hq n) := by
  let D := (G n).mesh.concrete hq
  have h : Continuous (fun y => D.heat.size q y) := by
    simp_rw [← D.heat.norm_J (zero_lt_one.trans_le hq)]
    exact (D.heat.J q).continuous.norm
  exact h.measurable.comp (noise_meas G n 0 q)

theorem measurable_center (hq : 1 ≤ q) (n : ℕ) : Measurable (centered G hq n) := by
  let D := (G n).mesh.concrete hq
  have hv : Continuous D.potential :=
    ((Action.sites D.a.ref).testV D.M (white_standard _)).smooth.continuous.comp
      (continuous_id.prodMk (continuous_const (y := D.M.amp q)))
  exact (hv.measurable.comp (noise_meas G n 0 q)).sub measurable_const

def reading (n : ℕ) (u : Fin l → (G n).I → ℝ) (x : (G n).I → ℝ) (i : Fin l) :=
  TruePair.smear (G n).mesh.G.w (u i) x

def actual (hq : 1 ≤ q) (u : ∀ n, Fin l → (G n).I → ℝ) (n : ℕ) :
    ScaleMatching.Sample (Sample G) (Fin l → ℝ) where
  M := cutoffSize G hq n
  V := centered G hq n
  Y := smearList G q u n
  mM := measurable_size G hq n
  mV := measurable_center G hq n
  mY := smear_meas G q u n

structure Probe (n : ℕ) (u : Fin l → (G n).I → ℝ) (v : Fin l → HeatTest V) (j : ℕ)
    (α : ProbabilityMeasure (Fin l → ℝ)) where
  test : V →ₗ[ℝ] ((G n).I → ℝ)
  norm : ∀ f, TruePair.square (G n).mesh.G.w (test f) ≤ ‖f‖^2
  identify : ∀ i, test ((v i).test j) = u i
  heat : ∀ i t, 0 < t → test ((v i).heat j t) =
    Real.exp (-t) • Thermal.kAct (G n).mesh.G.w ((G n).mesh.G.kernel t) (u i)
  observed : (G n).mesh.law.map (reading G n u) = α.toMeasure

def constants (d a b : ℝ) : Constants := ⟨d,a,b⟩

def graph_match (hq : 1 ≤ q) (u : ∀ n, Fin l → (G n).I → ℝ) (n : ℕ)
    {v : Fin l → HeatTest V} {α : ProbabilityMeasure (Fin l → ℝ)}
    (p : Probe G n (u n) v j α) :
    GraphMatch (constants d a b) q v j α F.prob.toMeasure (actual G hq u n) := by
  let D := (G n).mesh.concrete hq
  have hr : D.readings p.test v j = reading G n (u n) := by
    funext x i
    rw [Concrete.readings,p.identify]
    rfl
  refine ⟨(G n).I,(G n).mesh,hq,p.test,p.norm,?_,?_,?_⟩
  · intro i t ht
    rw [p.heat i t ht,p.identify]
    rfl
  · exact (congrArg (Measure.map · (G n).mesh.law) hr).trans p.observed
  · refine ⟨noise G n 0 q,noise_meas G n 0 q,low_law G F n hq,fun _ => rfl,fun _ => rfl,?_⟩
    exact (congrArg (fun f => f ∘ noise G n 0 q) hr).symm

end Grid

end Ordered.ScaleEvolution
end
