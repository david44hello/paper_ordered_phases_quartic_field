-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCellExpansion

/-! Simultaneous Gaussian realization for any countable collection of finite physical graphs. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace CellModes
theorem noise {G : Mesh I} (Q : Cells ν G) (M : Modes (I → ℝ) I)
    (c z : I → ℝ) :
    lift Q (noiseMap M.b c z) = ∑ i, (c i * z i) • basis Q M i := by
  apply Lp.ext
  refine (lift_ae Q _).trans (EventuallyEq.symm ?_)
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (i : I) : ⇑((c i*z i) • basis Q M i) =ᵐ[ν] (c i*z i) • read Q (M.b i) :=
    (Lp.coeFn_smul _ _).trans ((lift_ae Q _).const_smul _)
  refine (eventuallyEq_sum (s := Finset.univ) fun i _ => h i).trans (ae_of_all _ fun y => ?_)
  change _ = read Q (∑ i, (c i * z i) • M.b i) y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,read,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end CellModes

structure Grid (ν : Measure X) (d a b : ℝ) where
  I : Type
  [finite : Fintype I]
  mesh : Physical.Data I d a b
  cells : Cells ν mesh.G

attribute [instance] Grid.finite

namespace Grid

variable (H : Grid ν d a b)

def system : Modes (H.I → ℝ) H.I := (H.mesh.concrete (le_refl (1:ℝ))).M

omit [IsFiniteMeasure ν] in
theorem ortho : H.system.Orthonormal H.mesh.G.w :=
  (H.mesh.concrete (le_refl (1:ℝ))).ortho

omit [IsFiniteMeasure ν] in
theorem mass_one : H.system.kernel 0 = H.mesh.valid.C :=
  (H.mesh.concrete (le_refl (1:ℝ))).massOne

omit [IsFiniteMeasure ν] in
theorem same (hq : 1 ≤ q) : (H.mesh.concrete hq).M = H.system := rfl

def frame := CellModes.basis H.cells H.system

theorem orthonormal : Orthonormal ℝ H.frame :=
  CellModes.ortho H.cells H.mesh.valid H.ortho

def resolvent (s : ℝ) := CellModes.matrix H.cells (H.system.kernel s)

omit [IsFiniteMeasure ν] in
theorem shifted (hs : 1 ≤ s) :
    H.system.kernel s = Thermal.freeResolvent H.mesh.G.kernel (1+s) :=
  ReferenceMarkov.resolvent (H.mesh.concrete (le_refl (1:ℝ)))
    (H.mesh.actual le_rfl).bonds H.mesh.heat hs

variable (G : A → Grid ν d a b)
abbrev Sample := CommonWhite.SampleSpace (fun n => (G n).I)
abbrev Realization := CommonWhite.Family (fun n => (G n).frame)

def joint [Countable A] : Realization G := CommonWhite.family _

def noise (n : A) (s t : ℝ) (z : Sample G) :=
  noiseMap (G n).system.b ((G n).system.inc s t) (CommonWhite.draw n z)

omit [IsFiniteMeasure ν] in
theorem noise_meas (n : A) (s t : ℝ) : Measurable (noise G n s t) :=
  (noiseMap _ _).continuous.measurable.comp (CommonWhite.draw_meas n)

theorem low_law (F : Realization G) (n : A) (hq : 1 ≤ q) :
    F.prob.toMeasure.map (noise G n 0 q) = ((G n).mesh.concrete hq).M.low q := by
  rw [(G n).same hq]
  exact F.low_law n (G n).orthonormal (G n).system (zero_le_one.trans hq)

end Grid

end Ordered.ScaleEvolution
end
