-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabPieces
public import Ordered.Proofs.SewnPathKernel
public import Ordered.Proofs.RingLoopPathsCollar

/-! Section 23. The retained paths, gaps and exterior vectors of an
annulus whose transfer is the interacting line operator. Also the return
from a joint density to its values on rectangles. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace Ordered.RingLoop.Paths
open Pressure SlabTransfer LineOperator SewnPath SlabTimes RingModes
open MeridianApprox MeridianApprox.FreeIntervals

section Rectangles
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {n : ℕ} {Y : Fin (n+1) → Type} [∀ l, MeasurableSpace (Y l)]
  {σ : ∀ l, Measure (Y l)} [∀ l, IsFiniteMeasure (σ l)] {i j : ∀ l, Y l → X}
  {K : Fin n → X × X → ℝ} {G : Fin n → SewnPath.Op μ} {A B : H μ}
  {U : ∀ l, Set (Y l) → SewnPath.Op μ} {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
  {x : Ω → ∀ l, Y l} {m : ℝ}

theorem rectangle_law (hu : Insertions σ i j U) (hg : ∀ l, Represents (K l) (G l))
    (hA : Positive A) (hB : Positive B) (hm : 0 < m) (hx : Measurable x)
    (h : Q.map x = SlabTransfer.density (Measure.pi σ)
      (fun y => SewnPath.weight i j A B K y / m)) : RectangleLaw Q x A B U G m := by
  intro E hE
  have hf : ∀ l, IsFiniteMeasure ((σ l).restrict (E l)) := fun _ => inferInstance
  have hr := SewnPath.rectangle hu hg hA hB hm E hE
  have he : x ⁻¹' univ.pi E = {ω | ∀ l, x ω l ∈ E l} := by
    ext ω
    simp
  rw [← h,Measure.map_apply hx (.univ_pi hE),he] at hr
  have hp := (SewnPath.propagate (fun l => hu l _ (hE l)) hg hB).1
  have hn : 0 ≤ (⟪A,compose (fun l => U l (E l)) G B⟫_ℂ).re := by
    rw [positive_inner hA hp,Complex.ofReal_re]
    exact ENNReal.toReal_nonneg
  rw [Measure.real,hr,ENNReal.toReal_ofReal (div_nonneg hn hm.le)]

end Rectangles

variable {N : ℕ} {R₀ b : ℝ} {P : Model N R₀ b} [NeZero (Module.finrank ℂ (Ring N))]
  {T : OU.Transform (pencil P) (ringBasis N)} {V : ℝ → Energy T.S}
  (D : Profile Ordered.RingModes.Noise.law (T.F.density V)) (tr : Traces) {R : ℝ}
  (Q : Annulus (H OU.μ) R tr)

/-- One interval of the doubled line. -/
def interval (hU : Q.U = T.F.U D) {a d : ℝ} (h : a < d) :
    SlabPieces.Interval Q (pairSlice T (rate P)) a d where
  K := twin ((lineWeights D tr R).k a d) ((lineWeights D tr R).k a d)
  op := twinOp (normal_mem D tr R h) (normal_mem D tr R h)
  matrix := twin_represents _ _ (normal_represents D tr R h) (normal_represents D tr R h)
  identify v := by
    refine (twin_apply _ _ (normal_represents D tr R h) (normal_represents D tr R h) v).trans ?_
    rw [Annulus.pair,Annulus.W,normalized,hU]
    rfl

variable {n : ℕ}

/-- All retained intervals and gaps with the two exterior vectors. -/
def pieces (hU : Q.U = T.F.U D) (hR : 0 < R) (hn : 0 < n) :
    SlabPieces.Pieces Two Q (pairSlice T (rate P)) n where
  paths l :=
    { toInterval := interval D tr Q hU (retained hR hn l).2.1
      σ := (lineWeights D tr R).double (start R l) (stop R l)
      nonzero := (lineWeights D tr R).double_nonzero (retained hR hn l).2.1
        (lineWeights_ne D tr R _ _)
      endpoints := (lineWeights D tr R).endpoints (retained hR hn l).2.1
      action := Weights.symmetry rate_mate (lineWeights_spun D tr R) (retained hR hn l).2.1
      measurable := Weights.actFirst_meas }
  gaps l := interval D tr Q hU (gap hR hn l).2.1
  A := (twist (μ := OU.μ)).symm (before Q n)
  B := (twist (μ := OU.μ)).symm (after Q n)
  left := (twist (μ := OU.μ)).apply_symm_apply _
  right := (twist (μ := OU.μ)).apply_symm_apply _

theorem times (hR : 0 < R) (hn : 0 < n) : Times (start R (n := n)) (stop R) :=
  ⟨fun l => (retained hR hn l).2.1,fun l => (gap hR hn l).2.1⟩

theorem before_function (hU : Q.U = T.F.U D) (hR : 0 < R) (hn : 0 < n)
    (X : System (T.F.U D 0 (leftCut R)) (T.F.U D 0 (leftCut R))) (hl : Q.left = X.vector) :
    Positive ((twist (μ := OU.μ)).symm (before Q n)) ∧
      amp ((twist (μ := OU.μ)).symm (before Q n)) =ᵐ[OU.μ.prod OU.μ]
        fold OU.μ ((lineWeights D tr R).k 0 (start R (0 : Fin (n+1)))) := by
  have h := left_function D tr R (cuts hR).1 (inside hR hn (0 : Fin (n+1))).1 X
  have he : before Q n = (Pressure.tensor
      ((tr.weight R (leftCut R) (start R (0 : Fin (n+1))) : ℂ) •
        T.F.U D (leftCut R) (start R (0 : Fin (n+1))))
      ((tr.weight R (leftCut R) (start R (0 : Fin (n+1))) : ℂ) •
        T.F.U D (leftCut R) (start R (0 : Fin (n+1))))).adjoint
      (scalar tr R 0 (leftCut R) • X.vector) := by
    rw [before,Annulus.pair,Annulus.W,normalized,Annulus.initial,hU,hl]
  rw [he]
  exact h

theorem after_function (hU : Q.U = T.F.U D) (hR : 0 < R) (hn : 0 < n)
    (X : System (T.F.U D (rightCut R) (halfTime R)) (T.F.U D (rightCut R) (halfTime R)).adjoint)
    (hr : Q.right = X.vector) :
    Positive ((twist (μ := OU.μ)).symm (after Q n)) ∧
      amp ((twist (μ := OU.μ)).symm (after Q n)) =ᵐ[OU.μ.prod OU.μ]
        fold OU.μ ((lineWeights D tr R).k (stop R (Fin.last n)) (halfTime R) ∘ Prod.swap) := by
  have h := right_function D tr R (inside hR hn (Fin.last n)).2.2 (cuts hR).2 X
  have he : after Q n = Pressure.tensor
      ((tr.weight R (stop R (Fin.last n)) (rightCut R) : ℂ) •
        T.F.U D (stop R (Fin.last n)) (rightCut R))
      ((tr.weight R (stop R (Fin.last n)) (rightCut R) : ℂ) •
        T.F.U D (stop R (Fin.last n)) (rightCut R))
      (scalar tr R (rightCut R) (halfTime R) • X.vector) := by
    rw [after,Annulus.pair,Annulus.W,normalized,Annulus.terminal,hU,hr]
  rw [he]
  exact h

end Ordered.RingLoop.Paths
end
