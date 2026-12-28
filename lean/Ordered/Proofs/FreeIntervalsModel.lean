-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsOrdinary
public import Ordered.Proofs.FreeIntervalsSegments

/-! §§22–23. Feed the ordinary real-rotation calculation to the existing
upper-triangle reflection test. Side and cross arguments have their own
orientations, so this adapter does not assume Mesh.FreeProcess. -/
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
variable {F : Flow S ν} (G : F.GaussianReadings) (A : Localized S)
  {e : OrthonormalBasis (Index E) ℂ E} (hr : S.Realizes e)
  {a b κ : ℝ} (M : Mesh S) (W : Window) (hb : 0 < b)

theorem markov (F : Flow S ν) (M : Mesh S) (W : Window) (hb : 0 < b)
    (Y : Fin M.n → S.Half) (k : ℕ) (r : ℝ) :
    Link.Markov ν (F.rotated (schedule M W hb k) r) (M.path W hb Y k r) := by
  apply FreeChain.markov
  rw [M.path_jumps,jumps]
  exact F.freeChain _ r

include G A hr in
theorem tests (hk : |κ| < W.r) :
    M.PolynomialTests (hk.trans W.lt) hb := by
  apply M.of_wick
  intro Y f k _
  obtain ⟨l,hl⟩ := M.splits W hb Y k
  obtain ⟨d⟩ := Slice.coding l f
  obtain ⟨D,md,sd,bd,cd,nd,σ,hσ,C,hC⟩ := A d.n d.label
  let L := schedule M W hb k
  let t := fun i => Part.time L (d.time i)
  let s := C.smears P t
  let v : s.Speeds :=
    ⟨fun i => Part.speed L P (d.time i),fun i j => Part.bound L P _ _⟩
  let B₀ := B S d.label
  obtain ⟨m,T,hT⟩ := d.R.expansion
  refine M.upper_wick W hb hk Y f k σ s (opposite v)
    (T.powers _ (v.side_analytic σ B₀)).wick ?_
  intro r i j hij
  let x := F.rotated L r
  have hm := F.markov M W hb Y k r
  have he := d.R.upper (d.reads ν x (hl r)) hm i j hij
  have hg : Expansion.Ordinary ν (d.mirror x) (d.obs x)
      (v.same σ B₀ (-r)) (v.same σ B₀ r)
      (Matrix.of fun i j => (opposite v).ordinary σ i j r) :=
    ordinary σ G d.label C t v hC r
  rw [← v.side_rotated σ B₀ r,← v.side_reflected σ B₀ r] at hg
  rw [M.expectation W hb Y k r hr hm,integral_congr_ae he]
  have hw := T.ordinary_wick (v.side_analytic σ B₀) hg i j
  simp_rw [hT] at hw
  exact hw

include G A hr in
theorem model : BlockModel (subspace S.J) M.duration P.radius (M.transfer zero_shift) :=
  M.blockModel hr one_pos fun _ hk =>
    tests G A hr M (Window.around hk) one_pos (Window.covers hk)

variable {V : ℝ → Energy S}

include G A hr in
theorem sampled_model (V : ℝ → Energy S) (h : a < b) (i : ℕ) :
    BlockModel (subspace S.J) (b-a) P.radius (Mesh.product V a (sub_pos.mpr h) i) := by
  have hm := model G A hr (Mesh.sampled V a (sub_pos.mpr h) i)
  rw [Mesh.sampled_duration] at hm
  exact hm

include G A hr in
theorem invariant (D : Profile ν (F.density V)) (h : a < b) (r : ℝ) :
    Commute (F.U D a b) (rotateOp S.J r) := by
  have hc := (F.convergence D h).2
  refine tendsto_nhds_unique ((hc.mul_const (rotateOp S.J r)).congr' ?_)
    (hc.const_mul (rotateOp S.J r))
  exact Eventually.of_forall fun i =>
    (sector_commute S.J e (sampled_model G A hr V h i) r).eq

namespace Regular

variable (D : F.Regular V) {R : ℝ} {T : Traces}

/-- The remaining periodic data use the constructed ordinary transfers. -/
structure Collars (D : F.Regular V) (R : ℝ) (T : Traces) where
  left : Pair (H μ) (H μ)
  right : Pair (H μ) (H μ)
  left_kernel : CollarKernel (F.U D.profile 0 (leftCut R)) left
  right_kernel : CollarKernel (F.U D.profile (rightCut R) (halfTime R)) right
  sew : let K := F.U D.profile (leftCut R) (rightCut R)
        ⟪left, Pressure.tensor K K right⟫_ℂ = (T.loop : ℂ)

/-- Direct physical adapter with the cross orientation determined by
the reflected coordinates. -/
def input (G : F.GaussianReadings) (A : Localized S) (hr : S.Realizes e)
    (hR : P.radius = R) (ht : D.ConstantTrace R T) (C : D.Collars R T) :
    LoopInput (H μ) R T (rotateOp S.J) where
  U := F.U D.profile
  diag a _ := F.diag D.profile a
  split _ _ _ _ h k _ := F.split D.profile h k
  segments _ _ ha h hb := D.segments ht ha h hb
  invariant _ _ _ h _ := Flow.invariant G A hr D.profile h
  blocks a b _ h _ := by
    refine ⟨_,(F.convergence D.profile h).2,fun i => ?_⟩
    have he := sampled_model G A hr V h i
    rw [hR] at he
    exact he
  left := C.left
  right := C.right
  left_kernel := C.left_kernel
  right_kernel := C.right_kernel
  sew := C.sew

end Regular
end Flow

end Ordered.MeridianApprox.FreeIntervals
end
