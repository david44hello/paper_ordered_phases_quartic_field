-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileCurvature
public import Ordered.Proofs.ScalePressureGrids

/-!
# Finite Wick laws and a common limit on both graph families

Compare pressures through the physical free grids and derive every fixed-scale term.
-/

@[expose] public section
noncomputable section

namespace Ordered.Profile

open Filter Topology MeasureTheory Set

open Ordered.Collars Ordered.Curvature Ordered.Pressure

/-- A finite graph carrying a local prescription, with site volume
already in the metric in which the integration takes place. -/
structure Law where
  n : ℕ
  G : Grid (Fin n)
  probability : IsProbabilityMeasure G.μ
  rows : Fin n → LocalRows
  k : Fin n → ℝ
  b : Fin n → ℝ
  pos : ∀ i, 0 < k i

def collect {ι : Type} (K : ι → LocalRows) : Rows ι :=
  ⟨fun i => (K i).γ,fun i => (K i).j,fun i => (K i).h,fun i => (K i).t⟩

namespace Law

variable (D : Law)

def res := D.G.residual (collect D.rows) D.k D.b
def raw := D.G.F D.k D.res
def graph := D.G.graph D.k D.res
def common := D.G.compact D.k D.res
def localLog := D.G.localPressure (collect D.rows) D.k D.b
def scalar (i : Fin D.n) :=
  scalarTransport (D.rows i) (graphRows D.G.w D.G.C i) (D.k i) (D.b i)
def shift := ∑ i, D.G.w i * D.scalar i

theorem positive : 0 < D.G.Z D.k D.res := by
  let := D.probability
  exact D.G.partition_pos _ _ D.pos

theorem residual_eq :
    D.res = graphResidual D.G.w D.G.C D.rows D.k D.b := by
  funext i
  simp only [res,Grid.residual,Grid.adjusted,Grid.correction,
    Grid.delta,collect,Grid.cube,graphResidual,mul_assoc]
  ring

theorem row_eq (i : Fin D.n) :
    D.G.rowScalar (collect D.rows) D.k D.b i = D.scalar i := by
  simp only [Grid.rowScalar,Collars.scalar,Grid.delta,Grid.rows,collect,scalar,
    scalarTransport,graphRows,Scale.triangle,mul_assoc]

theorem local_eq : D.localLog = localSubtractedLogIntegral D.G.μ D.G.w D.rows D.k D.b := by
  simp only [localLog,Grid.localPressure,Grid.localAction,Scale.single,Scale.wick,collect,
    vacuum,localSubtractedLogIntegral,localAction,localVacuumSum,localVacuumDensity,
    localInteractionDensity,wick2,wick4,Bool.false_eq_true,ite_false,ite_true]

theorem difference : D.localLog - D.common = D.shift := by
  unfold localLog common res
  rw [D.G.local_eq _ _ _ D.positive,add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => congrArg (D.G.w i * ·) (D.row_eq i)

theorem common_eq : D.common =
    commonSubtractedLogIntegral D.G.μ D.G.w D.G.C D.k
      (graphResidual D.G.w D.G.C D.rows D.k D.b) := by
  have ha (X : Fin D.n → ℝ) : D.G.action D.k D.res X =
      commonU D.G.w D.G.C D.k D.res X + commonW D.G.w D.G.C D.k X := by
    rw [Grid.action_eq]
    simp only [Grid.graph,Scale.Graph.U,Scale.Graph.W,Scale.Graph.site,Scale.Graph.wCoeff,
      Scale.wick,Scale.single,Scale.pair,Bool.false_eq_true,ite_false,ite_true,
      commonU,commonW,wick2,wick4,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← D.residual_eq]
  simp only [common,Grid.compact,Grid.F,Grid.Z,Grid.weightFn,ha,Grid.graph,
    Scale.Graph.A₂,Scale.Graph.A₃,Scale.Graph.a₂,Scale.Graph.a₃,Scale.pair,Scale.triple,
    Scale.triangle, commonSubtractedLogIntegral,commonA2,commonA3,mul_assoc]

/-- The physical graph and the free law are in the existing finite coordinates.
The reference kernel, quartic and residual in graph include both vertices
of the residual correction, even outside the support of a profile change. -/
structure OnMesh {X : Type} [MeasurableSpace X] (ν : Measure X) (d a b : ℝ) where
  data : ScaleEvolution.Physical.Data (Fin D.n) d a b
  cells : Charts.Cells ν data.G
  reference : D.graph = data.graph
  gaussian : D.G.μ = (data.concrete (le_refl (1:ℝ))).M.normal
    ((data.concrete (le_refl (1:ℝ))).M.r 0)

namespace OnMesh
variable {D} {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {d a b : ℝ} (H : D.OnMesh ν d a b)

def grid : ScaleEvolution.Grid ν d a b := ⟨Fin D.n,H.data,H.cells⟩

omit [IsFiniteMeasure ν] in
theorem raw_eq : D.raw = (H.data.concrete (le_refl (1:ℝ))).fullLog := by
  unfold raw Collars.Grid.F Collars.Grid.Z ScaleEvolution.Concrete.fullLog
  rw [H.gaussian]
  refine congrArg Real.log (integral_congr_ae (ae_of_all _ fun x => ?_))
  unfold Collars.Grid.weightFn
  rw [Collars.Grid.action_eq]
  change Real.exp (-(D.graph.U (fun i z => z i) x + D.graph.W (fun i z => z i) x)) = _
  rw [H.reference]
  rfl

omit [IsFiniteMeasure ν] in
theorem common_eq : D.common = H.grid.subtracted := by
  change D.raw - 12 * D.graph.A₂ + 288 * D.graph.A₃ = _
  rw [H.raw_eq,H.reference]
  rfl

end OnMesh

/-- Free approximation data. No scale process, pressure or diagram
convergence is required in this input. -/
structure Alignment (X Y : ℕ → Law) where
  space : Type
  [meas : MeasurableSpace space]
  ν : Measure space
  [finite : IsFiniteMeasure ν]
  d : ℝ
  a : ℝ
  b : ℝ
  first : ∀ n, (X n).OnMesh ν d a b
  second : ∀ n, (Y n).OnMesh ν d a b
  P : ℝ → space × space → ℝ
  lam : space → ℝ
  m : space → ℝ
  measurable_k : Measurable lam
  measurable_m : Measurable m
  left : ScaleEvolution.Grid.Free (fun n => (first n).grid) P lam m
  right : ScaleEvolution.Grid.Free (fun n => (second n).grid) P lam m

attribute [instance] Alignment.meas Alignment.finite

def Matched (X Y : ℕ → Law) := Nonempty (Alignment X Y)

theorem Matched.common_limit {X Y : ℕ → Law} (h : Matched X Y) (T : ScaleEvolution.Calculus) :
    ∃ b : ℝ, Tendsto (fun i => (X i).common) atTop (𝓝 b) ∧
      Tendsto (fun i => (Y i).common) atTop (𝓝 b) := by
  obtain ⟨A⟩ := h
  obtain ⟨z,hx,hy⟩ := ScaleEvolution.Grid.common_pressure A.left A.right
    A.measurable_k A.measurable_m T
  exact ⟨z,hx.congr' (Eventually.of_forall fun n => (A.first n).common_eq.symm),
    hy.congr' (Eventually.of_forall fun n => (A.second n).common_eq.symm)⟩

theorem transport (T : ScaleEvolution.Calculus) {X Y : ℕ → Bool → Law} {s : ℝ}
    (h : ∀ b, Matched (fun i => X i b) (fun i => Y i b))
    (hs : Tendsto (fun i => ((X i true).shift - (X i false).shift) -
      ((Y i true).shift - (Y i false).shift)) atTop (𝓝 s)) :
    Tendsto (fun i => ((X i true).localLog - (X i false).localLog) -
      ((Y i true).localLog - (Y i false).localLog)) atTop (𝓝 s) := by
  obtain ⟨b,hb,hb'⟩ := (h false).common_limit T
  obtain ⟨a,ha,ha'⟩ := (h true).common_limit T
  exact transport_of_pressure_differences_limit
    (fun i v => (X i v).localLog) (fun i v => (Y i v).localLog)
    (fun i v => (X i v).common) (fun i v => (Y i v).common)
    (fun i v => (X i v).shift) (fun i v => (Y i v).shift) b a s
    (fun i v => (X i v).difference) (fun i v => (Y i v).difference)
    hb hb' ha ha' hs

end Law
end Ordered.Profile
