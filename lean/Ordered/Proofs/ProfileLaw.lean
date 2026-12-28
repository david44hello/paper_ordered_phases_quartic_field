-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileCurvature
public import Ordered.Proofs.Scale
public import Ordered.Proofs.CollarsTilt
public import Ordered.Proofs.Curvature

/-!
# Finite Wick laws and a common limit on both graph families

Sections 18 to 21 and 23 of the paper.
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

/-- Use one filter for both families. A neighborhood imposes a common
lower bound on mesh index and makes no choice of family. -/
def joint : Filter (ℕ × Bool) := Filter.comap Prod.fst atTop

theorem branch (s : Bool) : Tendsto (fun i : ℕ => (i,s)) atTop joint :=
  tendsto_comap_iff.mpr tendsto_id

instance : joint.NeBot := (branch false).neBot

instance : joint.IsCountablyGenerated := by unfold joint; infer_instance

def interlace (X Y : ℕ → Law) (i : ℕ × Bool) := if i.2 then Y i.1 else X i.1

/-- A conditional form of the fixed-scale inputs of §15. In particular
the large-scale limiting potentials and finite diagram limits are common
across both families. No full log integral limits are assumed. -/
def Matched (X Y : ℕ → Law) : Prop :=
  let Z := interlace X Y
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (m n c d : ℝ), 0 ≤ m ∧ 0 ≤ n ∧ 0 ≤ c ∧ 0 ≤ d ∧
      ∀ᶠ q in atTop, Nonempty (Scale.FixedScale joint μ (fun i => Fin (Z i).n)
        (fun i => (Z i).raw) (fun i => (Z i).graph.A₂) (fun i => (Z i).graph.A₃) q m n c d)

theorem Matched.common_limit {X Y : ℕ → Law} (h : Matched X Y) :
    ∃ b : ℝ, Tendsto (fun i => (X i).common) atTop (𝓝 b) ∧
      Tendsto (fun i => (Y i).common) atTop (𝓝 b) := by
  obtain ⟨Ω,_,μ,_,m,n,c,d,hm,hn,hc,hd,hq⟩ := h
  obtain ⟨b,hb⟩ := Scale.subtracted_limit hm hn hc hd hq
  exact ⟨b,hb.comp (branch false), hb.comp (branch true)⟩

theorem transport {X Y : ℕ → Bool → Law} {s : ℝ}
    (h : ∀ b, Matched (fun i => X i b) (fun i => Y i b))
    (hs : Tendsto (fun i => ((X i true).shift - (X i false).shift) -
      ((Y i true).shift - (Y i false).shift)) atTop (𝓝 s)) :
    Tendsto (fun i => ((X i true).localLog - (X i false).localLog) -
      ((Y i true).localLog - (Y i false).localLog)) atTop (𝓝 s) := by
  obtain ⟨b,hb,hb'⟩ := (h false).common_limit
  obtain ⟨a,ha,ha'⟩ := (h true).common_limit
  exact transport_of_pressure_differences_limit
    (fun i v => (X i v).localLog) (fun i v => (Y i v).localLog)
    (fun i v => (X i v).common) (fun i v => (Y i v).common)
    (fun i v => (X i v).shift) (fun i v => (Y i v).shift) b a s
    (fun i v => (X i v).difference) (fun i v => (Y i v).difference)
    hb hb' ha ha' hs

end Law
end Ordered.Profile
