-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinField
public import Ordered.Proofs.ThermalVarying
public import Ordered.Proofs.ThermalDiscrete

/-! Apply the physical comparison to the two time periods and to a
general varying-mass family. The heat, skeleton and trace theorems are
used only through their existing interfaces. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open Ordered.FiniteParts

variable {I : Type} [Fintype I] [DecidableEq I]
  {w k : I → ℝ} {L : I → I → ℝ} {k₀ k₁ a₀ : ℝ}

/-- One reference family is used for the whole interpolation. Its
endpoint identification is an interface to the skeleton construction. -/
structure ReferenceData (w k r : I → ℝ) (L Γ : I → I → ℝ) (k₀ k₁ a₀ : ℝ) where
  identify : Γ = pair w k r L
  input : Inputs w k r L k₀ k₁ a₀

section Time
variable {N : ℕ} [NeZero N] {ε : ℝ}

/-- TimeAction.G is the entire target pair. Only the diagonal is read
by PositiveField. -/
def timeField (t : TimeAction N ε w k L) (d r : I → ℝ) (s : ℝ)
    {ref : ZMod N × I → ℝ} {Γ : (ZMod N × I) → (ZMod N × I) → ℝ}
    (hr : ∀ i, ref i - TimeAction.segment N d r s i ∈ Icc 0 a₀)
    (h : ReferenceData (prodWeight N ε w) (fun z => k z.2) ref (prodLapMat N ε L) Γ k₀ k₁ a₀) :
    PositiveField (prodWeight N ε w) (fun z => k z.2) ref (prodLapMat N ε L)
      Γ (t.G d r s) k₀ k₁ a₀ :=
  make (fun z => mul_pos t.step (t.vol z.2))
    (prodLapMat_is_GraphLaplacian t.length t.spatial) (fun z => t.coupling z.2)
    hr h.identify (fun i => congrFun (congrFun (time_G t d r s) i) i) h.input

variable [NeZero (2*N)] {b : ℝ} {c : Uniform} (u : GraphData N ε b w c)

def periodMass (J : ℕ) [NeZero J] :=
  prodRefBareMass J ε w u.lam (TimeWalk.heat ε) u.space.kernel c.v'

theorem ranges {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (i : I) (t : ZMod N) (v : ZMod (2*N)) :
    periodMass u N (t,i) - TimeAction.segment N u.start u.r s (t,i) ∈ Icc 0 c.a₀ ∧
    periodMass u (2*N) (v,i) - TimeAction.segment (2*N) u.start u.r s (v,i) ∈ Icc 0 c.a₀ := by
  have hpos := (u.hlam_min_pos.le.trans (u.hlam_lo i)).trans (u.hlam_hi i)
  have h := fr_thermal_reference_choices (v_info := c.v_info) (v_low := c.v_low)
    u.hf u.space.heat (fun j => u.hlam_min_pos.le.trans (u.hlam_lo j))
    u.hlam_hi hpos u.hv₀ u.hr_diff
  obtain ⟨_,_,_,_,_,_,_,hz⟩ := h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hz s hs t v i
  exact ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩

/-- No interpolation parameter s occurs in the remaining two inputs. -/
structure Periods where
  first : ReferenceData (prodWeight N ε w) (fun z => u.lam z.2)
    (periodMass u N) (prodLapMat N ε u.space.lap) (u.Γ_b_vp_fam 1) c.lam_min c.lam_max c.a₀
  second : ReferenceData (prodWeight (2*N) ε w) (fun z => u.lam z.2)
    (periodMass u (2*N)) (prodLapMat (2*N) ε u.space.lap) (u.Γ_2b_vp_fam 1)
    c.lam_min c.lam_max c.a₀

variable {u}

def Periods.field (d : Periods u) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    u.compareAt (TimeWalk.heat (N := N) ε) (u.Γ_b_vp_fam 1) (u.G_b s) :=
  timeField u.first u.start u.r s (fun i => (ranges u hs i.2 i.1 0).1) d.first

def Periods.field' (d : Periods u) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    u.compareAt (TimeWalk.heat (N := 2*N) ε) (u.Γ_2b_vp_fam 1) (u.G_2b s) :=
  timeField u.second u.start u.r s (fun i => (ranges u hs i.2 0 i.1).2) d.second

/-- Supply the two spin fields to Discrete. The independent trace
assumptions are unchanged. -/
def Periods.discrete (d : Periods u)
    (href : 2 * Real.log (u.Z_b 0) - Real.log (u.Z_2b 0) ≤ 2 * u.I_YZ_v)
    (hphys : 0 ≤ 2 * Real.log (u.Z_b 1) - Real.log (u.Z_2b 1)) :
    Discrete N ε b w c where
  toGraphData := u
  htrace_ref := href
  htrace_phys := hphys
  field s hs _ := d.field s (Ioo_subset_Icc_self hs)
  field' s hs _ := d.field' s (Ioo_subset_Icc_self hs)

end Time

section Varying
open Ordered.Thermal.Varying
variable {M : QuarticGibbsModel I} {p : ℝ → I → I → ℝ} {A K c D F : ℝ}

/-- Full varying-coupling input on a Laplacian kinetic gas. The
centering diagonal need not be zero. -/
def varyingSpin (hp : MarkovHeatSemigroup M.ω L p A)
    (he : M.E_kin = Kinetic.energy M.ω L)
    (h₀ : 0 < k₀) (h₁ : ∀ i, k₀ ≤ M.k i) (h₂ : ∀ i, M.k i ≤ K) (hc : 0 ≤ c)
    (hγ : ∀ i, |freeResolvent p 1 i i - M.γ i| ≤ F)
    (Γ : ℝ → I → I → ℝ)
    (hi : ∀ i j, Γ 0 i j = freeResolvent p (mass A K c D) i j)
    (ht : ∀ i j, ContinuousOn (fun t => Γ t i j) (Icc 0 1))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, SkeletonPairEquation M.ω L
      (refBareMass M.ω (freeResolvent p (mass A K c D)) (mass A K c D)
        (fun z => t * M.k z) (fun _ => 0)) (fun z => t * M.k z) c (Γ t))
    (data : ReferenceData M.ω M.k (bare M.ω M.k p (mass A K c D))
      L (Γ 1) k₀ K (span A K c D)) : Spin M L p A K k₀ c D F where
  heat := hp
  positive := h₀
  lower := h₁
  upper := h₂
  coeff := hc
  center := hγ
  Γ := Γ
  init := hi
  cont := ht
  skeleton := hs
  field u hr := make hp.hω hp.hL M.hk_pos hr data.identify
    (fun i => (secondMoment_eq hp.hL he u i).symm) data.input

end Varying

end Ordered.PhysicalSpin
end
