-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesGaussian
public import Ordered.Proofs.ThermalLoop

/-!
# Realization of the finite loop normalization
The field is the
coordinate process with the unscaled Gaussian probability measure.
Cutoffs act on the longitude indices in the joint real basis.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Finset Thermal MeasureTheory Filter
open scoped Topology

namespace Model

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (g : Grid b R)

def cutSlice (l : ℕ) : Slice (Site n g.m) :=
  { P.S g with v := fun x => P.M.gridVariance g l (probe R x.1) }

def modes (N : ℕ) [NeZero N] :=
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  P.joint g (le_refl spatialConstant) N

abbrev Point (g : Grid b R) (n N : ℕ) := ZMod N × Site n g.m
abbrev Field (g : Grid b R) (n N : ℕ) := Point g n N → ℝ

variable {N : ℕ} [NeZero N]

def truncated (l : ℕ) (z : Point g n N) (x : Field g n N) : ℝ :=
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  (P.modes g N).test
    (fun p => if p.1.1.valMinAbs ∈ low l then (P.modes g N).v p z else 0) x

def cutField (l : ℕ) (x : Field g n N) (t : Fin N) (i : Site n g.m) :=
  P.truncated g l (ZMod.finEquiv N t,i) x

theorem continuous_truncated (l : ℕ) (z : Point g n N) : Continuous (P.truncated g l z) := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  exact (P.modes g N).test_cont _

omit [NeZero N] in
theorem continuous_action (S : Slice (Site n g.m))
    (field : Field g n N → Fin N → Site n g.m → ℝ)
    (h : ∀ t i, Continuous fun x => field x t i) :
    Continuous (fun x => S.wickAction g.e (field x)) := by
  unfold Slice.wickAction Longitude.site wick₄ wick₂
  fun_prop

def interaction (N : ℕ) [NeZero N] : Interaction where
  Ω := Field g n N
  μ := P.law g N
  V x := (P.S g).wickAction g.e (readField x)
  cut l x := (P.cutSlice g l).wickAction g.e (P.cutField g l x)
  measurable := (continuous_action g _ readField
    (fun t i => continuous_apply (ZMod.finEquiv N t,i))).measurable
  cut_measurable l := (continuous_action g _ (P.cutField g l)
    (fun t i => P.continuous_truncated g l (ZMod.finEquiv N t,i))).measurable

def realization (N : ℕ) [NeZero N] :
    Realization (P.S g) g.e N (P.interaction g N) where
  field := readField
  wick := ae_of_all _ fun _ => rfl

theorem cut_full {l : ℕ} (hl : basic g.m ⊆ low l) (x : Field g n N) :
    P.cutField g l x = readField x := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  funext t i
  let A := P.modes g N
  let z : Point g n N := (ZMod.finEquiv N t, i)
  change (∑ p, (if p.1.1.valMinAbs ∈ low l then A.v p z else 0) * A.coeff x p) = x z
  conv_rhs => rw [← A.reconstruct x z]
  apply sum_congr rfl
  intro p _
  rw [ite_eq_left (hl (signed_mem _)),mul_comm]

theorem cutSlice_full {l : ℕ} (hl : basic g.m ⊆ low l) : P.cutSlice g l = P.S g := by
  have he : (fun x : Site n g.m => P.M.gridVariance g l (probe R x.1)) = (P.S g).v := by
    funext x
    change (∑ k ∈ low l, if k ∈ basic g.m then P.M.gridLine g k 0 (probe R x.1) (probe R x.1)
      else 0) = ∑ k ∈ basic g.m, P.M.gridLine g k 0 (probe R x.1) (probe R x.1)
    rw [← Finset.sum_filter, filter_mem_eq_inter, Finset.inter_eq_right.mpr hl]
  rw [cutSlice,he]

theorem cutoff (N : ℕ) [NeZero N] (x : (P.interaction g N).Ω) :
    (P.interaction g N).V x = (P.interaction g N).cutoffValue x := by
  apply Eq.symm
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop g.m] with l hl
  have hs : basic g.m ⊆ low l := by
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_basic.mp hk
    have hh : l < 16^l := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by norm_num : 2 ≤ 16) l)
    rw [mem_low, abs_le]
    omega
  change (P.S g).wickAction g.e (readField (N := N) (I := Site n g.m) x) =
    (P.cutSlice g l).wickAction g.e (P.cutField g (N := N) l x)
  rw [P.cutSlice_full g hs]
  exact congrArg ((P.S g).wickAction g.e) (P.cut_full g hs (N := N) x).symm

def integral (N : ℕ) [NeZero N] :=
  latticeZ P.M.band g (P.factor g) (P.realization g N)

theorem endpoint {B : ℝ} (hB : spatialConstant ≤ B)
    {l r : Site n g.m → ℝ} {L : Site n g.m → Site n g.m → ℝ}
    (A : TimeAction N g.e (P.S g).weight l L) (start : Site n g.m → ℝ)
    (hL : L = (P.space g hB).lap) (hl : l = (P.S g).L) (hr : r = P.bareMass g) :
    A.Z start r 1 = P.integral g N := by
  subst L
  exact P.law_endpoint g hB A start hl hr

section Bridge

variable {c : Uniform} [NeZero g.N] [NeZero (2*g.N)]

/-- The thermal endpoint comparison requires only identification of the
three physical inputs. The two normalizations are proved simultaneously. -/
theorem endpoints (hB : spatialConstant ≤ c.C₀)
    (u : GraphData g.N g.e b (P.S g).weight c)
    (hs : u.space = P.space g hB) (hl : u.lam = (P.S g).L) (hr : u.r = P.bareMass g) :
    u.Z_b 1 = P.integral g g.N ∧ u.Z_2b 1 = P.integral g (2*g.N) :=
  ⟨P.endpoint g hB u.first u.start (by rw [hs]) hl hr,
    P.endpoint g hB u.second u.start (by rw [hs]) hl hr⟩

theorem discrete_bound (hB : spatialConstant ≤ c.C₀)
    (u : Discrete g.N g.e b (P.S g).weight c)
    (hs : u.space = P.space g hB) (hl : u.lam = (P.S g).L) (hr : u.r = P.bareMass g) :
    2 * log (P.integral g g.N) - log (P.integral g (2*g.N)) ∈
      Set.Icc 0 (c.cost * (4*π*R^2)) := by
  obtain ⟨hz,hz'⟩ := P.endpoints g hB u.toGraphData hs hl hr
  have ha : ∑ i, (P.S g).weight i = 4*π*R^2 :=
    grid_area P.pos (by have := P.rings; omega) g P.M P.weights
  rw [← hz, ← hz', ← ha]
  exact u.estimate

theorem onMesh (hB : spatialConstant ≤ c.C₀)
    (u : Geometry g.N g.e b (P.S g).weight c)
    (hzhao : u.zhao) (hc : u.SpinData hzhao)
    (hs : u.space = P.space g hB) (hl : u.lam = (P.S g).L) (hr : u.r = P.bareMass g) :
    OnMesh c g P.data P.M (P.integral g g.N) (P.integral g (2*g.N)) := by
  obtain ⟨hz,hz'⟩ := P.endpoints g hB (u.dataOfPlanes hzhao) hs hl hr
  refine ⟨u,hzhao,hc,⟨P.radius,P.rings,P.weights,hB,hs⟩,hl,?_,1,one_pos,?_,?_⟩
  · intro i
    rw [hr]
    exact P.mass_match g i
  · rw [one_pow,one_mul]; exact hz
  · rw [one_pow,one_mul]; exact hz'

end Bridge

end Model

end Ordered.RingModes
