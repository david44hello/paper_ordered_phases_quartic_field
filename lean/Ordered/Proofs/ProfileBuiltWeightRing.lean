-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlow
public import Ordered.Proofs.ProfileBuiltWeightGauss

/-! One heat semigroup for the ring graph, with a numerical heat bound. The compact covariance is its resolvent, and the free law satisfies the Wick rule. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built.WeightRing
open Collars Curvature Pressure Annular Thermal Thermal.Varying Charts Charts.Latitude RingModes Longitude

variable {n : ℕ} {R : ℝ} (P : Model n R (Collars.period R)) (g : Longitude.Grid (Collars.period R) R)
    [NeZero g.N] [NeZero g.m]

theorem location_eq (i : Model.IndexAt n g) :
    Model.location g g.N i = Model.reindex n g i := by
  refine Prod.ext ?_ rfl
  change ZMod.finEquiv g.N i.1 = (i.1.val : ZMod g.N)
  rw [← fin_val i.1,ZMod.natCast_zmod_val]

theorem location_bijective : Function.Bijective (Model.location (n := n) g g.N) := by
  have : (Model.location (n := n) g g.N) = Model.reindex n g := funext (location_eq g)
  rw [this]
  exact (Model.reindex n g).bijective

/-- The mode sum of the full covariance, without a cutoff. -/
theorem compact_modes (i j : Model.IndexAt n g) :
    P.compactCov g i j = ∑ p, (P.modes g g.N).v p (Model.location g g.N i) *
      (P.modes g g.N).v p (Model.location g g.N j) / P.jointValue g p := by
  have hs : basic g.m ⊆ low g.m := by
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_basic.mp hk
    have hh : g.m < 16^g.m := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by norm_num : 2 ≤ 16) g.m)
    rw [mem_low, abs_le]
    omega
  unfold Model.compactCov Model.cov Model.masked
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := hs (signed_mem p.1.1)
  dsimp only
  rw [ite_eq_left h,ite_eq_left h]

theorem compact_free (hN : 2 ≤ g.N) (hb : 1 ≤ Collars.period R) (i j : Model.IndexAt n g) :
    P.compactCov g i j = freeResolvent (P.time g) 1 i j := by
  classical
  let A := P.modes g g.N
  let u (p : Index n g.m × ZMod g.N) (x : Model.IndexAt n g) := A.v p (Model.reindex n g x)
  have hh := P.heat g hN hb
  have he (p) (x) : matAct (P.variableLap g) (u p) x = (P.jointValue g p - 1) * u p x := by
    have h := A.eig p (Model.reindex n g x)
    have hs : matAct (P.variableLap g) (u p) x = matAct (prodLapMat g.N g.e
        (P.space g (le_refl spatialConstant)).lap) (A.v p) (Model.reindex n g x) :=
      (Model.reindex n g).sum_comp (fun z => prodLapMat g.N g.e
        (P.space g (le_refl spatialConstant)).lap (Model.reindex n g x) z * A.v p z)
    rw [hs]
    change A.v p (Model.reindex n g x) + _ = P.jointValue g p * A.v p (Model.reindex n g x) at h
    change _ = (P.jointValue g p - 1) * A.v p (Model.reindex n g x)
    linarith
  have hd (p) : 0 < P.jointValue g p := A.hd p
  have hc (p) (x) : ∑ y, P.volumeCell g y * freeResolvent (P.time g) 1 x y * u p y =
      u p x / P.jointValue g p := by
    have h := freeResolvent_left_inv hh zero_lt_one (u p) x
    rw [eq_div_iff (hd p).ne',← h,Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [he]
    ring
  have hf (y : Model.IndexAt n g) : ∑ p, u p y * u p j =
      if y = j then (P.volumeCell g y)⁻¹ else 0 := by
    have h := A.full (Model.reindex n g y) (Model.reindex n g j)
    simp only [(Model.reindex n g).injective.eq_iff] at h
    refine h.trans ?_
    split_ifs <;> rfl
  rw [compact_modes]
  simp only [location_eq]
  calc
    _ = ∑ p, (∑ y, P.volumeCell g y * freeResolvent (P.time g) 1 i y * u p y) * u p j := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hc]
      exact mul_div_right_comm _ _ _
    _ = ∑ y, P.volumeCell g y * freeResolvent (P.time g) 1 i y * ∑ p, u p y * u p j := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [hf,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      have := P.volume_positive g j
      field_simp

theorem graph_wick : Scale.WickRule (P.graph g).μ (P.graph g).C (fun i x => x i) := by
  have h := WeightGauss.wick_modes (P.modes g g.N)
    (fun i : Fin (Model.Count n g) => Model.location g g.N ((Model.index n g).symm i))
  have hm := Model.encode_meas n g
  refine (WeightGauss.wick_map hm (fun i => measurable_pi_apply i)).mpr ?_
  have hC : (P.graph g).C = fun i j => ∑ p, (P.modes g g.N).v p
      (Model.location g g.N ((Model.index n g).symm i)) * (P.modes g g.N).v p
      (Model.location g g.N ((Model.index n g).symm j)) / P.jointValue g p := by
    funext i j
    exact compact_modes P g _ _
  rw [hC]
  exact h

/-- The generator and its heat kernel in the labels of the graph. -/
def generator (i j : Fin (Model.Count n g)) :=
  P.variableLap g ((Model.index n g).symm i) ((Model.index n g).symm j)
def heat (s : ℝ) (i j : Fin (Model.Count n g)) :=
  P.time g s ((Model.index n g).symm i) ((Model.index n g).symm j)

theorem graph_heat (hN : 2 ≤ g.N) (hb : 1 ≤ Collars.period R) :
    MarkovHeatSemigroup (P.graph g).w (generator P g) (heat P g) (4*16*spatialConstant) :=
  transport (P.heat g hN hb) (Model.index n g).symm

theorem graph_free (hN : 2 ≤ g.N) (hb : 1 ≤ Collars.period R) (i j : Fin (Model.Count n g)) :
    (P.graph g).C i j = freeResolvent (heat P g) 1 i j :=
  compact_free P g hN hb _ _

/-- The generator on functions of time is the second difference of the circle. -/
theorem generator_time (U : ZMod g.N → ℝ) (i : Fin (Model.Count n g)) :
    let t := (Model.reindex n g ((Model.index n g).symm i)).1
    matAct (generator P g) (fun j => U (Model.reindex n g ((Model.index n g).symm j)).1) i =
      (2*U t - U (t+1) - U (t-1)) / g.e^2 := by
  classical
  intro t
  let y := (Model.reindex n g ((Model.index n g).symm i)).2
  have h₁ : matAct (generator P g) (fun j => U (Model.reindex n g ((Model.index n g).symm j)).1) i =
      ∑ z : ZMod g.N × Model.Site n g.m, prodLapMat g.N g.e
        (P.space g (le_refl spatialConstant)).lap (t,y) z * U z.1 :=
    ((Model.index n g).symm.trans (Model.reindex n g)).sum_comp (fun z => prodLapMat g.N g.e
        (P.space g (le_refl spatialConstant)).lap (t,y) z * U z.1)
  rw [h₁,Fintype.sum_prod_type]
  have hr := (P.space g (le_refl spatialConstant)).heat.hLx.row_sum_zero y
  have h₂ (s : ZMod g.N) : ∑ z : Model.Site n g.m, prodLapMat g.N g.e
      (P.space g (le_refl spatialConstant)).lap (t,y) (s,z) * U s = timeLapMat g.N g.e t s * U s := by
    rw [← Finset.sum_mul]
    congr 1
    unfold prodLapMat
    dsimp only
    rw [Finset.sum_add_distrib]
    by_cases h : t = s
    · simp only [h,ite_true,hr,zero_add,Finset.sum_ite_eq,Finset.mem_univ]
    · simp only [h,ite_false,Finset.sum_const_zero,zero_add,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [h₂]
  unfold timeLapMat
  simp only [div_mul_eq_mul_div,← Finset.sum_div,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    one_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end Ordered.Profile.Built.WeightRing
end
