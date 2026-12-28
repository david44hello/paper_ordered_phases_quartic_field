-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileRingPeriod

/-! The free law of the ring graph on its own labels: the compact covariance is
the resolvent at mass one of a Markov heat kernel with one bound for every
radius, ring count and mesh, and the Gaussian measure is its normalized density. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace Ordered.RingModes
open Thermal Thermal.Varying Longitude Charts.Latitude

section General
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- The inverse of 1+L in an orthonormal eigenbasis is the heat resolvent. -/
theorem Modes.spins_resolvent [DecidableEq I] [DecidableEq K]
    {w : I → ℝ} {L : I → I → ℝ} {d : K → ℝ} (A : Modes w L d) {p : ℝ → I → I → ℝ} {a : ℝ}
    (hp : MarkovHeatSemigroup w L p a) (x y : I) :
    ∑ k, A.v k x * A.v k y / d k = freeResolvent p 1 x y := by
  let φ := fun i => ∑ k, A.v k i * A.v k y / d k
  have he (i) : matAct L φ i + 1 * φ i = if i = y then (w i)⁻¹ else 0 := by
    have h1 : matAct L φ i = ∑ k, matAct L (A.v k) i * (A.v k y / d k) := by
      simp only [matAct, φ, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
    rw [h1, one_mul, ← A.full i y, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hd := (A.hd k).ne'
    calc
      _ = (A.v k i + matAct L (A.v k) i) * (A.v k y / d k) := by ring
      _ = d k * A.v k i * (A.v k y / d k) := by rw [A.eig k i]
      _ = _ := by field_simp
  have h := freeResolvent_left_inv hp one_pos φ x
  simp_rw [he] at h
  rw [Finset.sum_eq_single y] at h
  · rw [ite_eq_left rfl, mul_comm (w y), mul_assoc, mul_inv_cancel₀ (A.hw y).ne', mul_one] at h
    exact h.symm
  · intro z _ hz; rw [ite_eq_right hz, mul_zero]
  · intro hy; exact absurd (Finset.mem_univ y) hy

theorem spins_transport (e : J ≃ I) (w : I → ℝ) (L : I → I → ℝ) (x : I → ℝ) :
    freeDensity (fun j => w (e j)) (fun i j => L (e i) (e j)) (fun j => x (e j)) =
      freeDensity w L x := by
  unfold freeDensity freeEnergy matAct
  rw [← e.sum_comp (fun i => w i * x i * (x i + ∑ y, L i y * x y))]
  congr 3
  refine sum_congr rfl fun j _ => ?_
  rw [← e.sum_comp (fun y => L (e j) y * x y)]

/-- The free part of a grid: heat kernel, covariance and density. -/
structure SpinsFree {k : ℕ} (G : Collars.Grid (Fin k)) (L : Fin k → Fin k → ℝ)
    (T : ℝ → Fin k → Fin k → ℝ) (A : ℝ) : Prop where
  heat : MarkovHeatSemigroup G.w L T A
  free : ∀ i j, G.C i j = freeResolvent T 1 i j
  law : ∃ z : ℝ, 0 < z ∧ ∀ f : (Fin k → ℝ) → ℝ,
    z * (∫ x, f x ∂G.μ) = ∫ x, freeDensity G.w L x * f x

end General

namespace Model
variable {n : ℕ} {b R : ℝ} (P : Model n R b) (g : Grid b R)

theorem spins_location [NeZero g.N] (i : IndexAt n g) : location g g.N i = reindex n g i := by
  refine Prod.ext ?_ rfl
  change ZMod.finEquiv g.N i.1 = (i.1.val : ZMod g.N)
  rw [← fin_val i.1,ZMod.natCast_zmod_val]

theorem spins_product [NeZero g.N] (hn : 2 ≤ g.N) (hb : 1 ≤ b) :
    MarkovHeatSemigroup (prodWeight g.N g.e (P.S g).weight)
      (prodLapMat g.N g.e (P.spatialLap g))
      (prodHeat (TimeWalk.heat (N := g.N) g.e) (P.space g (le_refl spatialConstant)).kernel)
      (4*16*spatialConstant) :=
  prodHeat_is_MarkovHeatSemigroup (long_heat hn g.he (hb.trans_eq g.period.symm))
    (P.space g (le_refl spatialConstant)).heat

/-- The full mode sum is the resolvent at mass one. -/
theorem spins_cov (P : Model n R (Collars.period R)) (g : Grid (Collars.period R) R) [NeZero g.N]
    (hn : 2 ≤ g.N) (hb : 1 ≤ Collars.period R) (i j : IndexAt n g) :
    P.compactCov g i j = freeResolvent (P.time g) 1 i j := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  have hs : basic g.m ⊆ low g.m := by
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_basic.mp hk
    have hh : g.m < 16^g.m := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by norm_num : 2 ≤ 16) _)
    rw [mem_low, abs_le]
    omega
  have hm (z : Point g n g.N) (k : Index n g.m × ZMod g.N) :
      P.masked g g.m z k = (P.modes g g.N).v k z := ite_eq_left (hs (signed_mem _))
  have h := (P.modes g g.N).spins_resolvent (P.spins_product g hn hb) (reindex n g i) (reindex n g j)
  change P.cov g g.m (location g g.N i) (location g g.N j) = _
  rw [spins_location,spins_location]
  refine Eq.trans ?_ (h.trans rfl)
  unfold cov
  exact sum_congr rfl fun k _ => by rw [hm,hm]; rfl

/-- The ring graph on its finite labels, with a heat bound independent of everything. -/
theorem spins_free (P : Model n R (Collars.period R)) (g : Grid (Collars.period R) R)
    (hn : 2 ≤ g.N) (hb : 1 ≤ Collars.period R) :
    ∃ L T, SpinsFree (P.graph g) L T (4*16*spatialConstant) := by
  let _ : NeZero g.N := ⟨g.hN.ne'⟩
  let e : Fin (Count n g) ≃ Point g n g.N := (index n g).symm.trans (reindex n g)
  let L₀ := prodLapMat g.N g.e (P.spatialLap g)
  let w₀ := prodWeight g.N g.e (P.S g).weight
  refine ⟨_,_,transport (P.spins_product g hn hb) e,fun i j => P.spins_cov g hn hb _ _,
    normalizer w₀ L₀,P.normalizer_pos g (le_refl spatialConstant) g.N,fun f => ?_⟩
  let T : Field g n g.N ≃ᵐ (Fin (Count n g) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm
  have hT : MeasurePreserving T volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e.symm
  have hx (X : Field g n g.N) (i : Fin (Count n g)) : T X i = X (e i) := by
    have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e.symm X (e i)
    rwa [Equiv.symm_apply_apply] at he
  have he : encode n g = T := by
    funext X i
    rw [hx]
    exact congrArg X (spins_location g _)
  have hμ : (P.graph g).μ = (P.law g g.N).map T := by rw [← he]; rfl
  rw [hμ,integral_map_equiv]
  refine (normalized_integral (P.normalizer_pos g (le_refl spatialConstant) g.N)
    (fun X => f (T X))).trans ?_
  rw [← hT.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  have h := spins_transport e w₀ L₀ X
  rw [← funext (hx X)] at h
  exact congrArg (· * f (T X)) h.symm

end Model
end Ordered.RingModes
end
