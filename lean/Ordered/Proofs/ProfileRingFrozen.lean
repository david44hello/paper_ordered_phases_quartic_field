-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileRingAction
public import Ordered.Proofs.ThermalProfile

/-! One mesh for both thermal periods and for both profiles. The constant
test uses the very same double loop as the thermal estimate. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace Ordered.RingModes.Model
open Longitude Pressure Thermal

variable {n : ℕ} {R lam x : ℝ}

def twice (g : Grid (halfTime R) R) : Grid (Collars.period R) R where
  m := g.m
  N := 2*g.N
  e := g.e
  hm := g.hm
  hN := Nat.mul_pos (by decide) g.hN
  he := g.he
  period := by push_cast; rw [mul_assoc,g.period]; rfl
  aspect := g.aspect

theorem cube_constant (P : Model n R (Collars.period R)) (Q : Model n R (halfTime R))
    (g : Grid (halfTime R) R) (h : ∀ j, Q.L j = x) (i : Site n g.m) :
    (Q.S g).J i = x * P.Jg (twice g) unitWeight i.1 0 := by
  change Q.M.gridJ g Q.data.x Q.data.w Q.L i.1 = _
  rw [Jg,Meridian.gridJ_quadrature,Meridian.weighted_grid_eq,mul_left_comm x]
  conv_rhs => rhs; rw [Finset.mul_sum]
  refine congrArg (fun y => 2*π*y) (Finset.sum_congr rfl fun j _ => ?_)
  rw [h,mul_comm (Q.data.w j),mul_assoc]
  simp only [unitWeight,one_mul]
  rfl

variable (P : Model n R (Collars.period R)) (Q : Model n R (halfTime R))
    (g : Grid (halfTime R) R) (hl : 0 < lam) (d : ℝ → ℝ)

theorem raw_constant [NeZero (2*g.N)] [NeZero (twice g).N] (h : ∀ j, Q.L j = lam*x) (hd : ∀ j, Q.d j = d x)
    (X : Field g n (2*g.N)) :
    P.raw (lam := lam) (twice g) d (fun _ => x) X = (Q.S g).wickAction g.e (readField X) := by
  unfold raw Slice.wickAction
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc,cube_constant P Q g h y]
  have hL : (Q.S g).L y = lam*x := h _
  have hD : (Q.S g).d y = d x := hd _
  rw [hL,hD]
  rfl

theorem log_constant (h : ∀ j, Q.L j = lam*x) (hd : ∀ j, Q.d j = d x) :
    (P.physical (twice g) hl d).logIntegral (fun _ => x) = log (Q.double g).weight := by
  let _ : NeZero (2*g.N) := ⟨(twice g).hN.ne'⟩
  let _ : NeZero (twice g).N := ⟨(twice g).hN.ne'⟩
  rw [P.log_raw]
  apply congrArg log
  refine integral_congr_ae (μ := P.law (twice g) (twice g).N) (ae_of_all _ fun X => ?_)
  exact congrArg (fun y => exp (-y)) (P.raw_constant Q g d h hd X)

variable {u : ℕ → Grid (halfTime R) R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N) (hc : GaussianSites.DegreeFour)
include hu hn hc

theorem double_limit : LoopLimit (Q.double ∘ u) Q.secondLoop.Y := by
  let W := Q.secondW u Q.secondLoop hn
  have ht := mul_pos two_pos Q.period
  have ha : W.Inputs := by
    refine W.inputs_of_increments hu Q.uniformTime.time.double ?_ Q.secondLoop.increments
      (Q.jointMoments u hn hu hc).2
    intro i l _ r hl
    let _ : NeZero (2*(u i).N) := ⟨(Nat.mul_pos (by decide) (u i).hN).ne'⟩
    exact Q.increment (u i) (N := 2*(u i).N) hl 2
  exact .of_rings hu ht W ((ha.estimates hu ht).tails hu ht)

def freePart := log (freeProduct P.M.band (Collars.period R))

theorem frozen_limit (h : ∀ j, Q.L j = lam*x) (hd : ∀ j, Q.d j = d x) :
    Tendsto (fun i => P.freePart + (P.physical (twice (u i)) hl d).logIntegral (fun _ => x))
      atTop (𝓝 (log (circleZ Q.M.band (2*halfTime R) Q.secondLoop.Y))) := by
  have ht := Q.double_limit hu hn hc
  rw [circleZ,log_mul (freeProduct_pos _ (mul_pos two_pos Q.period)).ne' ht.positive.2.ne']
  exact (ht.tendsto_log.const_add P.freePart).congr fun i =>
    congrArg (P.freePart + ·) (P.log_constant Q (u i) hl d h hd).symm

end Ordered.RingModes.Model
end
