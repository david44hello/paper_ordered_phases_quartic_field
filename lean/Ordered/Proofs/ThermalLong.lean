-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineWalk
public import Ordered.Proofs.ThermalPrescription
public import Ordered.Proofs.TimeWalk

/-! The varying-mass application on long circles. The spatial kernel
uses site weights and the time density uses spacing ε. The two heat
models are now the projections of the same walk. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Ordered.Thermal.Varying
open TimeWalk Ordered.LineWalk Ordered.FiniteParts
variable {N : ℕ} [NeZero N] {ε : ℝ}

/-- Only for the heat-semigroup estimate, use the circle distance
truncated at two so that the large-period metric still has diameter
bounded by two. The actual displacement bound holds before truncation. -/
theorem long_heat (hn : 2 ≤ N) (he : 0 < ε) (hp : 1 ≤ (N:ℝ)*ε) :
    PeriodicTimeHeat (N := N) ε (TimeWalk.heat ε) (fun x y => min (circle ε x y) 2) 16 where
  hε := he
  hN := hn
  hCt := by norm_num
  dist_nonneg x y := le_min (circle_nonneg he _ _) zero_le_two
  dist_self x := by simp
  dist_symm x y := by rw [circle_symm]
  dist_le_two _ _ := min_le_right _ _
  p_zero := heat_zero ε
  nonneg _ hs := heat_nonneg he hs
  symm s _ := heat_symm hn he s
  markov s _ := markov hn he s
  semi s _ t _ := TimeWalk.semigroup hn he s t
  hasDeriv := heat_deriv ε
  diag_bound _ hs x y := (diagonal hn he hp hs x y).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  disp_bound s hs hu x y hd := by
    have h := hd.trans_le (min_le_left _ _)
    refine (displacement hn he hp hs hu x y h).trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hs.le (sq_pos_of_pos hd)
      (pow_le_pow_left₀ hd.le (min_le_left _ _) 2)) (by positivity)
  half_moment s hs x := by
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (half_moment_le hn he hs x)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _))
      (mul_nonneg he.le (heat_nonneg he hs.le _ _))

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {w : I → ℝ} {L : I → I → ℝ} {p : ℝ → I → I → ℝ} {C : ℝ}

theorem transport (hp : MarkovHeatSemigroup w L p C) (e : J ≃ I) :
    MarkovHeatSemigroup (fun j => w (e j)) (fun i j => L (e i) (e j))
      (fun t i j => p t (e i) (e j)) C where
  hω i := hp.hω _
  hL := {
    symm := fun i j => hp.hL.symm _ _
    off_diag_nonpos := fun i j hij => hp.hL.off_diag_nonpos _ _ (e.injective.ne hij)
    row_sum_zero := fun i => (e.sum_comp (L (e i))).trans (hp.hL.row_sum_zero _)
  }
  hA₀ := hp.hA₀
  p_zero i j := by simp only [hp.p_zero,e.injective.eq_iff]
  nonneg t ht i j := hp.nonneg t ht _ _
  symm t ht i j := hp.symm t ht _ _
  markov t ht i :=
    (e.sum_comp (fun j => w j * p t (e i) j)).trans (hp.markov t ht _)
  semi t ht u hu i j :=
    (e.sum_comp (fun k => w k * p t (e i) k * p u k (e j))).trans (hp.semi t ht u hu _ _)
  hasDeriv i j t := by
    have he := e.sum_comp (fun k => L (e i) k * p t k (e j))
    unfold matAct
    rw [he]
    exact hp.hasDeriv _ _ _
  heat_bound t ht i j := hp.heat_bound t ht _ _

def cyclicIndex (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun t := (t.val:ZMod N)
  invFun t := ⟨t.val,ZMod.val_lt t⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv t := ZMod.natCast_zmod_val t

def lattice (N : ℕ) [NeZero N] (ε : ℝ) (L : I → I → ℝ) (x y : Fin N × I) :=
  prodLapMat N ε L ((x.1.val:ZMod N),x.2) ((y.1.val:ZMod N),y.2)

theorem long_product (hn : 2 ≤ N) (he : 0 < ε) (hp : 1 ≤ (N:ℝ)*ε)
    (h : SpatialGraphHeat w L p C) :
    MarkovHeatSemigroup (fun x : Fin N × I => ε*w x.2) (lattice N ε L)
      (periodHeat N ε p) (4*16*C) :=
  transport (prodHeat_is_MarkovHeatSemigroup (long_heat hn he hp) h)
    (Equiv.prodCongr (cyclicIndex N) (Equiv.refl I))

theorem periodic (hn : 2 ≤ N) (he : 0 < ε) (hp : 1 ≤ (N:ℝ)*ε)
    (h : SpatialGraphHeat w L p C) (M : QuarticGibbsModel (Fin N × I))
    {k : ℝ → ℝ} {K : ℝ}
    (hω : ∀ x, M.ω x = ε*w x.2)
    (hγ : ∀ x, M.γ x = varianceLine (productHeatData he h) x.2)
    (hk : ∀ x, M.k x = k (x.1.val*ε)) (hlo : ∀ t, 0 ≤ k t) (hhi : ∀ t, k t ≤ K)
    (ht : Function.Periodic k (N*ε)) :
    Periodic (productHeatData he h) M (lattice N ε L) (periodHeat N ε p) k (4*16*C) 6 K :=
  ⟨hp,LineWalk.fold he h hp,by rw [funext hω]; exact long_product hn he hp h,
    LineWalk.winding_sum he h,hω,hγ,hk,hlo,hhi,ht⟩

end Ordered.Thermal.Varying
end
