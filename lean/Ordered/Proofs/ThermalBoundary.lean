-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalPinned

/-! Section 7. The two zero-source reflections use time planes labelled
0 and M. Nearest distances are computed before taking the minimum. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.Thermal.Geometry
open Ordered.Skeleton

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2*N)]
    {ε b : ℝ} {w : I → ℝ} {c : Uniform} (g : Geometry N ε b w c)

include g in
theorem valid : 1 ≤ c.v := g.hv₀.trans ((le_max_left _ _).trans (le_max_left _ _))

theorem boot (x y : ZMod N × I) : |g.periodic.entry x y -
    freeResolvent (prodHeat (TimeWalk.heat ε) g.space.kernel) c.v x y| ≤ 1 := by
  have hp := prodHeat_is_MarkovHeatSemigroup g.folding.hpt1 g.space.heat
  have hl : ∀ t ∈ Icc (0:ℝ) 1, ∀ x : ZMod N × I, 0 ≤ t*g.lam x.2 ∧ t*g.lam x.2 ≤ c.lam_max :=
    fun _ ht x => ⟨mul_nonneg ht.1 (g.pos x.2).le,
      (mul_le_of_le_one_left (g.pos x.2).le ht.2).trans (g.hlam_hi _)⟩
  obtain ⟨h0,h1,h2⟩ := g.data g.v_pos g.folding.hpt1
  rw [g.periodic_eq]
  exact (hm_pair_bootstrap hp hl g.cap (d_fam := fun _ _ => 0)
    (fun _ _ _ => by simp) le_rfl g.hc ((le_max_left _ _).trans g.v_bound) h0 h1 h2).2.1 x y

theorem off (x y : ZMod N × I) {d : ℝ} (hd : 0 < d)
    (ht : d ≤ TimeWalk.circle ε x.1 y.1) (h₁ : d ≤ 1) :
    g.periodic.entry x y ≤ (c.C_free + 1) / d := by
  have he := fr_free_off_diag (x := x) (y := y)
    g.folding.hpt1 g.space.heat g.valid (hd.trans_le ht)
  have hC : 0 ≤ c.C_free := by
    have hp := g.folding.hpt1.hCt
    have hq := g.space.heat.hC₀
    unfold Uniform.C_free
    positivity
  have he' : freeResolvent (prodHeat (TimeWalk.heat (N := N) ε) g.space.kernel) c.v x y ≤
      c.C_free / d := he.trans (div_le_div_of_nonneg_left hC hd ht)
  have hd' := (one_le_div hd).mpr h₁
  rw [add_div]
  linarith [(abs_le.mp (g.boot x y)).2]

def row (x : Strip.Site g.M I) : ZMod N × I := (TimeWalk.embedT N x.1,x.2)
def depth (x : Strip.Site g.M I) := min (stripTime g.M ε x.1) (b/2-stripTime g.M ε x.1)

theorem time_eq : b/2 = (g.M:ℝ)*ε := by
  have hN : (N:ℝ) = 2*g.M := by exact_mod_cast g.even
  linarith [g.period,congrArg (fun x : ℝ => x*ε) hN]

theorem distances (x : Strip.Site g.M I) :
    TimeWalk.circle ε (g.row x).1 0 = stripTime g.M ε x.1 ∧
    TimeWalk.circle ε (g.row x).1 (g.M:ZMod N) = b/2-stripTime g.M ε x.1 := by
  have hn := g.even
  have hx := x.1.isLt
  have hm := g.hM
  have h : x.1.val+1 ≤ g.M := by omega
  simp only [row,TimeWalk.embedT,stripTime]
  constructor
  · rw [TimeWalk.circle_symm,TimeWalk.circle,sub_zero,
      ZMod.valMinAbs_natCast_of_le_half (show x.1.val+1 ≤ N/2 by omega),Int.natAbs_natCast,
      mul_comm]
  · rw [TimeWalk.circle,← Nat.cast_sub h,ZMod.valMinAbs_natCast_of_le_half
        (show g.M-(x.1.val+1) ≤ N/2 by omega),Int.natAbs_natCast,g.time_eq,Nat.cast_sub h]
    ring

theorem range (x : Strip.Site g.M I) : g.depth x ∈ Ioc (0:ℝ) 1 := by
  have hn := g.hM
  have ht : ((x.1.val+1:ℕ):ℝ) < g.M := by
    exact_mod_cast (show x.1.val + 1 < g.M by have := x.1.isLt; omega)
  have he : stripTime g.M ε x.1 < b/2 := by
    rw [g.time_eq]; exact mul_lt_mul_of_pos_right ht g.step
  have hpos : 0 < stripTime g.M ε x.1 := by
    have := g.step; unfold stripTime; positivity
  exact ⟨lt_min hpos (sub_pos.mpr he),(min_le_left _ _).trans (by linarith [g.base.2])⟩

/-- All three high-mass families use the actual quartic law. The
Dirichlet pair retains the diagonal of its two boundary bonds. -/
def assembled (loss : ∀ x : Strip.Site g.M I,
    g.reference N c.v 1 (g.row x) (g.row x) - g.pinned.entry x x ≤
      2 * (c.C_free + 1) / g.depth x) : GraphData N ε b w c where
  M := g.M
  hM := g.hM
  even := g.even
  lam := g.lam
  r := g.r
  space := g.space
  step := g.step
  base := g.base
  period := g.period
  constant := g.constant
  hlam_min_pos := g.hlam_min_pos
  hlam_lo := g.hlam_lo
  hlam_hi := g.hlam_hi
  hc_skel := g.hc
  hv₀ := g.hv₀
  hr_diff := g.hr_diff
  Γ_v_fam := g.reference N c.v
  Γ_b_vp_fam := g.reference N c.v'
  Γ_2b_vp_fam := g.reference (2*N) c.v'
  hΓv_0 := (g.data g.v_pos g.folding.hpt1).1
  hΓv_cont := (g.data g.v_pos g.folding.hpt1).2.1
  hΓv_skel := (g.data g.v_pos g.folding.hpt1).2.2
  hΓb_vp_0 := (g.data g.v'_pos g.folding.hpt1).1
  hΓb_vp_cont := (g.data g.v'_pos g.folding.hpt1).2.1
  hΓb_vp_skel := (g.data g.v'_pos g.folding.hpt1).2.2
  hΓ2b_vp_0 := (g.data g.v'_pos g.folding.hpt2).1
  hΓ2b_vp_cont := (g.data g.v'_pos g.folding.hpt2).2.1
  hΓ2b_vp_skel := (g.data g.v'_pos g.folding.hpt2).2.2
  G_strip := g.pinned.entry
  hGstrip_nonneg := g.pinned.nonneg
  hGstrip_symm := pair_symm _ _ _ _
  hGstrip_le_Γ := g.comparison
  hGstrip_loss := loss
  hGstrip_skel1 := Strip.subsolution g.hM g.step g.space.heat.hw
    g.space.heat.hLx g.pos g.start

end Ordered.Thermal.Geometry
end
