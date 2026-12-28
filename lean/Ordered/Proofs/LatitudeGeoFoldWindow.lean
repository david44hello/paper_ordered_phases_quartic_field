-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoFoldMesh

/-! The window of a folded graph. The metric is flat there, so the weights, the couplings
and the conductances are those of the infinite cubic lattice. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

/-- The part of the first copy on which the smoothing is absent. -/
def flat (z : E) : Prop := 6/5*P.R < ‖z‖ ∧ ‖z‖ < 25/6*P.R

include hT in
theorem flat_time {z : E} (hz : P.flat z) : P.R*log (‖z‖/P.R) ∈ P.arcs ℓ := by
  have hr := P.radius_pos
  have h1 : 6/5 < ‖z‖/P.R := (lt_div_iff₀ hr).mpr hz.1
  have h2 : ‖z‖/P.R < 25/6 := (div_lt_iff₀ hr).mpr hz.2
  have hp : P.period = 2*(P.R*log 5) := rfl
  have hl : log 5 < 10*log (6/5) := by
    have h : log 5 < log ((6/5)^10) := log_lt_log (by norm_num) (by norm_num)
    rw [log_pow] at h
    exact_mod_cast h
  have h3 := log_lt_log (by norm_num) h1
  have h4 := log_lt_log (by linarith) h2
  have h5 : log (25/6:ℝ) = log 5 - log (6/5) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [h5] at h4
  have h6 : ℓ < P.R*log (6/5) := by nlinarith
  have h7 := mul_lt_mul_of_pos_left h3 hr
  have h8 := mul_lt_mul_of_pos_left h4 hr
  exact .inl ⟨by linarith,by nlinarith⟩

include hℓ hT in
theorem flat_value {z : E} (hz : P.flat z) :
    (P.smoothFactor ℓ hℓ hT).f (P.heightTime false ‖z‖) = ‖z‖/P.R ∧
      P.profile (P.heightTime false ‖z‖) = ‖z‖/P.R := by
  have hr := P.radius_pos
  have hm := P.flat_time hT hz
  have he : P.heightTime false ‖z‖ = P.R*log (‖z‖/P.R) := ite_eq_right (by simp)
  have hn : 0 < ‖z‖ := lt_trans (by positivity) hz.1
  have hh : P.profile (P.R*log (‖z‖/P.R)) = ‖z‖/P.R := by
    have hu : P.R*log (‖z‖/P.R) ≤ P.period/2 := by
      have h1 : ‖z‖/P.R ≤ 5 := (div_le_iff₀ hr).mpr (by linarith [hz.2])
      have h2 := mul_le_mul_of_nonneg_left (log_le_log (by positivity) h1) hr.le
      have h3 : P.period = 2*(P.R*log 5) := rfl
      linarith
    rw [profile,min_eq_left (by linarith),mul_div_cancel_left₀ _ hr.ne',exp_log (by positivity)]
  rw [he,P.smooth_exact hℓ hT hm]
  exact ⟨hh,hh⟩

theorem flat_conformal {z : E} (hz : P.flat z) :
    P.conformal (P.smoothFactor ℓ hℓ hT) false z = 1 := by
  have hr := P.radius_pos
  have hn : 0 < ‖z‖ := lt_trans (by positivity) hz.1
  rw [conformal,(P.flat_value hℓ hT hz).1]
  field_simp

theorem flat_shell {z : E} (hz : P.flat z) : z ∈ P.shell := by
  have hr := P.radius_pos
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

variable {n : ℕ} (hn : mesh n ≤ 1/32)

include hn in
theorem flat_near {z w : E} (hw : ‖w‖ ∈ Ioo (8/5*P.R) (4*P.R)) (h : ‖z-w‖ ≤ 2*mesh n) :
    P.flat z := by
  have hR := P.hR
  obtain ⟨h1,h2⟩ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans h)
  exact ⟨by linarith [hw.1],by linarith [hw.2]⟩

theorem fold_lattice_step {z w : Site} (h : adj z w) : ‖lattice n w - lattice n z‖ = mesh n := by
  obtain ⟨k,hk,ho⟩ := h
  have he : lattice n w - lattice n z =
      EuclideanSpace.single k (if w k = z k + 1 then mesh n else -mesh n) := by
    ext j
    rw [PiLp.sub_apply,fold_lattice_apply,fold_lattice_apply,PiLp.single_apply]
    by_cases hj : j = k
    · subst j
      rw [ite_eq_left rfl]
      split
      · rename_i e; rw [e]; push_cast; ring
      · rename_i e; rw [hk.resolve_left e]; push_cast; ring
    · rw [ite_eq_right hj,ho j hj]; ring
  rw [he,PiLp.norm_single]
  split <;> simp [(mesh_pos n).le]

theorem cube_measurable (c : E) (s : ℝ) : MeasurableSet {z : E | ∀ k, |z k - c k| ≤ s} := by
  simp only [ofPred_forall]
  exact (isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const).measurableSet

namespace Folded
variable {P a hℓ hT} {C : ℝ} (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C)
include hn

theorem inner_weight {i : Y.I} (hi : Y.Inner i) : Y.G.w i = mesh n ^ 3 := by
  have hh := mesh_pos n
  have hR := P.hR
  obtain ⟨hc,hl⟩ := hi
  let l := lattice n (Y.site i)
  let S := {z : E | ∀ k, |z k - l k| ≤ mesh n/2}
  have hS : ∀ z ∈ S, P.flat z := by
    intro z hz
    refine P.flat_near hn hl ?_
    have h := Grid.radius hh (z := Y.site i) (x := z) hz
    rw [dist_eq_norm] at h
    change ‖z-l‖ < _ at h
    change ‖z-l‖ ≤ _
    linarith
  have hw := Y.whole i ⟨by linarith [hl.1],by linarith [hl.2]⟩
  have he := Y.cells.mass i
  rw [Y.exact,one_mul] at he
  rw [he,measureReal_congr (t := {x | P.arc x = false} ∩ P.place a ⁻¹' S)]
  · rw [P.fold_mass_flat a _ false (cube_measurable l _) (fun z hz => P.flat_shell (hS z hz))
      fun z hz => P.flat_conformal hℓ hT (hS z hz)]
    exact fold_cube_volume l hh.le
  · filter_upwards [hw] with x hx
    rw [hc] at hx
    exact hx

theorem inner_flat {i : Y.I} (hi : Y.Inner i) : P.flat (lattice n (Y.site i)) :=
  P.flat_near hn hi.2 (by rw [sub_self,norm_zero]; linarith [mesh_pos n])

theorem inner_quartic {i : Y.I} (hi : Y.Inner i) : Y.quartic i = P.lam := by
  have hf := Y.inner_flat hn hi
  obtain ⟨h1,h2⟩ := P.flat_value hℓ hT hf
  have hp : 0 < ‖lattice n (Y.site i)‖/P.R :=
    div_pos (lt_trans (by linarith [P.radius_pos]) hf.1) P.radius_pos
  rw [quartic,time,hi.1,h1,h2]
  exact P.k_physical hp

/-- An edge at an inner label is an ordinary lattice edge. -/
theorem inner_edge {i j : Y.I} (hi : Y.Inner i) : Y.G.c i j =
    if Y.copy j = false ∧ adj (Y.site i) (Y.site j) then mesh n else 0 := by
  have hh := mesh_pos n
  have flat (z : Site) (h : adj (Y.site i) z) : P.flat (lattice n z) :=
    P.flat_near hn hi.2 (by rw [fold_lattice_step h]; linarith)
  by_cases hc : Y.copy j = false
  · rw [Y.same i j (hi.1.trans hc.symm)]
    by_cases h : adj (Y.site i) (Y.site j)
    · rw [ite_eq_left h,ite_eq_left ⟨hc,h⟩,hi.1,hc,P.flat_conformal hℓ hT (Y.inner_flat hn hi),
        P.flat_conformal hℓ hT (flat _ h),mul_one,sqrt_one,mul_one]
    · rw [ite_eq_right h,ite_eq_right fun e => h e.2]
  · have he : ¬(Y.copy j = false ∧ adj (Y.site i) (Y.site j)) := fun e => hc e.1
    rw [Y.cross i j (fun e => hc (e.symm.trans hi.1)),ite_eq_right he]
    refine ite_eq_right ?_
    rintro ⟨-,z,hz,h⟩
    exact h (P.flat_shell (flat z hz))

omit hn in
theorem bond_edge {i j : Y.I} (h : i ≠ j) :
    PhysicalSpin.bond Y.G.w Y.G.matrix i j = Y.G.c i j := by
  have hw := Y.valid.pos i
  rw [PhysicalSpin.bond,ite_eq_right h,Mesh.matrix,ite_eq_right h,zero_sub,neg_div,mul_neg,neg_neg]
  exact mul_div_cancel₀ _ hw.ne'

omit hn in
theorem adj_ne {z w : Site} (h : adj z w) : z ≠ w := by
  rintro rfl
  obtain ⟨k,hk,-⟩ := h
  omega

/-- The label on the first copy above a lattice point. -/
def node (z : Site) : Y.I :=
  if h : ∃ i, Y.site i = z ∧ Y.copy i = false then h.choose else Y.cells.site 0

omit hn in
theorem node_spec {z : Site} (h : lattice n z ∈ P.shell) :
    Y.site (Y.node z) = z ∧ Y.copy (Y.node z) = false := by
  have hz := (Y.member z false).mpr h
  rw [node,dite_eq_left hz]
  exact hz.choose_spec

omit hn in
theorem node_site {i : Y.I} (h : Y.copy i = false) : Y.node (Y.site i) = i := by
  obtain ⟨h1,h2⟩ := Y.node_spec ((Y.member _ _).mp ⟨i,rfl,rfl⟩)
  exact Y.inj (Prod.ext h1 (h2.trans h.symm))

variable {D : Finset Site} (hD : Bulk.Window n P.R D)

include hD in
theorem window_shell {z : Site} (hz : z ∈ D ∪ exteriorSites D) :
    lattice n z ∈ P.shell := by
  have hh := mesh_pos n
  refine P.flat_shell ?_
  rcases Finset.mem_union.mp hz with h | h
  · refine P.flat_near hn ((hD z).mp h) ?_
    change ‖lattice n z - lattice n z‖ ≤ _
    rw [sub_self,norm_zero]
    linarith
  · obtain ⟨j,hj,h'⟩ := Surface.exterior_neighbor h
    exact P.flat_near (w := lattice n j) hn ((hD j).mp hj) (by rw [fold_lattice_step h']; linarith)

/-- The lattice chart of the window. -/
def grid : Bulk.Grid n D (PhysicalSpin.bond Y.G.w Y.G.matrix) where
  node := Y.node
  inj z hz w hw h := by
    have h1 := (Y.node_spec (window_shell hn hD hz)).1
    have h2 := (Y.node_spec (window_shell hn hD hw)).1
    exact h1.symm.trans ((congrArg Y.site h).trans h2)
  edge i hi j h := by
    obtain ⟨h1,h2⟩ := Y.node_spec (window_shell hn hD (Finset.mem_union_left _ hi))
    obtain ⟨h3,h4⟩ := Y.node_spec (window_shell hn hD (Bulk.Grid.along hi h))
    have hin : Y.Inner (Y.node i) := ⟨h2,by rw [h1]; exact (hD i).mp hi⟩
    have hne : Y.node i ≠ Y.node j := fun e => adj_ne h (by rw [← h1,e,h3])
    rw [Y.bond_edge hne,Y.inner_edge hn hin,h1,h3]
    exact ite_eq_left ⟨h4,h⟩
  support i hi u h := by
    obtain ⟨h1,h2⟩ := Y.node_spec (window_shell hn hD (Finset.mem_union_left _ hi))
    have hin : Y.Inner (Y.node i) := ⟨h2,by rw [h1]; exact (hD i).mp hi⟩
    have hne : Y.node i ≠ u := fun e => h (ite_eq_left e)
    rw [Y.bond_edge hne,Y.inner_edge hn hin,h1] at h
    have hu : Y.copy u = false ∧ adj i (Y.site u) := by
      by_contra e
      exact h (ite_eq_right e)
    exact ⟨Y.site u,hu.2,Y.node_site hu.1⟩

end Folded

end Ordered.Charts.Physical
end
