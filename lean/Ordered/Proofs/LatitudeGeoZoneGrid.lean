-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoZoneFrame

/-! The coefficients of the folded graph on the general zone, on either copy. The metric is flat up to distance ρ/2 from the spheres, so the labels of the zone have the weights, couplings and edges of the infinite lattice. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  {ρ : ℝ} (hρ : 20*ℓ ≤ ρ) (s : Bool)

/-- Points at distance more than ρ/2 from both spheres. -/
def flatOf (ρ : ℝ) (z : E) : Prop := P.R+ρ/2 < ‖z‖ ∧ ‖z‖ < 5*P.R-ρ/2

include hℓ hρ in
theorem zone_time {r : ℝ} (hr : P.R+ρ/2 < r) (hr' : r < 5*P.R-ρ/2) :
    ℓ < P.R*log (r/P.R) ∧ P.R*log (r/P.R) < P.period/2-ℓ := by
  have hR := P.radius_pos
  have hp : 0 < r := by linarith
  have h1 := one_sub_inv_le_log_of_pos (div_pos hp hR)
  have h2 := one_sub_inv_le_log_of_pos (div_pos (mul_pos (by norm_num : (0:ℝ) < 5) hR) hp)
  rw [inv_div] at h1 h2
  have h3 : log (5*P.R/r) = log 5 - log (r/P.R) := by
    rw [← log_div (by norm_num) (div_pos hp hR).ne',div_div_eq_mul_div]
  rw [h3] at h2
  have h4 : P.period = 2*(P.R*log 5) := rfl
  have h5 := mul_le_mul_of_nonneg_left h1 hR.le
  have h6 := mul_le_mul_of_nonneg_left h2 hR.le
  have h7 : (r-P.R)/5 ≤ P.R*(1-P.R/r) := by
    rw [one_sub_div hp.ne',mul_div_assoc',div_le_div_iff₀ (by norm_num) hp]
    nlinarith
  have h8 : P.R*(1-r/(5*P.R)) = (5*P.R-r)/5 := by field_simp
  rw [h8] at h6
  constructor <;> linarith

include hρ in
theorem zone_value {z : E} (hz : P.flatOf ρ z) :
    (P.smoothFactor ℓ hℓ hT).f (P.heightTime s ‖z‖) = ‖z‖/P.R ∧
      P.profile (P.heightTime s ‖z‖) = ‖z‖/P.R := by
  have hR := P.radius_pos
  obtain ⟨h1,h2⟩ := P.zone_time hℓ hρ hz.1 hz.2
  have hp : 0 < ‖z‖ := by linarith [hz.1]
  have hm : P.heightTime s ‖z‖ ∈ P.arcs ℓ := by
    cases s
    · exact .inl ⟨by simpa [heightTime] using h1,by simpa [heightTime] using h2⟩
    · refine .inr ⟨?_,?_⟩ <;> simp only [heightTime,ite_true] <;> linarith
  have he : P.profile (P.heightTime s ‖z‖) = ‖z‖/P.R := by
    have h : min (P.heightTime s ‖z‖) (P.period - P.heightTime s ‖z‖) = P.R*log (‖z‖/P.R) := by
      cases s
      · simp only [heightTime,Bool.false_eq_true,ite_false]
        exact min_eq_left (by linarith)
      · simp only [heightTime,ite_true,sub_sub_cancel]
        exact min_eq_right (by linarith)
    rw [profile,h,mul_div_cancel_left₀ _ hR.ne',exp_log (div_pos hp hR)]
  rw [P.smooth_exact hℓ hT hm]
  exact ⟨he,he⟩

include hρ in
theorem zone_conformal {z : E} (hz : P.flatOf ρ z) :
    P.conformal (P.smoothFactor ℓ hℓ hT) s z = 1 := by
  have hR := P.radius_pos
  have hp : 0 < ‖z‖ := by linarith [hz.1]
  rw [conformal,(P.zone_value hℓ hT hρ s hz).1]
  field_simp

include hℓ hρ in
theorem zone_shell {z : E} (hz : P.flatOf ρ z) : z ∈ P.shell :=
  ⟨by linarith [hz.1],by linarith [hz.2]⟩

variable {n : ℕ} (hn : 4*mesh n ≤ ρ)

include hn in
theorem zone_near {z w : E} (hw : ‖w‖ ∈ P.zoneRadii ρ) (h : ‖z-w‖ ≤ 2*mesh n) : P.flatOf ρ z := by
  obtain ⟨h1,h2⟩ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans h)
  exact ⟨by linarith [hw.1],by linarith [hw.2]⟩

theorem exists_zoneWindow (n : ℕ) (hρ : 0 ≤ ρ) : ∃ D : Finset Site, P.ZoneWindow n ρ D := by
  have h : {z : Site | lattice n z ∈ P.shell}.Finite := Set.finite_coe_iff.mp (P.spots_finite n)
  have h' : {z : Site | ‖lattice n z‖ ∈ P.zoneRadii ρ}.Finite :=
    h.subset fun z hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩
  exact ⟨h'.toFinset,fun z => h'.mem_toFinset⟩

namespace Folded
variable {P a hℓ hT s} {C : ℝ} (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C)
include hn

theorem zone_flat {i : Y.I} (hi : Y.InnerOf ρ s i) : P.flatOf ρ (lattice n (Y.site i)) :=
  P.zone_near hn hi.2 (by rw [sub_self,norm_zero]; linarith [mesh_pos n])

include hρ

theorem zone_weight {i : Y.I} (hi : Y.InnerOf ρ s i) : Y.G.w i = mesh n ^ 3 := by
  have hh := mesh_pos n
  obtain ⟨hc,hl⟩ := hi
  let l := lattice n (Y.site i)
  let U := {z : E | ∀ k, |z k - l k| ≤ mesh n/2}
  have hU : ∀ z ∈ U, P.flatOf ρ z := by
    intro z hz
    refine P.zone_near hn hl ?_
    have h := Grid.radius hh (z := Y.site i) (x := z) hz
    rw [dist_eq_norm] at h
    change ‖z-l‖ < _ at h
    change ‖z-l‖ ≤ _
    linarith
  have hw := Y.whole i ⟨by linarith [hl.1],by linarith [hl.2]⟩
  have he := Y.cells.mass i
  rw [Y.exact,one_mul] at he
  rw [he,measureReal_congr (t := {x | P.arc x = s} ∩ P.place a ⁻¹' U)]
  · rw [P.fold_mass_flat a _ s (cube_measurable l _) (fun z hz => P.zone_shell hℓ hρ (hU z hz))
      fun z hz => P.zone_conformal hℓ hT hρ s (hU z hz)]
    exact fold_cube_volume l hh.le
  · filter_upwards [hw] with x hx
    rw [hc] at hx
    exact hx

theorem zone_factor {i : Y.I} (hi : Y.InnerOf ρ s i) :
    (P.smoothFactor ℓ hℓ hT).f (Y.time i) = P.profile (Y.time i) := by
  obtain ⟨h1,h2⟩ := P.zone_value hℓ hT hρ s (Y.zone_flat hn hi)
  rw [time,hi.1,h1,h2]

theorem zone_quartic {i : Y.I} (hi : Y.InnerOf ρ s i) : Y.quartic i = P.lam := by
  rw [quartic,Y.zone_factor hρ hn hi]
  exact P.k_physical (exp_pos _)

/-- An edge at a label of the zone is an ordinary lattice edge on the same copy. -/
theorem zone_edge {i j : Y.I} (hi : Y.InnerOf ρ s i) : Y.G.c i j =
    if Y.copy j = s ∧ adj (Y.site i) (Y.site j) then mesh n else 0 := by
  have hh := mesh_pos n
  have flat (z : Site) (h : adj (Y.site i) z) : P.flatOf ρ (lattice n z) :=
    P.zone_near hn hi.2 (by rw [fold_lattice_step h]; linarith)
  by_cases hc : Y.copy j = s
  · rw [Y.same i j (hi.1.trans hc.symm)]
    by_cases h : adj (Y.site i) (Y.site j)
    · rw [ite_eq_left h,ite_eq_left ⟨hc,h⟩,hi.1,hc,
        P.zone_conformal hℓ hT hρ s (Y.zone_flat hn hi),
        P.zone_conformal hℓ hT hρ s (flat _ h),mul_one,sqrt_one,mul_one]
    · rw [ite_eq_right h,ite_eq_right fun e => h e.2]
  · have he : ¬(Y.copy j = s ∧ adj (Y.site i) (Y.site j)) := fun e => hc e.1
    rw [Y.cross i j (fun e => hc (e.symm.trans hi.1)),ite_eq_right he]
    refine ite_eq_right ?_
    rintro ⟨-,z,hz,h⟩
    exact h (P.zone_shell hℓ hρ (flat z hz))

omit hn hρ in
/-- The label on copy s above a lattice point. -/
def nodeOf (s : Bool) (z : Site) : Y.I :=
  if h : ∃ i, Y.site i = z ∧ Y.copy i = s then h.choose else Y.cells.site 0

omit hn hρ in
theorem nodeOf_spec {z : Site} (h : lattice n z ∈ P.shell) :
    Y.site (Y.nodeOf s z) = z ∧ Y.copy (Y.nodeOf s z) = s := by
  have hz := (Y.member z s).mpr h
  rw [nodeOf,dite_eq_left hz]
  exact hz.choose_spec

omit hn hρ in
theorem nodeOf_site {i : Y.I} (h : Y.copy i = s) : Y.nodeOf s (Y.site i) = i := by
  obtain ⟨h1,h2⟩ := Y.nodeOf_spec (s := s) ((Y.member _ _).mp ⟨i,rfl,rfl⟩)
  exact Y.inj (Prod.ext h1 (h2.trans h.symm))

variable {D : Finset Site} (hD : P.ZoneWindow n ρ D)

include hℓ hD in
theorem zoneWindow_shell {z : Site} (hz : z ∈ D ∪ exteriorSites D) : lattice n z ∈ P.shell := by
  have hh := mesh_pos n
  refine P.zone_shell hℓ hρ ?_
  rcases Finset.mem_union.mp hz with h | h
  · refine P.zone_near hn ((hD z).mp h) ?_
    rw [sub_self,norm_zero]
    linarith
  · obtain ⟨j,hj,h'⟩ := Surface.exterior_neighbor h
    exact P.zone_near hn ((hD j).mp hj) (by rw [fold_lattice_step h']; linarith)

/-- The lattice chart of the zone on copy s. -/
def gridOf (s : Bool) : Bulk.Grid n D (PhysicalSpin.bond Y.G.w Y.G.matrix) where
  node := Y.nodeOf s
  inj z hz w hw h := by
    have h1 := (Y.nodeOf_spec (s := s) (zoneWindow_shell (hℓ := hℓ) hρ hn hD hz)).1
    have h2 := (Y.nodeOf_spec (s := s) (zoneWindow_shell (hℓ := hℓ) hρ hn hD hw)).1
    exact h1.symm.trans ((congrArg Y.site h).trans h2)
  edge i hi j h := by
    obtain ⟨h1,h2⟩ := Y.nodeOf_spec (s := s)
      (zoneWindow_shell (hℓ := hℓ) hρ hn hD (Finset.mem_union_left _ hi))
    obtain ⟨h3,h4⟩ := Y.nodeOf_spec (s := s)
      (zoneWindow_shell (hℓ := hℓ) hρ hn hD (Bulk.Grid.along hi h))
    have hin : Y.InnerOf ρ s (Y.nodeOf s i) := ⟨h2,by rw [h1]; exact (hD i).mp hi⟩
    have hne : Y.nodeOf s i ≠ Y.nodeOf s j := fun e => adj_ne h (by rw [← h1,e,h3])
    rw [Y.bond_edge hne,Y.zone_edge hρ hn hin,h1,h3]
    exact ite_eq_left ⟨h4,h⟩
  support i hi u h := by
    obtain ⟨h1,h2⟩ := Y.nodeOf_spec (s := s)
      (zoneWindow_shell (hℓ := hℓ) hρ hn hD (Finset.mem_union_left _ hi))
    have hin : Y.InnerOf ρ s (Y.nodeOf s i) := ⟨h2,by rw [h1]; exact (hD i).mp hi⟩
    have hne : Y.nodeOf s i ≠ u := fun e => h (ite_eq_left e)
    rw [Y.bond_edge hne,Y.zone_edge hρ hn hin,h1] at h
    have hu : Y.copy u = s ∧ adj i (Y.site u) := by
      by_contra e
      exact h (ite_eq_right e)
    exact ⟨Y.site u,hu.2,Y.nodeOf_site hu.1⟩

end Folded

/-- The labels of the zone carry the coefficients of the infinite lattice. -/
theorem exists_grid_zone (hρ : 20*ℓ ≤ ρ) : ∀ᶠ n in atTop, ∃ D : Finset Site, P.ZoneWindow n ρ D ∧
    ∀ (C : ℝ) (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C),
      (∀ i, Y.InnerOf ρ s i → Y.G.w i = mesh n ^ 3 ∧ Y.quartic i = P.lam ∧
        (P.smoothFactor ℓ hℓ hT).f (Y.time i) = P.profile (Y.time i)) ∧
      ∃ t : Bulk.Grid n D (PhysicalSpin.bond Y.G.w Y.G.matrix),
        ∀ z ∈ D, Y.site (t.node z) = z ∧ Y.copy (t.node z) = s := by
  have h0 : 0 < ρ := by linarith
  have hm := fold_mesh_zero.const_mul 4
  rw [mul_zero] at hm
  filter_upwards [hm.eventually (ge_mem_nhds h0)] with n hn
  obtain ⟨D,hD⟩ := P.exists_zoneWindow n h0.le
  exact ⟨D,hD,fun C Y => ⟨fun i hi =>
    ⟨Y.zone_weight hρ hn hi,Y.zone_quartic hρ hn hi,Y.zone_factor hρ hn hi⟩,
    Y.gridOf hρ hn hD s,fun z hz => Y.nodeOf_spec
      (Folded.zoneWindow_shell (hℓ := hℓ) hρ hn hD (Finset.mem_union_left _ hz))⟩⟩

end Ordered.Charts.Physical
end
