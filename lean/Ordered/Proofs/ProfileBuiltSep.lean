-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSepBound
public import Ordered.Proofs.ProfileBuiltSepJoin

/-! Assembly of the separation of the two annuli. The constants depend on the radius and on the matched sequence, not on the mesh. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Ordered.Surface Ordered.Comparison Curvature
open Collars (dFlat ratios ramp)

/-- The side of a dyadic torus is a side of the periodic lattice. -/
theorem sep_side {R : ℝ} (hR : 8 ≤ R) {N : ℕ} (hN : 16*R ≤ (2:ℝ)^N) :
    ∃ s : ℕ, (QuarticField.side s : ℝ) = 2^N := by
  cases N with
  | zero => rw [pow_zero] at hN; linarith
  | succ N =>
    refine ⟨2^N-1,?_⟩
    have h : 1 ≤ 2^N := Nat.one_le_two_pow
    have h1 : QuarticField.side (2^N-1) = 2^(N+1) := by
      unfold QuarticField.side
      rw [Nat.sub_add_cancel h,pow_succ,mul_comm]
    rw [h1]
    push_cast
    rfl

theorem sep_fits {P : Charts.Physical} {n s : ℕ} {D : Finset QuarticField.Site}
    (hD : P.ZoneWindow n (1/4) D) (hn : QuarticField.mesh n ≤ 1/16)
    (hs : 16*P.R ≤ (QuarticField.side s : ℝ)) : Periodic.Fits n s D := by
  have hR := P.hR
  intro z hz
  have h1 : ‖Charts.Physical.lattice n z‖ < 5*P.R := by
    rcases Finset.mem_union.mp hz with h | h
    · linarith [((hD z).mp h).2]
    · obtain ⟨u,hu,ha⟩ := exterior_neighbor h
      have h2 := abs_le.mp (sep_step (n := n) ha)
      linarith [((hD u).mp hu).2]
  exact (norm_le_euclidean _).trans_lt (h1.trans (by linarith))

theorem sep_window {P : Charts.Physical} {v : E} (a : Motion.Axes v) : ∀ᶠ n in atTop,
    ∃ D : Finset QuarticField.Site, P.ZoneWindow n (1/4) D ∧
      ∀ (c : ℝ) (Y : P.Folded a (factor P) n c),
        ∃ t : Bool → Bulk.Grid n D (PhysicalSpin.bond Y.G.w Y.G.matrix), ∀ s, SepNodes Y s (t s) := by
  have hρ : 20*width ≤ (1/4:ℝ) := by norm_num [width]
  filter_upwards [Charts.Physical.exists_grid_zone P a width_pos (width_small P) false hρ,
    Charts.Physical.exists_grid_zone P a width_pos (width_small P) true hρ] with n h₀ h₁
  obtain ⟨D,hD,h₀⟩ := h₀
  obtain ⟨D',hD',h₁⟩ := h₁
  have he : D' = D := Finset.ext fun z => (hD' z).trans (hD z).symm
  subst he
  refine ⟨D',hD,fun c Y => ?_⟩
  obtain ⟨w₀,t₀,ht₀⟩ := h₀ c Y
  obtain ⟨w₁,t₁,ht₁⟩ := h₁ c Y
  refine ⟨fun s => if s then t₁ else t₀,fun s => ?_⟩
  cases s
  · refine ⟨ht₀,fun z hz => (w₀ _ ⟨(ht₀ z hz).2,?_⟩).1⟩
    rw [(ht₀ z hz).1]
    exact (hD z).mp hz
  · refine ⟨ht₁,fun z hz => (w₁ _ ⟨(ht₁ z hz).2,?_⟩).1⟩
    rw [(ht₁ z hz).1]
    exact (hD z).mp hz

theorem sep_mesh : ∀ᶠ n in atTop, QuarticField.mesh n ≤ 1/16 :=
  Bulk.mesh_small.mono fun _ h => h.trans (by norm_num)

/-- The number of labels of the folded graph. -/
theorem sep_count {P : Charts.Physical} {v : E} {a : Motion.Axes v} {n k : ℕ} {c : ℝ}
    (Y : P.Folded a (factor P) n c) (e : Fin k ≃ Y.I) :
    (k:ℝ)*QuarticField.mesh n^3 ≤ c*(P.coordMeasure (factor P)).real univ := by
  have h := Charts.Physical.Folded.count (hℓ := width_pos) (hT := width_small P) Y
  rwa [← Fintype.card_congr e,Fintype.card_fin] at h

/-- Free diagonal of the tori, from their common free limits. -/
theorem sep_torus_diagonal {lam mu H : ℝ} {L : Collars.Lattices lam mu} {hH : 0 < H}
    (Q : Cubes L hH) {m : ℕ → ℕ} (hQ : ∀ i, Dyadic (Q.T i) (m i)) :
    ∃ C₀ : ℝ, ∀ i j, (cubeGrid L hH (Q.index i)).big.C j j ≤ C₀/(Q.T i).ε := by
  have h1 : (1:ℝ) ∈ ratios := ⟨by norm_num,by norm_num⟩
  obtain ⟨A⟩ := Q.scale id strictMono_id (fun _ => 1) (fun _ => h1) 1 h1 tendsto_const_nhds
  refine ⟨sepHeat A.a A.d 1,fun i j => ?_⟩
  rw [(hQ i).step]
  have h2 (u) : QuarticField.mesh (m i)^3 ≤ 1*(cubeGrid L hH (Q.index i)).big.w u := by
    rw [(hQ i).torus.volume,(hQ i).step,one_mul]
  exact sep_free_diagonal (A.first i) le_rfl h2 j

/-- Second moments of the chart laws, uniform in the mesh. -/
theorem sep_chart_moments {P : Charts.Physical} {v : E} {a : Motion.Axes v} {m : ℕ → ℕ} {c : ℝ}
    (Y : ∀ i, P.Folded a (factor P) (m i) c) {b : ℝ} (hb : 0 < b) {x : ℕ → ℝ}
    (hx : ∀ i, x i ∈ Icc (1:ℝ) 5) (C : ℕ → Cartesian P.R P.lam P.mu) (u : Bool)
    (hM : ∃ X : ℕ → Law, Law.Matched X (fun i => (C i).law (ramp P.R hb) (hx i) u)) :
    ∃ Q : ℝ, ∀ i (e : Fin (C i).n ≃ (Y i).I), (∀ j, (C i).G.w j = (Y i).G.w (e j)) →
      Free (C i).G (sepFold (Y i) (C i) e) → ∀ j,
        (∫ y, y j^2 ∂sepGibbs ((C i).law (ramp P.R hb) (hx i) u) (sepFold (Y i) (C i) e)) ≤
          Q/QuarticField.mesh (m i) := by
  obtain ⟨X,⟨A⟩⟩ := hM
  refine ⟨sepCost A.a A.d A.b (max c 1),fun i e hw hf j => ?_⟩
  have h2 (k) : QuarticField.mesh (m i)^3 ≤ max c 1*(C i).G.w k := by
    rw [hw]
    exact ((Y i).lower (e k)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ((Y i).valid.pos _).le)
  exact sep_mesh_second (L := (C i).law (ramp P.R hb) (hx i) u) hf (A.second i)
    (le_max_right _ _) h2 j

/-- The separation of the two annuli. The law of the chart is assumed to have common free
limits, which bounds its exterior mass. -/
theorem sep_separation {p : QuarticField.Parameters} (hz : p.field = 0) (surface : Surface.Inputs p) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (B : Budget), B.perBox = κ → boxBudget (1/4) ≤ B.boxes →
      ∀ {R b : ℝ} (K : Kernel R B) (hb : 0 < b), 8 ≤ R → 4 ≤ b →
      ∀ {v : E} (e : Motion.Axes v) (L : Collars.Lattices p.coupling p.mass) (N : ℕ),
        16*R ≤ (2:ℝ)^N →
      ∀ {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) (n₀ : ℕ) (c : ℝ)
        (P : Cubes L (show (0:ℝ) < 2^N by positivity)), (∀ i, Dyadic (P.T i) (i+n₀+1)) →
      ∀ (Y : ∀ i, (metric K p.positive p.mass).Folded e (factor (metric K p.positive p.mass)) (i+n₀+1) c)
        (C : ℕ → Cartesian R p.coupling p.mass),
        (∀ i, FoldedLaw (metric K p.positive p.mass) e (Y i) (C i)) →
        (∀ v, ∃ X : ℕ → Law, Law.Matched X (fun i => (C i).law (ramp R hb) (ha i) v)) →
        ∃ V M D : ℝ, 0 ≤ M ∧
          BufferInput B P (zero_lt_one.trans_le K.K.hR) hb ha C V M D := by
  obtain ⟨κ,hκ,hd⟩ := surface.distance
  refine ⟨κ,hκ,?_⟩
  intro B hB hbox R b K hb hR hb4 v e L N hN a ha n₀ c P hP Y C hC hM
  let Ph := metric K p.positive p.mass
  obtain ⟨s,hs⟩ := sep_side hR hN
  obtain ⟨C₀,hC₀⟩ := sep_torus_diagonal P hP
  obtain ⟨K₀,hK₀,hcoef⟩ := sep_coefficients p.positive p.mass
  choose Q hQ using fun u => sep_chart_moments (P := Ph) Y hb ha C u (hM u)
  let W := c*(Ph.coordMeasure (factor Ph)).real univ
  let V := max (((2:ℝ)^N)^3) W
  let D := max (2*C₀+K₀) (max (Q false) (Q true))
  refine ⟨V,0,D,le_rfl,buffers_from_geometry (w := 1/4) K.K.hR hN (by norm_num) le_rfl hbox ?_⟩
  have ht : Tendsto (fun i => i+n₀+1) atTop atTop :=
    tendsto_atTop_mono (fun i => by omega : ∀ i, i ≤ i+n₀+1) tendsto_id
  filter_upwards [ht.eventually (hd s),ht.eventually sep_mesh,ht.eventually (sep_window (P := Ph) e)]
    with i h1 h2 h3
  obtain ⟨Dw,hDw,h3⟩ := h3
  obtain ⟨t,ht'⟩ := h3 c (Y i)
  obtain ⟨e',hw,hf,hzone,htime,-⟩ := (hC i).label
  obtain ⟨g,hg,hE⟩ := (hC i).rows
  have hε := QuarticField.mesh_pos (i+n₀+1)
  have hfit : Periodic.Fits (i+n₀+1) s Dw := sep_fits (P := Ph) hDw h2 (by rw [hs]; exact hN)
  rw [hB]
  refine sep_data (P := Ph) (Y := Y i) (C := C i) (e := e') (g := g) (C₀ := C₀) (K := K₀)
    hz rfl rfl hκ h1 h2 (hP i) hs hfit hDw hb hb4 (ha i) ht' hw hf hzone htime hg hE ?_
    (le_max_left _ _) ?_ (hC₀ i) hK₀ (le_max_left _ _) (hcoef (i+n₀+1))
  · rw [(hP i).step]
    exact (sep_count (Y i) e').trans (le_max_right _ _)
  · intro u j
    rw [(hP i).step]
    refine (hQ u i e' hw hf j).trans (div_le_div_of_nonneg_right ?_ hε.le)
    cases u
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

end Ordered.Profile.Built
end
