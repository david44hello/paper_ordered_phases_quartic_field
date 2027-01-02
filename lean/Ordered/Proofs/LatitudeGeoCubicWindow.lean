-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicRows
public import Ordered.Proofs.LatitudeGeoFold
public import Ordered.Proofs.BulkGrid

/-! The folded cubic mesh is the cubic lattice near the window. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

/-- A set W of radii on copy s with a flat neighborhood of width 5r. -/
structure CubicBand (P : Physical) (F : Factor P) (s : Bool) (W : Set ℝ) where
  r : ℝ
  lo : ℝ
  hi : ℝ
  pos : 0 < r
  low : P.R+4*r ≤ lo
  high : hi ≤ 5*P.R-4*r
  inside : W ⊆ Icc (lo+5*r) (hi-5*r)
  value : ∀ z : E, ‖z‖ ∈ Ioo lo hi →
    F.f (P.heightTime s ‖z‖) = P.profile (P.heightTime s ‖z‖) ∧ P.profile (P.heightTime s ‖z‖) = ‖z‖/P.R

/-- The labels of a band. -/
def Folded.CubicInner {P : Physical} {v : E} {a : Motion.Axes v} {F : Factor P} {n : ℕ} {C : ℝ}
    (Y : P.Folded a F n C) (s : Bool) (W : Set ℝ) (i : Y.I) : Prop :=
  Y.copy i = s ∧ ‖lattice n (Y.site i)‖ ∈ W

variable (P : Physical) {v : E} (a : Motion.Axes v) {F : Factor P} {s : Bool} {W : Set ℝ} (B : P.CubicBand F s W)

/-- Labels at which the graph is the exact cubic lattice. -/
def cubic_flatZone (n : ℕ) : Set Site := {z | ‖lattice n z‖ ∈ Ioo (B.lo+2*B.r) (B.hi-2*B.r)}

theorem cubic_flat_conformal {z : E} (hz : ‖z‖ ∈ Ioo B.lo B.hi) : P.conformal F s z = 1 := by
  have hr := P.radius_pos
  obtain ⟨h1,h2⟩ := B.value z hz
  have hz0 : ‖z‖ ≠ 0 := by linarith [hz.1,B.low,B.pos]
  unfold conformal
  rw [h1,h2]
  field_simp

theorem cubic_step_norm (n : ℕ) (z : Site) (d : Cubic.Direction) :
    ‖lattice n (Grid.step z d) - lattice n z‖ = mesh n := by
  have h1 := CubicWindow.gap_norm (mesh n) (lattice n z) (Grid.step z d)
  have h2 : CubicWindow.gap (mesh n) (fun k => lattice n z k) (Grid.step z d) = mesh n^2 := by
    obtain ⟨k,b⟩ := d
    rw [CubicWindow.gap_step]
    have h3 : CubicWindow.gap (mesh n) (fun k => lattice n z k) z = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      change (mesh n * z j - mesh n * z j)^2 = 0
      simp
    rw [h3]
    change 0 + (_*(2*mesh n*(mesh n * z k - mesh n * z k)) + mesh n^2) = _
    ring
  rw [h2] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (mesh_pos n).le).mp h1.symm

theorem cubic_step_region {n : ℕ} (hs : 32*mesh n ≤ B.r) {z : Site} (hz : z ∈ P.cubic_flatZone B n) (d : Cubic.Direction) :
    ‖lattice n (Grid.step z d)‖ ∈ Ioo B.lo B.hi := by
  have hr := P.radius_pos
  have hb := B.pos
  have hbl := B.low
  have hbh := B.high
  have h1 := cubic_step_norm n z d
  have h2 := norm_sub_norm_le (lattice n (Grid.step z d)) (lattice n z)
  have h3 := norm_sub_norm_le (lattice n z) (lattice n (Grid.step z d))
  rw [norm_sub_rev] at h3
  obtain ⟨h4,h5⟩ := hz
  constructor <;> linarith

theorem cubic_adj_step {x y : Site} : adj x y ↔ ∃ d : Cubic.Direction, Grid.step x d = y := by
  have he (d : Cubic.Direction) : Grid.step x d = Bulk.neighbor x d := by
    funext j
    by_cases hj : j = d.1
    · subst j
      simp [Grid.step,Bulk.neighbor,QuarticField.shift]
    · simp [Grid.step,Bulk.neighbor,QuarticField.shift,hj]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := Bulk.neighbor_adj h
    exact ⟨d,(he d).trans hd⟩
  · rintro ⟨d,rfl⟩
    rw [he]
    exact Bulk.adj_neighbor x d

theorem cubic_box_near {h : ℝ} (hh : 0 ≤ h) {z w : E} (hz : ∀ k, |z k - w k| ≤ h/2) : ‖z - w‖ ≤ h := by
  apply le_of_sq_le_sq _ hh
  rw [CubicWindow.norm_sum]
  have hk (k : Fin 3) : (z - w) k^2 ≤ h^2/4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hz k) 2
    rw [sq_abs] at h1
    change (z k - w k)^2 ≤ _
    linarith
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  simp
  nlinarith [sq_nonneg h]

theorem cubic_box_volume {h : ℝ} (hh : 0 ≤ h) (w : E) :
    MeasurableSet {z : E | ∀ k, |z k - w k| ≤ h/2} ∧
    volume {z : E | ∀ k, |z k - w k| ≤ h/2} = ENNReal.ofReal (h^3) := by
  have he : {z : E | ∀ k, |z k - w k| ≤ h/2} = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
      Set.pi univ fun k => Icc (w k - h/2) (w k + h/2) := by
    ext z
    simp only [mem_ofPred_eq,Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_imp_iff,Set.mem_Icc,abs_le]
    refine forall_congr' fun k => ?_
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hm : MeasurableSet (Set.pi univ fun k : Fin 3 => Icc (w k - h/2) (w k + h/2)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [he]
  refine ⟨(PiLp.volume_preserving_ofLp (Fin 3)).measurable hm,?_⟩
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hm.nullMeasurableSet,volume_pi_pi]
  simp only [Real.volume_Icc]
  rw [Finset.prod_congr rfl fun k _ => by rw [show w k + h/2 - (w k - h/2) = h by ring]]
  simp [ENNReal.ofReal_pow hh]

variable {a} {n : ℕ} {C : ℝ} (Y : P.Folded a F n C)

theorem cubic_flat_weight (hs : 32*mesh n ≤ B.r) (i : Y.I) (hc : Y.copy i = s) (hz : Y.site i ∈ P.cubic_flatZone B n) :
    Y.G.w i = mesh n^3 := by
  have hr := P.radius_pos
  have hb := B.pos
  have hbl := B.low
  have hbh := B.high
  have hp := mesh_pos n
  let w := lattice n (Y.site i)
  let S : Set E := {z | ∀ k, |z k - w k| ≤ mesh n/2}
  obtain ⟨hSm,hSv⟩ := cubic_box_volume hp.le w
  have hflat : ∀ z ∈ S, ‖z‖ ∈ Ioo B.lo B.hi := by
    intro z hzS
    have h1 := cubic_box_near hp.le hzS
    have h2 := norm_sub_norm_le z w
    have h3 := norm_sub_norm_le w z
    rw [norm_sub_rev] at h3
    obtain ⟨h4,h5⟩ := hz
    constructor <;> linarith
  have hmass : Y.G.w i = (P.coordMeasure F).real {x | Y.cells.site x = i} := by
    rw [Y.cells.mass,Y.exact,one_mul]
  have hae : {x | Y.cells.site x = i} =ᵐ[P.coordMeasure F]
      {x | P.arc x = s ∧ P.place a x ∈ S} := by
    apply Filter.eventuallyEq_set.mpr
    filter_upwards [Y.whole i ⟨by linarith [hz.1],by linarith [hz.2]⟩] with x hx
    rw [hc] at hx
    exact hx
  have hpush : ((P.coordMeasure F).restrict {x | P.arc x = s}).map (P.place a) S =
      (volume.restrict P.shell).withDensity
        (fun z => ENNReal.ofReal (P.conformal F s z ^ 3)) S := by rw [P.push]
  have hcap : S ∩ P.shell = S := inter_eq_left.mpr fun z hzS => show ‖z‖ ∈ Icc P.R (5*P.R) from
    ⟨by linarith [(hflat z hzS).1],by linarith [(hflat z hzS).2]⟩
  rw [Measure.map_apply (P.place_measurable a) hSm,Measure.restrict_apply ((P.place_measurable a) hSm),
    withDensity_apply _ hSm,Measure.restrict_restrict hSm,hcap,
    setLIntegral_congr_fun (g := fun _ => 1) hSm fun z hzS => by
      simp only [P.cubic_flat_conformal B (hflat z hzS),one_pow,ENNReal.ofReal_one],setLIntegral_one,hSv] at hpush
  have hset : {x | P.arc x = s ∧ P.place a x ∈ S} = P.place a ⁻¹' S ∩ {x | P.arc x = s} := by
    ext x
    exact and_comm
  rw [hmass,measureReal_congr hae,measureReal_def,hset,hpush,ENNReal.toReal_ofReal (by positivity)]

/-- The first copy is an exact cubic lattice on the flat zone. -/
theorem cubic_folded_flat (hs : 32*mesh n ≤ B.r) :
    CubicWindow.Flat Y.G (mesh n) Y.site (fun i => Y.copy i = s) (P.cubic_flatZone B n) := by
  have hr := P.radius_pos
  have hb := B.pos
  have hbl := B.low
  have hbh := B.high
  have hin {z : Site} (hz : ‖lattice n z‖ ∈ Ioo B.lo B.hi) : lattice n z ∈ P.shell :=
    ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hfl {z : Site} (hz : z ∈ P.cubic_flatZone B n) : ‖lattice n z‖ ∈ Ioo B.lo B.hi :=
    ⟨by linarith [hz.1],by linarith [hz.2]⟩
  refine ⟨mesh_pos n,?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,h1,h2⟩ := (Y.member z s).mpr (hin (hfl hz))
    exact ⟨i,h2,h1⟩
  · intro z hz d
    obtain ⟨i,h1,h2⟩ := (Y.member _ s).mpr (hin (P.cubic_step_region B hs hz d))
    exact ⟨i,h2,h1⟩
  · intro i j hi hj he
    exact Y.inj (Prod.ext he (hi.trans hj.symm))
  · exact fun i hi hz => P.cubic_flat_weight B Y hs i hi hz
  · intro i j hi hz
    by_cases hj : Y.copy j = s
    · rw [Y.same i j (hi.trans hj.symm)]
      by_cases ha : adj (Y.site i) (Y.site j)
      · obtain ⟨d,hd⟩ := cubic_adj_step.mp ha
        have h1 := P.cubic_flat_conformal B (hfl hz)
        have h2 := P.cubic_flat_conformal B (P.cubic_step_region B hs hz d)
        rw [hd] at h2
        rw [ite_eq_left ha,ite_eq_left ⟨hj,d,hd⟩,hi,hj,h1,h2,mul_one,Real.sqrt_one,mul_one]
      · rw [ite_eq_right ha,ite_eq_right fun h => ha (cubic_adj_step.mpr h.2)]
    · have h1 : ¬(Y.site i = Y.site j ∧ ∃ z, adj (Y.site i) z ∧ lattice n z ∉ P.shell) := by
        rintro ⟨-,z,hz1,hz2⟩
        obtain ⟨d,hd⟩ := cubic_adj_step.mp hz1
        exact hz2 (hd ▸ hin (P.cubic_step_region B hs hz d))
      have h2 : ¬(Y.copy j = s ∧ ∃ d, Grid.step (Y.site i) d = Y.site j) := fun h => hj h.1
      rw [Y.cross i j (fun h => hj (h.symm.trans hi)),ite_eq_right h1,ite_eq_right h2]

/-- Every label of the band has a flat ball of radius 2r. -/
theorem cubic_inner_room {i : Y.I} (hi : Y.CubicInner s W i) :
    CubicWindow.Flat.Room (mesh n) Y.site (P.cubic_flatZone B n) i (2*B.r) := by
  have hb := B.pos
  intro z hz
  have h1 : CubicWindow.gap (mesh n) (CubicWindow.Flat.center (mesh n) Y.site i) z =
      ‖lattice n z - lattice n (Y.site i)‖^2 := CubicWindow.gap_norm (mesh n) (lattice n (Y.site i)) z
  rw [h1] at hz
  have h2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hz
  have h3 := norm_sub_norm_le (lattice n z) (lattice n (Y.site i))
  have h4 := norm_sub_norm_le (lattice n (Y.site i)) (lattice n z)
  rw [norm_sub_rev] at h4
  obtain ⟨h5,h6⟩ := B.inside hi.2
  constructor <;> linarith

theorem cubic_mesh_limit : Tendsto mesh atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)

theorem cubic_folded_mass {P : Physical} {a : Motion.Axes v} {F : Factor P} (Y : P.Folded a F n C) :
    ∑ i, Y.G.w i = (P.coordMeasure F).real univ := by
  have h := Y.cells.sum_eq (fun _ => 1)
  simp only [Y.exact,mul_one,integral_const,smul_eq_mul] at h
  exact h.symm

variable (a)

/-- Constant of all comparisons in the band. -/
def cubic_windowConst (A₀ : ℝ) : ℝ := CubicWindow.Flat.compareConst A₀ B.r

/-- Uniform bounds in a band. The third one holds for every bounded coupling which is Lipschitz where the metric is flat. -/
theorem cubic_window_bounds (C A₀ Q Λ : ℝ) (hΛ : 0 ≤ Λ) : ∃ M : ℝ, ∀ᶠ n in atTop,
    ∀ Y : P.Folded a F n C, Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀ →
      ∀ i, Y.CubicInner s W i →
        |Y.valid.C i i - QuarticField.green n 0| ≤ M ∧
        |mesh n ^ 3 * (∑' z : Site, QuarticField.green n z ^ 3) - Y.G.row Y.valid.C 1 i| ≤ M ∧
        ∀ q : Y.I → ℝ, (∀ j, |q j| ≤ Q) → (∀ j k, Y.copy j = s → Y.copy k = s →
          ‖lattice n (Y.site j)‖ ∈ Ioo B.lo B.hi → ‖lattice n (Y.site k)‖ ∈ Ioo B.lo B.hi →
          |q j - q k| ≤ Λ*‖lattice n (Y.site k) - lattice n (Y.site j)‖) →
          |Y.G.increment Y.valid.C q i| ≤ M := by
  have hρ := B.pos
  obtain ⟨K,-,hK⟩ := CubicWindow.square_sum B.r hρ
  obtain ⟨T,hT'⟩ := CubicWindow.tail_bounded hρ
  let M := P.cubic_windowConst B A₀
  let V := (P.coordMeasure F).real univ
  refine ⟨max M (max (T + 5*M*K + 3*M^3*V + M^2) (4*Λ*(34992*K + M^3*B.r*V) + 2*Q*M^2)),?_⟩
  filter_upwards [cubic_mesh_limit.eventually (gt_mem_nhds (by positivity : 0 < min 1 (B.r/32)))] with n hn
  intro Y hp i hi
  have h1 : mesh n ≤ 1 := hn.le.trans (min_le_left _ _)
  have hs : 32*mesh n ≤ B.r := by linarith [hn.le.trans (min_le_right _ _)]
  have hm := mesh_pos n
  have X := P.cubic_folded_flat B Y hs
  have hroom := P.cubic_inner_room B Y hi
  rw [CubicWindow.green_eq]
  refine ⟨?_,?_,fun q hq hl => ?_⟩
  · have := X.compare hp Y.valid hi.1 hρ (by linarith) hroom (Y.site i)
      (by rw [CubicWindow.Flat.gap_self]; positivity)
    rw [X.diagonal_error Y.valid hi.1] at this
    exact this.trans (le_max_left _ _)
  · have := X.cube_bound hp hρ (cubic_folded_mass Y).le Y.valid hi.1 (by linarith) h1 hroom
      (hK _ hm h1) (hT' _ hm h1 (by linarith))
    have he : Y.G.row Y.valid.C 1 i = ∑ j, Y.G.w j*Y.valid.C i j^3 := by
      simp [Mesh.row]
    rw [he]
    exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hin {z : Site} (hz : z ∈ P.cubic_flatZone B n) : ‖lattice n z‖ ∈ Ioo B.lo B.hi :=
      ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have := X.increment_bound hp hρ (cubic_folded_mass Y).le Y.valid hi.1 (by linarith) hroom (hK _ hm h1) q hq hΛ
      fun j hj => by
        have h2 := hl i j hi.1 hj.1 (hin (hroom _ (by rw [CubicWindow.Flat.gap_self]; positivity)))
          (hin (hroom _ (hj.2.trans_le (pow_le_pow_left₀ hρ.le (by linarith) 2))))
        refine h2.trans_eq ?_
        congr 2
        ext k
        change mesh n * (Y.site j k : ℝ) - mesh n * (Y.site i k : ℝ) = mesh n * ((Y.site j k - Y.site i k : ℤ) : ℝ)
        push_cast
        ring
    exact this.trans ((le_max_right _ _).trans (le_max_right _ _))

end Ordered.Charts.Physical
end
