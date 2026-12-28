-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeLabelControl
public import Ordered.Proofs.LatitudeGeoFold
public import Ordered.Proofs.LatitudeGeoHeat
public import Ordered.Proofs.LatitudeGeoWeak
public import Ordered.Proofs.LatitudeGeoLimit
public import Ordered.Proofs.LatitudeGeoRingDiagonal
public import Ordered.Proofs.LatitudeGeoRingCube
public import Ordered.Proofs.LatitudeGeoCubic
public import Ordered.Proofs.LatitudeGeoMatch

/-! Assemble the geometry of one annulus from the two graph families.
The bare mass is the one of the infinite lattice on the window and a cell
average of the ring limit elsewhere. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Topology Classical ENNReal
namespace Ordered.Profile.Annular.Data
open Pressure RingModes WeakSlabs Charts

variable {R b lam mu : ℝ} {v : E} {B : Budget} {L : Collars.Lattices lam mu}
    {D : ℕ → Traces} {hl : 0 < lam} {cylinder : Cylinder R}
    (A : Data B L hl R b D cylinder) (a : Motion.Axes v) (c : E) {d h k : ℝ}
attribute [local instance] gridTime gridAngle gridRings

namespace MetricData
variable {A}

/-- The numerical bounds may be increased at the same smoothing width. -/
def enlarge (M : A.MetricData d h k) {d' h' : ℝ} (hd : d ≤ d') (hh : h ≤ h') :
    A.MetricData d' h' k :=
  ⟨M.width,M.pos,M.small,M.heat.trans hh,M.volume.trans hd,M.lower,M.base,
    M.upper.trans hd,M.energy.trans hd⟩

theorem exists_data (A : Data B L hl R b D cylinder) :
    ∃ d h k : ℝ, Nonempty (A.MetricData d h k) := by
  have hp := A.metric.period_pos
  let w := A.metric.period/40
  have hw : 0 < w := by positivity
  have hs : 20*w < A.metric.period := by unfold w; linarith
  let d₁ := 25^3 * (Collars.period R * (4*Real.pi*R^2))
  let d₂ := 25 * (Model.slope lam (Model.slopeBound A.metric hw hs) ^ 2 *
    (Collars.period R * (4*Real.pi*R^2)))
  exact ⟨max d₁ (max (lam*5) d₂),_,lam/25,⟨w,hw,hs,le_rfl,le_max_left _ _,by positivity,
    by linarith,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩⟩

theorem heat_mono {I : Type} [Fintype I] {G : Mesh I} {s t : ℝ} (hs : s ≤ t)
    (h : Thermal.MarkovHeatSemigroup G.w G.matrix G.kernel s) :
    Thermal.MarkovHeatSemigroup G.w G.matrix G.kernel t :=
  { h with
    hA₀ := h.hA₀.trans_le hs
    heat_bound := fun u hu x y => (h.heat_bound u hu x y).trans
      (mul_le_mul_of_nonneg_right hs (by positivity)) }

end MetricData

section Mesh
variable {A} (M : A.MetricData d h k) {n : ℕ} {C : ℝ}
  (Y : A.metric.Folded a M.factor n C) (p : Parameters) (g : Coordinates → ℝ)

/-- The remainder of the infinite lattice on inner labels, a cell average elsewhere. -/
def cubicResidual (i : Y.I) : ℝ :=
  if Y.Inner i then p.mass + 12*p.coupling*(Y.valid.C i i - QuarticField.green n 0) +
    96*(p.coupling^2 * QuarticField.mesh n^3 * (∑' z : Site, QuarticField.green n z ^ 3) -
      p.coupling * Y.G.row Y.valid.C Y.quartic i)
  else Y.cells.avg g i

/-- One physical graph on the folded mesh. -/
def cubicGraph (hY : Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel h)
    (hv : M.measure.real univ ≤ d) (he : Y.G.energy Y.quartic ≤ d)
    (hr : ∀ i, |cubicResidual a M Y p g i| ≤ d) : ScaleEvolution.Grid M.measure d h k where
  I := Y.I
  mesh := {
    G := Y.G
    valid := Y.valid
    heat := hY
    k := Y.quartic
    residual := cubicResidual a M Y p g
    lower := M.lower
    lam i := by
      have hf := A.metric.smooth_bounds M.pos M.small (Y.time i)
      have hp : 1 ≤ A.metric.profile (Y.time i) := (Y.quartic_range i).1
      have hz := M.base
      refine (le_div_iff₀ (zero_lt_one.trans_le hf.1)).mpr ?_
      have h₁ := mul_le_mul_of_nonneg_left hf.2 M.lower.le
      have h₂ := mul_le_mul_of_nonneg_left hp hl.le
      exact h₁.trans (hz.trans (by simpa only [mul_one] using! h₂))
    upper i := by
      have hf := A.metric.smooth_bounds M.pos M.small (Y.time i)
      have hp : A.metric.profile (Y.time i) ≤ 5 := (Y.quartic_range i).2
      refine le_trans ?_ M.upper
      refine (div_le_iff₀ (zero_lt_one.trans_le hf.1)).mpr ?_
      have h₁ := mul_le_mul_of_nonneg_left hp hl.le
      exact h₁.trans (le_mul_of_one_le_right (by positivity) hf.1)
    mass := hr
    vol := by
      have hs := Y.cells.sum_eq (fun _ => 1)
      simp only [Y.exact,mul_one,integral_const,smul_eq_mul] at hs
      exact hs.symm.trans_le hv
    energy := he }
  cells := Y.cells

/-- The finite bounds which allow a folded mesh to enter the comparison. -/
structure CubicBounds : Prop where
  heat : Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel h
  volume : M.measure.real univ ≤ d
  energy : Y.G.energy Y.quartic ≤ d
  residual : ∀ i, |cubicResidual a M Y p g i| ≤ d

end Mesh

section Family
variable {A} {M : A.MetricData d h k} {n : ℕ → ℕ} {C : ℝ} {p : Parameters} {g : Coordinates → ℝ}
  (hn : Tendsto n atTop atTop) (hC : 1 ≤ C)
  (Y : ∀ i, A.metric.Folded a M.factor (n i) C) (hY : ∀ i, CubicBounds a M (Y i) p g)
  (W : ℕ → Finset Site) (hW : ∀ i, Bulk.Window (n i) R (W i))
  (hi : ∀ i z, (Y i).Inner z → (Y i).G.w z = QuarticField.mesh (n i) ^ 3 ∧ (Y i).quartic z = lam)
  (t : ∀ i, Bulk.Grid (n i) (W i) (PhysicalSpin.bond (Y i).G.w (Y i).G.matrix))
  (ht : ∀ i, ∀ z ∈ W i, (Y i).site ((t i).node z) = z ∧ (Y i).copy ((t i).node z) = false)
  (hp : p.coupling = lam) (hz : p.field = 0)

include hW ht in
theorem node_inner (i : ℕ) (z : ↥(W i)) : (Y i).Inner ((t i).node z.val) := by
  obtain ⟨hs,hc⟩ := ht i z.val z.property
  refine ⟨hc,?_⟩
  rw [hs]
  exact (hW i z.val).mp z.property

def cubicFamily : ScaleEvolution.Grid.Cartesian M.measure d h k R p where
  grids i := cubicGraph a M (Y i) p g (hY i).heat (hY i).volume (hY i).energy (hY i).residual
  index := n
  fine := hn
  sites := W
  covers := Eventually.of_forall hW
  patch i := {
    chart := t i
    volume z := (hi i _ (node_inner a Y W hW t ht i z)).1
    coupling z := (hi i _ (node_inner a Y W hW t ht i z)).2.trans hp.symm
    mass z := by
      refine (ite_eq_left (node_inner a Y W hW t ht i z)).trans ?_
      simp only [Bulk.remainder,ScaleEvolution.Physical.Data.graph,Mesh.scale,Scale.single,
        Mesh.row,cubicGraph,mul_assoc]
      rfl }
  zero := hz
  volumes := ⟨C,hC,Eventually.of_forall fun i => (Y i).lower⟩

theorem cubic_inside (i : ℕ) :
    M.inside (cubicFamily a hn hC Y hY W hW hi t ht hp hz) i = (Y i).window := by
  ext x
  constructor
  · rintro ⟨z,he⟩
    have h := node_inner a Y W hW t ht i z
    have he' : (t i).node z.val = (Y i).vertex x := he
    change (Y i).Inner ((Y i).vertex x)
    rwa [← he']
  · rintro ⟨hc,hx⟩
    have hz' : (Y i).site ((Y i).vertex x) ∈ W i := (hW i _).mpr hx
    refine ⟨⟨_,hz'⟩,(Y i).inj ?_⟩
    obtain ⟨hs,hv⟩ := ht i _ hz'
    exact Prod.ext hs (hv.trans hc.symm)

/-- The position of an inner cell is its lattice point. -/
theorem cubic_center (i : ℕ) (x : Coordinates) :
    (cubicFamily a hn hC Y hY W hW hi t ht hp hz).centers c i x =
      if x ∈ (Y i).window then coord (Charts.Physical.lattice (n i) ((Y i).site ((Y i).vertex x)) + c)
      else coord c := by
  let U := cubicFamily a hn hC Y hY W hW hi t ht hp hz
  split
  next hx =>
    have hc := hx.1
    have hz' : (Y i).site ((Y i).vertex x) ∈ W i := (hW i _).mpr hx.2
    obtain ⟨hs,hv⟩ := ht i _ hz'
    have he : (t i).node ((Y i).site ((Y i).vertex x)) = (Y i).vertex x :=
      (Y i).inj (Prod.ext hs (hv.trans hc.symm))
    have h := (U.patch i).position_eq c ⟨_,hz'⟩
    change (U.patch i).position c ((t i).node _) = _ at h
    rw [he] at h
    refine h.trans ?_
    rw [map_add,Charts.Physical.lattice,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  next hx =>
    rw [← cubic_inside a hn hC Y hY W hW hi t ht hp hz] at hx
    exact dite_eq_right hx

end Family

section Glue
variable {μ : Measure Coordinates} [IsFiniteMeasure μ]

theorem constant_limit {g : Coordinates → ℝ} (hg : Measurable g) : Converges μ (fun _ => g) g :=
  Converges.ae (fun _ => hg) (ae_of_all _ fun _ => tendsto_const_nhds)

theorem limit_congr {u : ℕ → Coordinates → ℝ} {f g : Coordinates → ℝ} (hu : Converges μ u f)
    (h : f =ᵐ[μ] g) : Converges μ u g := ⟨hu.meas,hu.lim.congr_right h⟩

/-- Extend a limit known on a varying window by a fixed function. -/
theorem fill {u : ℕ → Coordinates → ℝ} {f g : Coordinates → ℝ} {W : ℕ → Set Coordinates}
    {Z : Set Coordinates} (hu : Converges μ (fun i => (W i).indicator (u i)) (Z.indicator f))
    (hg : Measurable g) (hm : ∀ i, MeasurableSet (W i))
    (hw : ∀ᵐ x ∂μ, ∀ᶠ i in atTop, x ∈ W i ↔ x ∈ Z) (he : ∀ᵐ x ∂μ, x ∈ Z → f x = g x) :
    Converges μ (fun i x => if x ∈ W i then u i x else g x) g := by
  have h := hu.paste (constant_limit hg) hm hw
  refine limit_congr (h.congr (g := Z.indicator (Z.indicator f) + Zᶜ.indicator g) ?_ fun _ => rfl) ?_
  · intro i x
    by_cases hx : x ∈ W i <;> simp [hx]
  · filter_upwards [he] with x hx
    by_cases h : x ∈ Z
    · simp [h,hx h]
    · simp [h]

theorem limit_bound {u : ℕ → Coordinates → ℝ} {f : Coordinates → ℝ} {Q : ℝ}
    (hu : Converges μ u f) (hb : ∀ i x, |u i x| ≤ Q) : ∀ᵐ x ∂μ, |f x| ≤ Q := by
  obtain ⟨r,-,hr⟩ := hu.lim.exists_seq_tendsto_ae
  filter_upwards [hr] with x hx
  exact le_of_tendsto hx.abs (Eventually.of_forall fun i => hb _ x)

end Glue

section Space
variable {A} (M : A.MetricData d h k)

theorem clock_meas : Measurable A.metric.clock := (AxisCells.rep_measurable _).comp measurable_fst

theorem coupling_meas : Measurable M.coupling := by
  have hf : Measurable M.factor.f := (M.factor.continuous.pow 2).measurable
  have hc : Measurable (clipped R) := by unfold clipped; exact (measurable_const.max
    (measurable_const.min (continuous_profile R).measurable))
  exact ((hc.comp clock_meas).const_mul lam).div (hf.comp clock_meas)

theorem limiting_meas (S : A.metric.HeatFamily M.factor) {D₁ D₃ : Coordinates → ℝ}
    (h₁ : Measurable D₁) (h₃ : Measurable D₃) :
    Measurable (M.limitingMass S.kernel D₁ D₃) := by
  have ht := clock_meas (A := A)
  have ha : Measurable (fun x => A.metric.profile (A.metric.clock x)) :=
    (show Measurable A.metric.profile by unfold Charts.Physical.profile; fun_prop).comp ht
  have hf : Measurable (fun x => M.factor.f (A.metric.clock x)) :=
    (M.factor.continuous.pow 2).measurable.comp ht
  have hv : Measurable (fun x => M.factor.potential (A.metric.clock x)) :=
    M.factor.potential_cont.measurable.comp ht
  have hk : Measurable (fun x => A.metric.k (A.metric.profile (A.metric.clock x))
      (M.factor.f (A.metric.clock x))) := (ha.const_mul _).div hf
  have hr : Measurable (Heat.resolventCut (fun t => (S.kernel t).val) 0) := by
    unfold Heat.resolventCut
    have hm : Measurable (fun z : (Coordinates × Coordinates) × ℝ =>
        Real.exp (-1*z.2) * (S.kernel z.2).val z.1) :=
      (by fun_prop : Measurable (fun z : (Coordinates × Coordinates) × ℝ =>
        Real.exp (-1*z.2))).mul S.measurable
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hc : Measurable (M.correction S.kernel) := by
    unfold MetricData.correction
    have hm : Measurable (fun z : Coordinates × Coordinates =>
        (A.metric.k (A.metric.profile (A.metric.clock z.1)) (M.factor.f (A.metric.clock z.1)) -
          A.metric.k (A.metric.profile (A.metric.clock z.2)) (M.factor.f (A.metric.clock z.2))) *
          Heat.resolventCut (fun t => (S.kernel t).val) 0 z ^ 3) :=
      ((hk.comp measurable_fst).sub (hk.comp measurable_snd)).mul (hr.pow_const 3)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hd : Measurable A.metric.dR := by
    unfold Charts.Physical.dR Charts.Physical.B Charts.Physical.J
    fun_prop
  unfold MetricData.limitingMass Charts.Physical.ringE Charts.Physical.bracket
  exact ((((hv.sub_const 1).add ((hd.comp ha).div (hf.pow_const 2))).add
    ((hk.const_mul 12).mul h₁)).add ((((hk.pow_const 2).mul h₃).add (hk.mul hc)).const_mul 96)).div_const 2

end Space

/-- On the zone the placed point is the Euclidean point of the first copy. -/
theorem placed_eq (x : Coordinates) : A.placedPoint a c (A.regular a) x =
    if x ∈ A.metric.zoneSet then coord (A.metric.place a x + c) else coord c := by
  have hz : x ∈ A.metric.zoneSet ↔ rise R (A.metric.clock x) ∈ Ioo (8/5:ℝ) 4 :=
    MetricData.zone_iff A x
  unfold placedPoint
  by_cases h : rise R (A.metric.clock x) ∈ Ioo (8/5:ℝ) 4
  · have ht : A.metric.clock x < A.metric.period/2 := (hz.mpr h).2
    have he : A.metric.profile (A.metric.clock x) = rise R (A.metric.clock x) := by
      unfold Charts.Physical.profile
      rw [min_eq_left (by linarith)]
      rfl
    rw [ite_eq_left (hz.mpr h)]
    refine (ite_eq_left h).trans (congrArg coord ?_)
    rw [Charts.Physical.place,he,add_comm]
    rfl
  · rw [ite_eq_right (fun e => h (hz.mp e))]
    exact ite_eq_right h

theorem cast_parts (K : Cylinder R) {B B' : Budget} (h : withConstants B = B') :
    (cast (congrArg (Kernel R) h) (K.kernel B)).K.BR1 = K.K.B ∧
      (cast (congrArg (Kernel R) h) (K.kernel B)).K.JR1 = K.K.J := by
  subst h
  exact ⟨rfl,rfl⟩

theorem mesh_limit : Tendsto QuarticField.mesh atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num : (2:ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)

def innerCost (lam mu Q : ℝ) := |mu| + 12*lam*Q + 96*(lam^2*Q+lam*Q)

theorem inner_bound {A : Data B L hl R b D cylinder} (M : A.MetricData d h k) {n : ℕ} {C Q : ℝ}
    (Y : A.metric.Folded a M.factor n C) {p : Parameters} {g : Coordinates → ℝ}
    (hp : p.coupling = lam) (hm : p.mass = mu) (hk : ∀ i, Y.Inner i → Y.quartic i = lam)
    (hQ : ∀ i, Y.Inner i → |Y.valid.C i i - QuarticField.green n 0| ≤ Q ∧
      |QuarticField.mesh n ^ 3 * (∑' z : Site, QuarticField.green n z ^ 3) - Y.G.row Y.valid.C 1 i| ≤ Q ∧
      |Y.G.increment Y.valid.C Y.quartic i| ≤ Q)
    (hg : ∀ x, |g x| ≤ d) (hd : innerCost lam mu Q ≤ d) (i : Y.I) :
    |cubicResidual a M Y p g i| ≤ d := by
  unfold cubicResidual
  split
  next hi =>
    obtain ⟨h₁,h₂,h₃⟩ := hQ i hi
    have he := Y.G.split_bracket Y.valid.C Y.quartic i
      (QuarticField.mesh n ^ 3 * (∑' z : Site, QuarticField.green n z ^ 3))
    rw [hk i hi,Charts.Physical.bracket] at he
    rw [hp,hm,mul_assoc (lam^2),he]
    have hx := abs_le.mp h₁
    have hy := abs_le.mp h₂
    have hz := abs_le.mp h₃
    have hq : 0 < lam^2 := by positivity
    refine le_trans (abs_le.mpr ⟨?_,?_⟩) hd <;> unfold innerCost
    · nlinarith [neg_abs_le mu,mul_le_mul_of_nonneg_left hx.1 hl.le,
        mul_le_mul_of_nonneg_left hy.1 hq.le,mul_le_mul_of_nonneg_left hz.1 hl.le]
    · nlinarith [le_abs_self mu,mul_le_mul_of_nonneg_left hx.2 hl.le,
        mul_le_mul_of_nonneg_left hy.2 hq.le,mul_le_mul_of_nonneg_left hz.2 hl.le]
  next => exact Y.cells.avg_bound Y.valid (ae_of_all _ hg) i

theorem exists_geometry (many : Tendsto A.count atTop atTop) {p : Parameters}
    (hp : p.coupling = lam) (hm : p.mass = mu) (hz : p.field = 0) :
    Nonempty (A.Geometry a c (A.regular a) p) := by
  obtain ⟨d₁,h₁,k,⟨M₁⟩⟩ := MetricData.exists_data A
  obtain ⟨d₀,lower,hlow⟩ := M₁.ring_bound
  obtain ⟨S,hS⟩ := A.metric.exists_heat M₁.pos M₁.small
  obtain ⟨C,hC,hmesh⟩ := A.metric.exists_folded a M₁.pos M₁.small
  obtain ⟨A₀,hA,hheat⟩ := A.metric.folded_heat a M₁.pos M₁.small C
  obtain ⟨E₀,hE⟩ := A.metric.folded_energy a M₁.pos M₁.small C
  obtain ⟨Q,hQ⟩ := A.metric.cubic_bounds a M₁.pos M₁.small C A₀
  obtain ⟨dd,hd⟩ := Finset.exists_le ({d₁,d₀,E₀,M₁.measure.real univ,innerCost lam mu Q} : Finset ℝ)
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq] at hd
  obtain ⟨hd₁,hd₀,hd₂,hd₃,hd₄⟩ := hd
  let M : A.MetricData dd (max h₁ A₀) k := M₁.enlarge hd₁ (le_max_left _ _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hmesh.and (hheat.and (hE.and (hQ.and
    (A.metric.exists_grid a M₁.pos M₁.small)))))
  let n := fun i : ℕ => i+N
  have hn : Tendsto n atTop atTop := tendsto_add_atTop_nat N
  have hf := fun i => hN (n i) (Nat.le_add_left _ _)
  choose Y hY hY' W hW hi₀ t₀ ht₀ using fun i => (⟨(hf i).1.some,(hf i).2.1 _,(hf i).2.2.1 _,
    (hf i).2.2.2.2⟩ : ∃ Y : A.metric.Folded a M.factor (n i) C,
      Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀ ∧ Y.G.energy Y.quartic ≤ E₀ ∧
      ∃ W : Finset Site, Bulk.Window (n i) A.metric.R W ∧
        ∀ (C : ℝ) (Y : A.metric.Folded a M.factor (n i) C),
          (∀ z, Y.Inner z → Y.G.w z = QuarticField.mesh (n i) ^ 3 ∧ Y.quartic z = A.metric.lam) ∧
          ∃ t : Bulk.Grid (n i) W (PhysicalSpin.bond Y.G.w Y.G.matrix),
            ∀ z ∈ W, Y.site (t.node z) = z ∧ Y.copy (t.node z) = false)
  have hi := fun i => hi₀ i C (Y i)
  let t := fun i => t₀ i C (Y i)
  have ht := fun i => ht₀ i C (Y i)
  have hop := A.metric.folded_limit a M.pos M.small S hS
    (A.metric.generates a M.pos M.small S hS) hn Y hY
  obtain ⟨D₁,hm₁,hc₁,hd₁'⟩ := MetricData.ring_diagonal M S hS many a
  obtain ⟨hint,hm₃,hc₃⟩ := MetricData.ring_cube M S hS many a
  obtain ⟨D₂,hm₂,hc₂,hd₂'⟩ := A.metric.cubic_diagonal a M.pos M.small S hn Y hY hop
  obtain ⟨hint',hc₄⟩ := A.metric.cubic_cube a M.pos M.small S hn Y hY hop
  have hdm := A.metric.diagonal_match a M.pos M.small S cylinder.K hS (cast_parts cylinder A.calibrated).1 hd₁' hd₂'
  have hcm := A.metric.cube_match a M.pos M.small S cylinder.K (cast_parts cylinder A.calibrated).2 hint hint'
  let D₃ := fun x => ∫ y, A.metric.ringCubic a M.factor cylinder.K S x y ∂M.measure
  let T : M.SpaceData := ⟨S.kernel,S.measurable,S.half,S.motion,D₁,D₃,coupling_meas M,
    limiting_meas M S hm₁ hm₃⟩
  have hrem : ∀ i j, lower i ≤ j → ∀ y, |M.remnant i j y| ≤ dd :=
    fun i j hj y => (hlow i j hj y).trans hd₀
  have rings (j : ℕ → ℕ) (hj : ∀ i, lower i ≤ j i) (hj' : Tendsto j atTop atTop) :
      M.RingInput j T :=
    ⟨fun i => hrem i (j i) (hj i),
      hS _ _ _ A.two many (MetricData.angles_atTop j A hj') (MetricData.times_atTop j A hj'),
      hc₁ _ _ hj',hc₃ _ _ hj'⟩
  let q := M.limitingMass S.kernel D₁ D₃
  have hq : Measurable q := T.meas_mass
  have hqb : ∀ᵐ x ∂M.measure, |q x| ≤ dd/2 := by
    let j := fun i => max i (lower i)
    have hj : Tendsto j atTop atTop := tendsto_atTop_mono (fun i => le_max_left _ _) tendsto_id
    let H := rings j (fun i => le_max_right _ _) hj
    refine limit_bound (M.residual_limit j H.bound S.kernel hj S.measurable S.half H.operators
      H.diagonal H.cube) fun i x => ?_
    rw [ScaleEvolution.Grid.mass,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((M.meshes j H.bound i).mesh.mass _) (by norm_num)
  have hdd : 0 ≤ dd := measureReal_nonneg.trans hd₃
  let g := fun x => max (-dd) (min dd (2*q x))
  have hg : Measurable g := measurable_const.max (measurable_const.min (hq.const_mul 2))
  have hgb (x) : |g x| ≤ dd :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hgq : ∀ᵐ x ∂M.measure, g x / 2 = q x := by
    filter_upwards [hqb] with x hx
    have hh := abs_le.mp hx
    unfold g
    rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  have hb (i) : CubicBounds a M (Y i) p g :=
    ⟨MetricData.heat_mono (le_max_right _ _) (hY i),hd₃,(hY' i).trans hd₂,
      inner_bound a M (Y i) hp hm (fun z hz => ((hi i) z hz).2)
        ((hf i).2.2.2.1 (Y i) (hY i)) hgb hd₄⟩
  let U := cubicFamily a hn hC Y hb W hW hi t ht hp hz
  have hin (i) : M.inside U i = (Y i).window := cubic_inside a hn hC Y hb W hW hi t ht hp hz i
  have hmw (i) : MeasurableSet (Y i).window := hin i ▸ M.inside_meas U i
  have hwin := A.metric.window_limit a M.pos M.small hn Y
  have hwave : Measurable (MetricData.wave A) :=
    (continuous_profile R).measurable.comp (clock_meas (A := A))
  have hBm : Measurable (fun x => D₁ x - A.metric.B (MetricData.wave A x) / MetricData.wave A x) := by
    unfold Charts.Physical.B
    fun_prop
  have hJm : Measurable (fun x => D₃ x + A.metric.J (MetricData.wave A x)) := by
    unfold Charts.Physical.J
    exact hm₃.add (measurable_const.sub ((Real.measurable_log.comp hwave).div_const _))
  have rows : M.Rows U T := {
    diag := fun i x => if x ∈ (Y i).window then (Y i).delta x
      else D₁ x - A.metric.B (MetricData.wave A x) / MetricData.wave A x
    cube := fun i x => if x ∈ (Y i).window then (Y i).cube x else D₃ x + A.metric.J (MetricData.wave A x)
    exterior := fun i x => if x ∈ (Y i).window then q x else ScaleEvolution.Grid.mass U.grids i x
    identifies := by
      intro i x hx
      rw [hin i] at hx
      exact ⟨ite_eq_left hx,ite_eq_left hx⟩
    outside := by
      intro i x hx
      rw [hin i] at hx
      exact ite_eq_right hx
    first := fill hc₂ hBm hmw hwin hdm
    third := fill hc₄ hJm hmw hwin hcm
    far := by
      have ha := (A.metric.average_limit a M.pos M.small hn Y hg dd hgb).div
        (Converges.const _ 2) (ae_of_all _ fun _ => by norm_num)
      refine limit_congr (((constant_limit hq).paste ha hmw hwin).congr
        (g := A.metric.zoneSet.indicator q + A.metric.zoneSetᶜ.indicator (fun x => g x / 2))
        ?_ fun _ => rfl) ?_
      · intro i x
        by_cases hx : x ∈ (Y i).window
        · simp [hx]
        · have he : ScaleEvolution.Grid.mass U.grids i x =
              (Y i).cells.avg g ((Y i).vertex x) / 2 :=
            congrArg (· / 2) (ite_eq_right hx)
          simp [hx,he]
      · filter_upwards [hgq] with x hx
        by_cases h : x ∈ A.metric.zoneSet <;> simp [h,hx,T,q] }
  refine ⟨⟨dd,_,k,M,T,U,⟨fun i z => (Y i).exact z,hop⟩,?_,rows,?_,lower,
    fun j hj hj' => ⟨rings j hj hj'⟩⟩⟩
  · intro x
    rw [M.common_k]
    exact A.metric.quartic_limit a M.pos M.small hn Y x
  · filter_upwards [hwin] with x hx
    rw [placed_eq]
    have hc (i) : U.centers c i x = if x ∈ (Y i).window then
        coord (Charts.Physical.lattice (n i) ((Y i).site ((Y i).vertex x)) + c) else coord c :=
      cubic_center a c hn hC Y hb W hW hi t ht hp hz i x
    by_cases h : x ∈ A.metric.zoneSet
    · rw [ite_eq_left h]
      refine Tendsto.congr' (f₁ := fun i => coord
        (Charts.Physical.lattice (n i) ((Y i).site ((Y i).vertex x)) + c)) ?_ ?_
      · filter_upwards [hx] with i hi
        rw [hc,ite_eq_left (hi.mpr h)]
      · refine coord.continuous.continuousAt.tendsto.comp (Tendsto.add_const c ?_)
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
          (fun i => (norm_sub_rev _ _).trans_le ((Y i).near x)) ?_)
        simpa only [mul_zero,Function.comp_apply] using (mesh_limit.comp hn).const_mul 2
    · rw [ite_eq_right h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with i hi
      rw [hc,ite_eq_right (fun e => h (hi.mp e))]

end Ordered.Profile.Annular.Data
end
