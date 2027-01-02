-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingCubeLimit

/-! The cube rows of the ring graphs against the line cube, and a bound on the ring remainder for all sufficiently fine grids at each ring count. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v)

theorem arc_continuous (R : ℝ) : Continuous (Profile.Annular.Data.polarArc (R := R) a) := by
  unfold Profile.Annular.Data.polarArc
  exact ((continuous_cos.comp (continuous_id.div_const R)).smul continuous_const).add
    ((continuous_sin.comp (continuous_id.div_const R)).smul continuous_const)

theorem turn_continuous (R : ℝ) : Continuous (fun p : ℝ × ℝ => a.matrix p.1
    (Profile.Annular.Data.polarArc (R := R) a p.2)) := by
  have hs : ContDiff ℝ ∞ a.matrix := a.smooth
  exact (hs.continuous.comp continuous_fst).clm_apply ((arc_continuous a R).comp continuous_snd)

theorem angles_measurable : Measurable (fun x : Coordinates =>
    (AxisCells.rep (2*π) x.2.2,AxisCells.rep P.latLength x.2.1)) := by
  have h3 : Measurable (fun x : Coordinates => AxisCells.rep (2*π) x.2.2) :=
    (AxisCells.rep_measurable _).comp (measurable_snd.comp measurable_snd)
  have h4 : Measurable (fun x : Coordinates => AxisCells.rep P.latLength x.2.1) :=
    (AxisCells.rep_measurable _).comp (measurable_fst.comp measurable_snd)
  exact Measurable.prodMk h3 h4

theorem angles_comp {F : ℝ × ℝ → E} (hF : Continuous F) : Measurable (fun x : Coordinates =>
    F (AxisCells.rep (2*π) x.2.2,AxisCells.rep P.latLength x.2.1)) :=
  hF.measurable.comp P.angles_measurable

theorem direction_matrix : P.direction a = fun x : Coordinates =>
    a.matrix (AxisCells.rep (2*π) x.2.2)
      (Profile.Annular.Data.polarArc (R := P.R) a (AxisCells.rep P.latLength x.2.1)) := by
  funext x
  rw [direction,a.rotation_apply]

theorem direction_measurable : Measurable (P.direction a) := by
  rw [P.direction_matrix a]
  exact P.angles_comp (turn_continuous a P.R)

theorem cube_image_measurable (K : FiniteParts.Flux.Resolution P.R) (l : ℤ) :
    Measurable (fun p : Coordinates × Coordinates => P.image a K l p.1 p.2) := by
  have ht : Measurable P.clock := (AxisCells.rep_measurable _).comp measurable_fst
  have hd := (P.direction_measurable a).const_smul P.R
  exact K.joint.comp ((((ht.comp measurable_fst)).prodMk ((hd.comp measurable_fst).subtype_mk)).prodMk
    (((ht.comp measurable_snd).add_const _).prodMk ((hd.comp measurable_snd).subtype_mk)))

theorem cube_resolvent_measurable {F : Factor P} (S : P.HeatFamily F) : Measurable (P.resolvent S) := by
  unfold resolvent Heat.resolventCut
  have hm : Measurable (fun z : (Coordinates × Coordinates) × ℝ =>
      Real.exp (-1*z.2) * (S.kernel z.2).val z.1) :=
    (by fun_prop : Measurable (fun z : (Coordinates × Coordinates) × ℝ =>
      Real.exp (-1*z.2))).mul S.measurable
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem ringCubic_measurable (F : Factor P) (K : FiniteParts.Flux.Resolution P.R)
    (S : P.HeatFamily F) :
    Measurable (fun p : Coordinates × Coordinates => P.ringCubic a F K S p.1 p.2) := by
  have ht : Measurable P.clock := (AxisCells.rep_measurable _).comp measurable_fst
  have hf : Measurable F.f := (F.continuous.pow 2).measurable
  have hs : Measurable (fun p : Coordinates × Coordinates => ∑' m : ℤ, P.image a K m p.1 p.2 ^ 3) :=
    (StronglyMeasurable.tsum fun m =>
      ((P.cube_image_measurable a K m).pow_const 3).stronglyMeasurable).measurable
  exact (hs.div ((hf.comp (ht.comp measurable_snd)).pow_const 3)).sub
    ((P.cube_resolvent_measurable S).pow_const 3)

end Ordered.Charts.Physical

namespace Ordered.Profile.Annular.Data
open Pressure RingModes WeakSlabs Charts

variable {R b lam mu : ℝ} {v : E} {B : Budget} {L : Collars.Lattices lam mu}
    {D : ℕ → Traces} {hl : 0 < lam} {cylinder : Cylinder R}
    {A : Data B L hl R b D cylinder} {d h k : ℝ} (M : A.MetricData d h k)
    (S : A.metric.HeatFamily M.factor) (hS : A.metric.RingLimit M.pos M.small S)
    (many : Tendsto A.count atTop atTop) (a : Motion.Axes v)
attribute [local instance] gridTime gridAngle gridRings
namespace MetricData

/-- The bound is uniform in the ring count. The lower constraint on the grid depends on it. -/
theorem ring_bound (M : A.MetricData d h k) : ∃ d₀ : ℝ, ∃ lower : ℕ → ℕ,
    ∀ i j, lower i ≤ j → ∀ y, |M.remnant i j y| ≤ d₀ := by
  obtain ⟨d₀,N₀,h⟩ := M.uniform_residual
  exact ⟨d₀,fun _ => N₀,h⟩

abbrev boxes (j : ℕ → ℕ) (i : ℕ) :=
  A.metric.partition M.pos M.small (A.count i) (angles A j i) (times A j i)

include hS many

/-- The integrands converge in L¹ on pairs of points. -/
theorem gap_strong (j : ℕ → ℕ) (hj : Tendsto j atTop atTop) :
    Strong (M.measure.prod M.measure) 1 (fun i => (M.boxes j i).integrand (M.cubeGap i (j i)))
      (fun p => A.metric.ringCubic a M.factor cylinder.K S p.1 p.2) := by
  let μ := M.measure
  have hm := angles_atTop j A hj
  have hN := times_atTop j A hj
  have hC := A.metric.resolvent_strong M.pos M.small S hS (n := A.count) (m := angles A j)
    (N := times A j) A.two many hm hN
  have hI := A.metric.image_strong a cylinder.K M.pos M.small S hS (n := A.count) (m := angles A j)
    (N := times A j) A.two many hm hN
  obtain ⟨c,hc,hb⟩ := M.gap_bound
  obtain ⟨T,_,hT⟩ := A.metric.image_tail
  have hs (i : ℕ) : 2 ≤ times A j i := steps_full (A.fixed i).pos (j i)
  have hsum : Converges (μ.prod μ) (fun i p => ∑' l : ℤ, A.metric.ringImage (A.count i)
      (angles A j i) (times A j i) l ((M.boxes j i).site p.1) ((M.boxes j i).site p.2) ^ 3)
      (fun p => ∑' l : ℤ, A.metric.image a cylinder.K l p.1 p.2 ^ 3) := by
    refine Converges.series (a := fun l => (|T| / (l:ℝ)^2)^3) (fun i => (M.boxes j i).measurable_pair
      (fun s t => ∑' l : ℤ, A.metric.ringImage (A.count i) (angles A j i) (times A j i) l s t ^ 3))
      (fun l => ?_) ?_ (fun l => by positivity)
      (fun l i p => pow_nonneg (A.metric.image_nonneg (A.two i) _ _ l _ _) 3)
      (fun l p => pow_nonneg (cylinder.K.positive _ _) 3) ?_
    · have h := (hI l).conv (by norm_num)
      exact (h.sq.mul h).congr (fun i p => (pow_succ _ 2).symm) (fun p => (pow_succ _ 2).symm)
    · have h : Summable (fun l : ℤ => |T|^3 * (1/(l:ℝ)^6)) :=
        (Real.summable_one_div_int_pow.mpr (by decide : 1 < 6)).mul_left _
      refine h.congr fun l => ?_
      rw [div_pow,← pow_mul,mul_one_div]
    · intro l hl i p
      refine pow_le_pow_left₀ (A.metric.image_nonneg (A.two i) _ _ l _ _) ?_ 3
      exact (hT _ _ _ (A.two i) (hs i) _ _ l hl).trans
        (div_le_div_of_nonneg_right (le_abs_self T) (sq_nonneg _))
  have hf : Converges (μ.prod μ) (fun i p => (M.model i (j i)).f ((M.boxes j i).site p.2) ^ 3)
      (fun p => M.factor.f (A.metric.clock p.2) ^ 3) := by
    refine Converges.ae (fun i => ((M.boxes j i).step (fun t => (M.model i (j i)).f t ^ 3)).comp
      measurable_snd) (ae_of_all _ fun p => ?_)
    have ht := A.metric.sampled_time (n' := A.count) (m' := angles A j) hN p.2
    have hc : Continuous M.factor.f := M.factor.continuous.pow 2
    exact (hc.continuousAt.tendsto.comp ht).pow 3
  have hd : Converges (μ.prod μ) (fun i p => (M.boxes j i).density ((M.boxes j i).site p.2))
      (fun _ => 1) :=
    Converges.ae (fun i => ((M.boxes j i).step (M.boxes j i).density).comp measurable_snd)
      (ae_of_all _ fun p => A.metric.partition_density M.pos M.small (n' := A.count)
        (m' := angles A j) hN p.2)
  have hk := hC.conv (by norm_num)
  have hl : Converges (μ.prod μ) (fun i => (M.boxes j i).integrand (M.cubeGap i (j i)))
      (fun p => A.metric.ringCubic a M.factor cylinder.K S p.1 p.2) := by
    refine (hd.mul ((hsum.div hf (ae_of_all _ fun p => (pow_pos (M.factor.positive _) 3).ne')).sub
      (hk.sq.mul hk))).congr (fun i p => ?_) (fun p => ?_)
    · simp only [Cells.integrand,cubeGap,Cells.kernel]
      rw [← pow_succ]
    · rw [one_mul,← pow_succ]
      rfl
  have hv : Strong (μ.prod μ) 1 (fun i p => 25^3*c * (Cells.kernel (M.boxes j)
      (fun i => (M.model i (j i)).C) i p * Cells.kernel (M.boxes j)
      (fun i => (M.model i (j i)).C) i p) + 25^3*c)
      (fun p => 25^3*c * (A.metric.resolvent S p * A.metric.resolvent S p) + 25^3*c) :=
    ((hC.prod hC).weight (Converges.const _ (25^3*c)) (M := |25^3*c|)
      (fun _ => ae_of_all _ fun _ => le_rfl)).add
      ((Converges.const (μ.prod μ) (25^3*c)).bounded_strong (M := |25^3*c|)
        (fun _ _ => le_rfl)).two_one
  refine hl.dominated hv fun i p => ?_
  have h1 := (A.metric.partition_bounds M.pos M.small (n := A.count i) (m := angles A j i)
    (N := times A j i) ((M.boxes j i).site p.2))
  have h2 := hb i (j i) ((M.boxes j i).site p.1) ((M.boxes j i).site p.2)
  have h0 : 0 ≤ (M.boxes j i).density ((M.boxes j i).site p.2) := by
    have := h1.1
    by_contra! hx
    linarith
  change |(M.boxes j i).density _ * M.cubeGap i (j i) _ _| ≤ _
  rw [abs_mul,abs_of_nonneg h0]
  refine (mul_le_mul h1.2 h2 (abs_nonneg _) (by norm_num)).trans_eq ?_
  simp only [Cells.kernel]
  ring

theorem ring_cube :
    (∀ᵐ x ∂M.measure, Integrable (A.metric.ringCubic a M.factor cylinder.K S x) M.measure) ∧
    Measurable (fun x => ∫ y, A.metric.ringCubic a M.factor cylinder.K S x y ∂M.measure) ∧
    ∀ (j : ℕ → ℕ) (hr : ∀ i y, |M.remnant i (j i) y| ≤ d), Tendsto j atTop atTop →
      Converges M.measure (M.cubeDiff j hr)
        (fun x => ∫ y, A.metric.ringCubic a M.factor cylinder.K S x y ∂M.measure) := by
  refine ⟨?_,?_,fun j hr hj => ?_⟩
  · have h := M.gap_strong S hS many a (fun i => i) tendsto_id
    exact (memLp_one_iff_integrable.mp h.limit).prod_right_ae
  · exact (A.metric.ringCubic_measurable a M.factor cylinder.K
      S).stronglyMeasurable.integral_prod_right'.measurable
  · refine ((M.gap_strong S hS many a j hj).rows.conv one_ne_zero).congr (fun i x => ?_)
      (fun _ => rfl)
    rw [M.difference_row j hr i x]
    exact (M.boxes j i).integrate_row (M.cubeGap i (j i)) x

end MetricData
end Ordered.Profile.Annular.Data
end
