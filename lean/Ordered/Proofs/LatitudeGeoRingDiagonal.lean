-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoChart
public import Ordered.Proofs.LatitudeGeoRingAverage

/-! The diagonal of the ring resolvents against the line kernel of the ring grid. The resolvent identity gives a product of two square integrable rows. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff

namespace Ordered.Charts.Physical
open FiniteParts FiniteParts.Flux

variable (P : Physical) {v : E} (a : Motion.Axes v) (K : Resolution P.R)
variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hS : P.RingLimit hℓ hT S)
  {n m N : ℕ → ℕ} [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)]
  (hn : ∀ r, 2 ≤ n r) (hn' : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
  (hN : Tendsto N atTop atTop) (hN2 : ∀ r, 2 ≤ N r)
include hS hn hn' hm hN hN2

/-- The diagonal of the resolvent minus the central image, on the ring grids. -/
theorem ring_values :
    let F := P.smoothFactor ℓ hℓ hT
    Converges (P.coordMeasure F) (fun r x =>
      let y := P.label (n r) (m r) (N r) x
      (P.ringModel F (n r) (m r) (N r)).C y y - P.ringImage (n r) (m r) (N r) 0 y y /
        F.f (P.instant y.1)) (P.ringValue a K hℓ hT S) := by
  intro F
  let ν := P.coordMeasure F
  let Q := fun r => P.partition hℓ hT (n r) (m r) (N r)
  let R := fun r => P.ringModel F (n r) (m r) (N r)
  obtain ⟨M,hM0,hM⟩ := P.potential_bound hℓ hT
  have hden (r) (i) : 0 ≤ (Q r).density i ∧ (Q r).density i ≤ 25^3 := by
    have h := P.partition_bounds hℓ hT i (n := n r) (m := m r) (N := N r)
    exact ⟨by have := h.1; change 1 ≤ 25^3*(Q r).density i at this; nlinarith,h.2⟩
  let α := fun r i => (R r).V i - 1
  have hsec : Converges (ν.prod ν) (Cells.second Q α) (fun p => P.shift F p.2) := by
    have h1 : Converges ν (fun r x => (Q r).density ((Q r).site x)) (fun _ => 1) :=
      Converges.ae (fun r => (Q r).step _) (ae_of_all _ fun x =>
        P.partition_density hℓ hT (n' := n) (m' := m) hN x)
    have h2 := P.coordinate_potential hℓ hT hN n m
    have h3 := h1.mul (h2.sub (Converges.const ν 1))
    refine ⟨fun r => (h3.meas r).comp measurable_snd,fun ε hε => ?_⟩
    have h4 := ENNReal.Tendsto.const_mul (a := ν univ) (h3.lim ε hε) (.inr (measure_ne_top _ _))
    rw [mul_zero] at h4
    refine h4.congr fun r => ?_
    rw [← Measure.prod_prod]
    congr 1
    ext p
    simp only [mem_prod,mem_univ,true_and,one_mul]
    rfl
  have hbd (r) : ∀ᵐ p ∂ν.prod ν, |Cells.second Q α r p| ≤ 25^3*(M+1) := by
    refine ae_of_all _ fun p => ?_
    have h1 := hden r ((Q r).site p.2)
    have h2 : |(R r).V ((Q r).site p.2) - 1| ≤ M+1 :=
      (abs_sub _ _).trans (by simpa using hM (n r) (m r) (N r) ((Q r).site p.2))
    change |(Q r).density ((Q r).site p.2) * ((R r).V ((Q r).site p.2) - 1)| ≤ _
    rw [abs_mul,abs_of_nonneg h1.1]
    exact mul_le_mul h1.2 h2 (abs_nonneg _) (by norm_num)
  have h1 := Cells.product_rows Q (P.resolvent_strong hℓ hT S hS hn hn' hm hN)
    (P.product_strong a K hℓ hT S hS hn hn' hm hN hN2) hsec hbd
  have h2 := P.images_limit a K hℓ hT S hS hn hn' hm hN hN2
  have hf : Continuous F.f := F.continuous.pow 2
  have h3 : Converges ν (fun r x => (F.f (P.instant (P.label (n r) (m r) (N r) x).1))⁻¹)
      (fun x => (F.f (P.clock x))⁻¹) :=
    Converges.ae (fun r => (Q r).step fun y => (F.f (P.instant y.1))⁻¹) (ae_of_all _ fun x =>
      (hf.continuousAt.tendsto.comp (P.sampled_time (n' := n) (m' := m) hN x)).inv₀ (F.positive _).ne')
  refine (h1.add (h2.mul h3)).congr (fun r x => ?_) (fun x => ?_)
  · let y := P.label (n r) (m r) (N r) x
    have e1 : (R r).C y y - (R r).KT y y =
        ∑ j, (R r).mesh.w j * (R r).C y j * (((R r).V j - 1) * (R r).KT j y) :=
      (R r).valid.resolvent_identity (R r).pos y y
    have e2 : (P.ring_valid (n r) (m r) (N r)).C y y =
        P.ringImage (n r) (m r) (N r) 0 y y + ∑' l, P.offAt (n r) (m r) (N r) y l := by
      have h := P.image_periodic (hn r) (hN2 r) (m r) y y
      rw [← h.tsum_eq]
      exact h.summable.tsum_eq_add_tsum_ite 0
    have hp := F.positive (P.instant y.1)
    have e3 : (R r).KT y y = (P.ring_valid (n r) (m r) (N r)).C y y / F.f (P.instant y.1) := by
      change _ / √(F.f (P.instant y.1) * F.f (P.instant y.1)) = _
      rw [← sq,sqrt_sq hp.le]
      rfl
    change (∑ j, (R r).mesh.w j * (R r).C y j * (((R r).V j - 1) * (R r).KT y j)) +
      (∑' l, P.offAt (n r) (m r) (N r) y l) * (F.f (P.instant y.1))⁻¹ =
      (R r).C y y - P.ringImage (n r) (m r) (N r) 0 y y / F.f (P.instant y.1)
    have e4 : (∑ j, (R r).mesh.w j * (R r).C y j * (((R r).V j - 1) * (R r).KT y j)) =
        (R r).C y y - (R r).KT y y := by
      rw [e1]
      exact Finset.sum_congr rfl fun j _ => by rw [(R r).KT_symm y j]
    rw [e4,e3,e2]
    field_simp
    ring
  · rfl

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

/-- The diagonal difference in the coordinates of the model is the one of the ring mesh. -/
theorem diagDiff_eq (j : ℕ → ℕ) (hr : ∀ i y, |M.remnant i (j i) y| ≤ d) (i : ℕ) (x : Coordinates) :
    M.diagDiff j hr i x =
      let y := label A j i x
      (M.ring j i).C y y - A.metric.ringImage (A.count i) (angles A j i) (times A j i) 0 y y /
        M.factor.f (A.metric.instant y.1) := by
  let g := A.auxiliary i (j i)
  let e := Model.position A.metric g (A.count i)
  let H := (M.atGraph j hr i).mesh
  let y := label A j i x
  have he := Model.changed_relabel A.metric (A.fixed i) g M.pos M.small
  have h1 : H.valid.C (e.symm y) (e.symm y) = (M.ring j i).C y y := by
    have h := he.inverse H.valid (M.ring j i).ok (e.symm y) (e.symm y)
    exact h.trans (congrArg₂ (M.ring j i).C (e.apply_symm_apply y) (e.apply_symm_apply y))
  have h2 := M.factor_eq j hr i x
  have h3 : ((A.fixed i).S g).v (e.symm y).2 =
      A.metric.ringImage (A.count i) (angles A j i) (times A j i) 0 y y := by
    rw [(A.fixed i).variance g,A.metric.ringImage_spectral (A.two i)]
    have h4 : Model.enumeration (A.count i) g (e.symm y).2 = y.2 :=
      congrArg Prod.snd (e.apply_symm_apply y)
    have h5 : (Charts.Physical.raw y y 0 : ℤ) = 0 := by unfold Charts.Physical.raw; simp
    rw [h5]
    unfold Model.lineKernel RingModes.green
    rw [h4]
    have h6 : A.metric.period / (times A j i) = g.e := Model.lattice_width A.metric g
    rw [h6]
  change H.valid.C (e.symm y) (e.symm y) - ((A.fixed i).S g).v (e.symm y).2 /
    (M.timed i (j i)).factor (M.vertex j hr i x) = _
  rw [h1,h2,h3]
  rfl

include hS many

theorem ring_diagonal : ∃ D₁ : Coordinates → ℝ, Measurable D₁ ∧
    (∀ (j : ℕ → ℕ) (hr : ∀ i y, |M.remnant i (j i) y| ≤ d), Tendsto j atTop atTop →
      Converges M.measure (M.diagDiff j hr) D₁) ∧
    Charts.Physical.HasDiagonal M.measure univ
      (fun x => A.metric.resolvent S x - A.metric.ringPair a M.factor cylinder.K x.1 x.2) D₁ := by
  refine ⟨A.metric.ringValue a cylinder.K M.pos M.small S,
    A.metric.ringValue_measurable a cylinder.K M.pos M.small S,fun j hr hj => ?_,
    A.metric.ring_averages a cylinder.K M.pos M.small S hS⟩
  have hm : Tendsto (angles A j) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) hj
    change j i ≤ j i+2
    omega
  have hN2 (i : ℕ) : 2 ≤ times A j i := by
    change 2 ≤ 2*(j i+2)
    omega
  refine (A.metric.ring_values a cylinder.K M.pos M.small S hS A.two many hm
    (times_atTop j A hj) hN2).congr (fun i x => (M.diagDiff_eq j hr i x).symm) (fun x => rfl)

end MetricData
end Ordered.Profile.Annular.Data
end
