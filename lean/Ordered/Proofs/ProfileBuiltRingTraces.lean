-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFrame

/-! The constant traces of the ring model depend continuously on the dilation. The finite partition
functions converge along every convergent sequence of dilations, and this gives the continuity of the limit. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace Ordered.Profile.Built

/-- A limit along all convergent sequences of points is continuous. -/
theorem ring_continuous_limit {X : Type} [PseudoMetricSpace X] {F : ℕ → X → ℝ} {G : X → ℝ}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : X, ∀ t : ℕ → X, Tendsto t atTop (𝓝 x) →
      Tendsto (fun i => F (φ i) (t i)) atTop (𝓝 (G x))) : Continuous G := by
  rw [continuous_iff_seqContinuous]
  intro t x ht
  have hp (m : ℕ) : ∀ᶠ i in atTop, |F i (t m) - G (t m)| < 1/((m:ℝ)+1) := by
    have hl := h id strictMono_id (t m) (fun _ => t m) tendsto_const_nhds
    have he := (Metric.tendsto_nhds.mp hl) (1/((m:ℝ)+1)) (by positivity)
    simpa only [id_eq,Real.dist_eq] using he
  obtain ⟨φ,hφ,hf⟩ := extraction_forall_of_eventually hp
  have hz : Tendsto (fun m => F (φ m) (t m) - G (t m)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun m => (hf m).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hs := (h φ hφ x t ht).sub hz
  rw [sub_zero] at hs
  exact hs.congr fun m => sub_sub_cancel _ _

end Ordered.Profile.Built

namespace Ordered.RingModes.Model
open Longitude Thermal Pressure Profile.Annular

variable {n : ℕ} {b R : ℝ} {B : Profile.Budget} (K : Profile.Kernel R B) {lam : ℝ}
    (hl : 0 < lam) (mu : ℝ)

/-- The coefficients of a constant dilation as time functions with common bounds. -/
def ringConstant (x : Icc (1:ℝ) 5) : Temporal where
  a := {
    k _ := lam*x
    cont := continuous_const
    nonneg _ := mul_nonneg hl.le (zero_le_one.trans x.2.1)
    cap := lam*5
    upper _ := mul_le_mul_of_nonneg_left x.2.2 hl.le }
  lo := lam
  positive := hl
  lower _ := le_mul_of_one_le_right hl.le x.2.1
  d _ := Profile.mass R lam mu K.K.BR1 K.K.JR1 x
  cont := continuous_const
  D := residualBound lam mu B.fp
  residual _ := Thermal.residual K x.2

theorem ring_mass_continuous :
    Continuous (fun x : Icc (1:ℝ) 5 => Profile.mass R lam mu K.K.BR1 K.K.JR1 x) := by
  have hc := continuous_d (lam := lam) K mu (p := fun s => max 1 s) (by fun_prop)
    (fun t => zero_lt_one.trans_le (le_max_left _ _))
  refine (hc.comp continuous_subtypeVal).congr fun x => ?_
  change Profile.Annular.d K lam mu (max 1 (x:ℝ)) = _
  rw [max_eq_right x.2.1]
  rfl

variable (P : Model n R b) {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N)

/-- The change to a sequence of constant dilations. -/
def ringMoving {t : ℕ → Icc (1:ℝ) 5} {x : Icc (1:ℝ) 5} (ht : Tendsto t atTop (𝓝 x)) :
    (P.firstW u P.firstLoop hn).Change where
  A i := P.varying (ringConstant K hl mu (t i)) false (u i)
  B := P.varyingLimit (ringConstant K hl mu x) false hu
  lower := P.data.vol*lam
  cap := P.profileUpper (ringConstant K hl mu x)
  pos := mul_pos P.volume_pos hl
  grid_bound i := P.grid_budget (ringConstant K hl mu (t i)) false (u i)
  limit_bound := P.limit_budget (ringConstant K hl mu x) false hu
  grid_mv := (P.changing (ringConstant K hl mu x) false hu hn).grid_mv
  limit_mv := (P.changing (ringConstant K hl mu x) false hu hn).limit_mv
  leading _ := (((continuous_subtypeVal.tendsto x).comp ht).const_mul lam).const_mul _
  cubic s := (((continuous_subtypeVal.tendsto x).comp ht).const_mul lam).mul
    (P.M.weighted_limit unitWeight hu _ _ s.1 (tendsto_const_nhds (x := (0:ℝ))))
  mass _ := (((ring_mass_continuous K mu).tendsto x).comp ht).const_mul _

theorem ring_moving_log {t : ℕ → Icc (1:ℝ) 5} {x : Icc (1:ℝ) 5} (ht : Tendsto t atTop (𝓝 x))
    (d : GaussianSites.DegreeFour) :
    Tendsto (fun i => log ((P.changing (ringConstant K hl mu (t i)) false hu hn).gridLaw i).weight)
      atTop (𝓝 (log (P.changing (ringConstant K hl mu x) false hu hn).law.weight)) := by
  refine ((ringMoving K hl mu P hu hn ht).loop hu P.period P.uniformTime.time ?_
    P.firstLoop.increments ?_ P.first_joint d).tendsto_log
  · intro i l _ m hl
    let _ : NeZero (u i).N := ⟨(u i).hN.ne'⟩
    exact P.increment (u i) (N := (u i).N) hl 1
  · intro i
    let _ : NeZero (u i).N := ⟨(u i).hN.ne'⟩
    exact P.grid_joint (u i) (u i).N 1

include hu hn in
/-- The loop of one period at constant coefficients. -/
theorem ring_single_limit (Q : Model n R b) (hc : GaussianSites.DegreeFour) :
    LoopLimit (Q.single ∘ u) Q.firstLoop.Y := by
  let W := Q.firstW u Q.firstLoop hn
  have ha : W.Inputs := by
    refine W.inputs_of_increments hu Q.uniformTime.time ?_ Q.firstLoop.increments
      (Q.jointMoments u hn hu hc).1
    intro i l _ r hl
    let _ : NeZero (u i).N := ⟨(u i).hN.ne'⟩
    exact Q.increment (u i) (N := (u i).N) hl 1
  exact .of_rings hu Q.period W ((ha.estimates hu Q.period).tails hu Q.period)

theorem ring_cube_constant (Q : Model n R b) (g : Grid b R) {x : ℝ} (h : ∀ j, Q.L j = x)
    (i : Site n g.m) : (Q.S g).J i = x * P.Jg g unitWeight i.1 0 := by
  change Q.M.gridJ g Q.data.x Q.data.w Q.L i.1 = _
  rw [Jg,Meridian.gridJ_quadrature,Meridian.weighted_grid_eq,mul_left_comm x]
  conv_rhs => rhs; rw [Finset.mul_sum]
  refine congrArg (fun y => 2*π*y) (Finset.sum_congr rfl fun j _ => ?_)
  rw [h,mul_comm (Q.data.w j),mul_assoc]
  simp only [unitWeight,one_mul]
  rfl

/-- The finite partition function at constant coefficients. -/
theorem ring_single_weight (Q : Model n R b) (x : Icc (1:ℝ) 5) (h : ∀ j, Q.L j = lam*x)
    (hd : ∀ j, Q.d j = Profile.mass R lam mu K.K.BR1 K.K.JR1 x) (i : ℕ) :
    ((P.changing (ringConstant K hl mu x) false hu hn).gridLaw i).weight =
      (Q.single (u i)).weight := by
  let g := u i
  let _ : NeZero (u i).N := ⟨(u i).hN.ne'⟩
  refine integral_congr_ae (μ := P.law (u i) (u i).N) (ae_of_all _ fun X => ?_)
  apply congrArg (fun y => exp (-y))
  refine (P.grid_value (ringConstant K hl mu x) false hu hn i X).trans ?_
  change _ = (Q.S g).wickAction g.e (readField X)
  unfold wickSum Slice.wickAction
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc,ring_cube_constant P Q g h y]
  have hL : (Q.S g).L y = lam*x := h _
  have hD : (Q.S g).d y = Profile.mass R lam mu K.K.BR1 K.K.JR1 x := hd _
  rw [hL,hD]
  rfl

end Ordered.RingModes.Model

namespace Ordered.Profile.Built
open Annular Pressure Longitude Thermal RingModes

variable {R : ℝ} {B : Budget} (K : Kernel R B) {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hl : 0 < lam) (mu : ℝ) (laws : Thermal.Laws)

/-- The model of one constant dilation. -/
abbrev ringAt (x : Icc (1:ℝ) 5) := profileModel K hn hl mu x.2

include laws in
theorem ring_short_continuous :
    Continuous (fun x => Real.log (ringAt K hn hl mu x).firstLoop.Y.weight) := by
  let P := ringAt K hn hl mu ⟨1,by norm_num⟩
  let v := half P.pos
  refine ring_continuous_limit (F := fun i x => Real.log ((ringAt K hn hl mu x).single (v i)).weight)
    fun φ hφ x t ht => ?_
  have hu : Tendsto (fun i => (v (φ i)).m) atTop atTop := (fine P.pos).comp hφ.tendsto_atTop
  have hs (i : ℕ) : 2 ≤ (v (φ i)).N := steps P.pos (φ i)
  have hw (y : Icc (1:ℝ) 5) (i : ℕ) := P.ring_single_weight K hl mu (u := v ∘ φ) hu hs
    (ringAt K hn hl mu y) y (fun _ => rfl) (fun _ => rfl) i
  have h1 := P.ring_moving_log K hl mu (u := v ∘ φ) hu hs ht laws.gaussian
  have h2 := P.ring_moving_log K hl mu (u := v ∘ φ) hu hs (tendsto_const_nhds (x := x)) laws.gaussian
  have h3 := ((ringAt K hn hl mu x).ring_single_limit (u := v ∘ φ) hu hs laws.gaussian).tendsto_log
  have he := tendsto_nhds_unique (h2.congr fun i => congrArg Real.log (hw x i)) h3
  rw [he] at h1
  exact h1.congr fun i => congrArg Real.log (hw (t i) i)

include laws in
theorem ring_full_continuous :
    Continuous (fun x => Real.log (ringAt K hn hl mu x).secondLoop.Y.weight) := by
  let P := model K hn hl mu
  let v := half P.pos
  refine ring_continuous_limit (F := fun i x => Real.log ((ringAt K hn hl mu x).double (v i)).weight)
    fun φ hφ x t ht => ?_
  let u := fun i => Model.twice (v (φ i))
  have hu : Tendsto (fun i => (v (φ i)).m) atTop atTop := (fine P.pos).comp hφ.tendsto_atTop
  have hs (i : ℕ) : 2 ≤ (v (φ i)).N := steps P.pos (φ i)
  have hs' (i : ℕ) : 2 ≤ (u i).N := steps_full P.pos (φ i)
  have hw (y : Icc (1:ℝ) 5) (i : ℕ) :
      Real.log ((P.changing (Model.ringConstant K hl mu y) false (u := u) hu hs').gridLaw i).weight =
        Real.log ((ringAt K hn hl mu y).double (v (φ i))).weight :=
    (P.log_grid hl (d K lam mu) (fun _ => (y:ℝ)) (u := u) hu hs' (Model.ringConstant K hl mu y)
      (fun _ _ => rfl) (fun _ _ => rfl) i).symm.trans
      (P.log_constant (ringAt K hn hl mu y) (v (φ i)) hl (d K lam mu) (fun _ => rfl) (fun _ => rfl))
  have h1 := P.ring_moving_log K hl mu (u := u) hu hs' ht laws.gaussian
  have h2 := P.ring_moving_log K hl mu (u := u) hu hs' (tendsto_const_nhds (x := x)) laws.gaussian
  have h3 := ((ringAt K hn hl mu x).double_limit (u := v ∘ φ) hu hs laws.gaussian).tendsto_log
  have he := tendsto_nhds_unique (h2.congr (hw x)) h3
  rw [he] at h1
  exact h1.congr fun i => hw (t i) i

end Ordered.Profile.Built
end
