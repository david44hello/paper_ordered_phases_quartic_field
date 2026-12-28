-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionDriver

/-! The trial innovation moment follows from a single-time Gaussian
moment in the low covariance. Doob is applied in the fixed earlier norm
on [q,2a], so that both ends of the increment are covered. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale ProbabilityTheory TruePair TruePair.Block
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {M : Modes (I → ℝ) I} {q a c : ℝ} {g : TruePair.Model I}

namespace Input

variable (B : Input M μ)

lemma driver (hq : 0 ≤ q) (b : ℝ) :
    ∃ ℱ : Filtration (↥(Icc q b)) m,
      Driver (fun t : ↥(Icc q b) => B.X t.val) ℱ μ := by
  let T := ↥(Icc q b)
  let u := fun t : T => B.coord t.val
  have hm (t : T) : Measurable (u t) := B.coord_meas _
  have hp (t : T) := hq.trans t.property.1
  refine ⟨Filtration.natural u (fun i => (hm i).stronglyMeasurable),
    fun x => M.synth.continuous.comp
      ((B.coord_cont x hq).comp_continuous continuous_subtypeVal (fun s => s.property.1)),
    fun t => M.synth.continuous.measurable.comp (hm t), ?_, ?_⟩
  · intro f
    refine Motion.linear_martingale u hm (fun t => (B.coord_normal (hp t)).integrable)
      (fun t => B.mean (hp t)) ?_ (f.toContinuousLinearMap.comp M.synth)
    intro i j hij
    let restrict := fun (z : ↥(Icc 0 i.val) → I → ℝ) (k : Iic i) =>
      z ⟨k.val.val,hp k.val,k.property⟩
    have hr : Measurable restrict := Measurable.of_eval fun _ => measurable_pi_apply _
    exact (B.indep_past (hp i) (t := j.val) hij).symm.comp measurable_id hr
  · intro f t
    let L := f.toContinuousLinearMap.comp M.synth
    have := (B.coord_normal (hp t)).isGaussian_map
    have hi := ((Test.linear L).pow 128).integrable (μ.map (u t))
    exact hi.comp_measurable (hm t)

end Input

namespace HeatNorm
variable (p : TruePair.Block.Heat g)

def identityKernel (g : TruePair.Model I) (i j : I) := if j = i then (g.w i)⁻¹ else 0

lemma identity_action (x : I → ℝ) : TruePair.Block.act g (identityKernel g) x = x := by
  funext i
  simp [TruePair.Block.act,TruePair.smear,identityKernel,(g.volume i).ne']

def SingleMoment (M : Modes (I → ℝ) I) (q c : ℝ) :=
  ∀ a ≥ q, (∫ y, p.cost a y ∂M.low (2*a)) ≤ c * a ^ 32

lemma diff_bound {x y : I → ℝ} {s B : ℝ} (ha : 1 ≤ a) (hs : a ≤ s)
    (hx : p.cost a x ≤ B) (hy : p.cost a y ≤ B) :
    ‖p.J s (x-y)‖ ^ 128 ≤ 2^128 * B := by
  have ha' := zero_lt_one.trans_le ha
  have h : ‖p.J s (x-y)‖ ≤ 2 * max ‖p.J a x‖ ‖p.J a y‖ := by
    refine (p.decreasingNorm a s ha hs _).trans ?_
    rw [map_sub,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 128).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total ‖p.J a x‖ ‖p.J a y‖ with h|h
  · rw [max_eq_right h,p.norm_J ha',p.size_pow ha']; exact hy
  · rw [max_eq_left h,p.norm_J ha',p.size_pow ha']; exact hx

/-- Only the fixed-time normal moment remains. -/
theorem free_block (B : Input M μ) (hq : 1 ≤ q) (hm : SingleMoment p M q c) :
    BlockMoment μ q (2^128 * (4*c)) (fun t x =>
      ‖p.J t ((B.paths (zero_le_one.trans hq)).incr x t)‖) := by
  intro a ha
  have ha1 := hq.trans ha
  have ha0 := zero_lt_one.trans_le ha1
  have hqa : q ≤ 2*a := by linarith
  let T := ↥(Icc q (2*a))
  let b : T := ⟨2*a,hqa,le_rfl⟩
  let t₀ : T := ⟨q,le_rfl,hqa⟩
  let : Nonempty T := ⟨b⟩
  obtain ⟨_,hb⟩ := B.driver (zero_le_one.trans hq) (2*a)
  have htop : ∀ t : T, t ≤ b := fun t => t.property.2
  let K := identityKernel g
  obtain ⟨hi,he⟩ := env_bound (p := p) hb ha0 K htop
  have hle (t : T) (x : Ω) := cover (p := p) hb ha0 K t x
  simp only [K, identity_action] at he hle
  let R := env p a (fun t : T => B.X t.val) K
  refine ⟨fun x => 2^128 * R x, hi.const_mul _, fun x =>
    mul_nonneg (by positivity) (env_nonneg ha0 _ _ _), ?_, ?_⟩
  · intro x t ht
    let s : T := ⟨t,ha.trans ht.1,ht.2⟩
    simp only [Paths.incr,max_eq_right (ha.trans ht.1)]
    exact diff_bound p (x := B.X t x) (y := B.X q x) (B := R x) ha1 ht.1 (hle s x) (hle t₀ x)
  · have hc : Measurable (p.cost a) := by
      unfold TruePair.Block.Heat.cost
      exact (continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((coord_cont i).pow _)).measurable
    have hlaw := hm a ha
    rw [← B.X_law (by positivity : 0 ≤ 2*a),integral_map
      (show Measurable (B.X (2*a)) from M.synth.continuous.measurable.comp (B.coord_meas _)).aemeasurable
      hc.aestronglyMeasurable] at hlaw
    rw [integral_const_mul,mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_left hlaw (by norm_num))) (by positivity)

end HeatNorm
end Ordered.ScaleEvolution
end
