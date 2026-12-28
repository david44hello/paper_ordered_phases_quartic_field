-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopCutoffSites

/-! Section 22. Exponential moments of the sharp half cutoffs, uniform in
the cutoff. The Nelson argument of Section 9 is applied to the sequence
stopped at a finite cutoff, with one constant for all stopping indices. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real ProbabilityTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity.Rings
open RingModes Longitude

variable {n : ℕ} {R b : ℝ} (P : Model n R b) [NeZero n] (B : Vertex n)

abbrev sharp (l : ℕ) : OU.State → ℝ := total P Symbol.one l B

abbrev sharpSystem : Interaction :=
  system (fun _ => 0) (sharp P B) measurable_const (fun l => total_meas P _ l B)

abbrev stopped (N : ℕ) : Interaction :=
  system (sharp P B N) (fun l => sharp P B (min l N)) (total_meas P _ N B)
    (fun l => total_meas P _ (min l N) B)

theorem finite_tail {A : ℝ} (h : B.Bounded A) :
    ∃ C, 0 < C ∧ (sharpSystem P B).FiniteTail C := by
  let K := 100 * A^2 * (1+3*rowSize P)
  let C := 1 + √|K|
  have hC : 0 < C := by unfold C; positivity
  have hK : 100 * A^2 * (1+3*rowSize P) ≤ C^2 := by
    change K ≤ C^2
    unfold C
    nlinarith [sq_sqrt (abs_nonneg K),sqrt_nonneg |K|,le_abs_self K]
  exact ⟨C,hC,((row_bounds P B h).nested (data_bound P B h Symbol.one) hK).finiteTail
    (data_bound P B h Symbol.one) (fun l => ae_of_all _ fun _ => rfl)⟩

/-- A vertex with a strictly positive quartic coefficient. -/
structure Vertex.Positive (B : Vertex n) (a A : ℝ) : Prop where
  pos : 0 < a
  leading : ∀ x, B.L x ∈ Set.Icc a A
  mass : ∀ x, |B.d x| ≤ A

omit [NeZero n] in
theorem Vertex.Positive.bounded {B : Vertex n} {a A : ℝ} (h : B.Positive a A) : B.Bounded A :=
  fun x => ⟨(abs_of_pos (h.pos.trans_le (h.leading x).1)).le.trans (h.leading x).2,h.mass x⟩

omit [NeZero n] in
theorem variance_bound {l : ℕ} (hl : 1 ≤ l) (i : Fin n) :
    |variance P (Symbol.one.mul Symbol.one) l i| ≤ 36*size P*(l:ℝ) := by
  have hs := size_nonneg P
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun k => size P * (1/Cube.width k)) fun k _ => ?_).trans ?_)
  · rw [mul_one_div]
    exact small P _ i i k
  · rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (harmonic_low l) hs).trans ?_
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hl')]

theorem lower_bound {a A : ℝ} (h : B.Positive a A) :
    ∃ C, 0 < C ∧ ∀ l : ℕ, 1 ≤ l → ∀ᵐ s ∂OU.μ, -C*(l:ℝ)^2 ≤ sharp P B l s := by
  have ha := h.pos
  have hA : 0 < A := ha.trans_le ((h.leading (0,0)).1.trans (h.leading (0,0)).2)
  refine ⟨10*A*(36*size P)^2 + (A/2)^2/(2*a) + 1,by positivity,fun l hl => ?_⟩
  obtain ⟨M,hM⟩ := data_bound (V := fun _ => 0) (cut := sharp P B) (hV := measurable_const)
    (hc := fun l => total_meas P _ l B) P B h.bounded Symbol.one l
  refine GaussianSites.lower (X := sharpSystem P B) (F := sites P Symbol.one l B)
    (ν := places n) hl ?_ hM (ae_of_all _ fun _ => rfl)
  refine ⟨a,A,A/2,36*size P,ha,by linarith,fun x => ⟨h.leading x,variance_bound P hl x.1,?_⟩⟩
  change |quadratic (B.L x) 0 (B.d x)| ≤ _
  rw [quadratic,mul_zero,zero_add,abs_div,abs_two]
  exact div_le_div_of_nonneg_right (h.mass x) zero_le_two

theorem stopped_hyper (hc : GaussianSites.DegreeFour) {A : ℝ} (h : B.Bounded A) (N : ℕ) :
    (stopped P B N).Hypercontractive := by
  intro l _ p hp
  let F : ℕ → GaussianSites (Place n) (sharpSystem P B) := fun l => sites P Symbol.one l B
  have hm (l : ℕ) : ∃ g ∈ (GaussianSites.space F).topologicalClosure,
      ⇑g =ᵐ[OU.μ] sharp P B l := by
    obtain ⟨M,hM⟩ := data_bound (V := fun _ => 0) (cut := sharp P B) (hV := measurable_const)
      (hc := fun l => total_meas P _ l B) P B h Symbol.one l
    exact GaussianSites.action_mem (X := sharpSystem P B) F (places n) l hM
      (ae_of_all _ fun _ => rfl)
  obtain ⟨f,hf,he⟩ := hm N
  obtain ⟨g,hg,hg'⟩ := hm (min l N)
  refine hc F (joint P B) (fun s => sharp P B N s - sharp P B (min l N) s)
    ⟨f-g,(GaussianSites.space F).topologicalClosure.sub_mem hf hg,?_⟩ p hp
  filter_upwards [Lp.coeFn_sub f g,he,hg'] with s h1 h2 h3
  simp only [h1,Pi.sub_apply,h2,h3]

theorem stopped_control (hc : GaussianSites.DegreeFour) {a A : ℝ} (h : B.Positive a A) :
    ∃ C, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → (stopped P B N).Control C := by
  obtain ⟨C,hC,ht⟩ := finite_tail P B h.bounded
  obtain ⟨D,hD,hl⟩ := lower_bound P B h
  have hE : 0 < max C D := lt_max_of_lt_left hC
  refine ⟨max C D,hE,fun N hN => ?_⟩
  refine Interaction.ChaosTail.control ⟨fun l hl' => ?_,stopped_hyper P B hc h.bounded N⟩ hE
    (fun l hl' => ?_)
  · change (∫ s, |sharp P B N s - sharp P B (min l N) s|^2 ∂OU.μ) ≤ _
    rcases le_total l N with hle|hle
    · rw [min_eq_left hle]
      refine (ht l hl' N hle).2.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [min_eq_right hle]
      simp only [sub_self,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        integral_zero]
      positivity
  · filter_upwards [hl (min l N) (le_min hl' hN)] with s hs
    refine le_trans ?_ hs
    have h1 : ((min l N : ℕ):ℝ)^2 ≤ (l:ℝ)^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast min_le_left l N) 2
    have h2 : D * ((min l N : ℕ):ℝ)^2 ≤ max C D * (l:ℝ)^2 :=
      mul_le_mul (le_max_right _ _) h1 (sq_nonneg _) hE.le
    linarith

/-- Scale the interaction and its coefficients. -/
def Vertex.scale (B : Vertex n) (t : ℝ) : Vertex n where
  L x := t * B.L x
  d x := t * B.d x
  ml := B.ml.const_mul t
  md := B.md.const_mul t

omit [NeZero n] in
theorem total_scale (q : Symbol) (l : ℕ) (t : ℝ) (s : OU.State) :
    total P q l (B.scale t) s = t * total P q l B s := by
  unfold total
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold value₀ Longitude.site quadratic Vertex.scale
  ring

/-- Exponential moments of every order, uniform in the sharp cutoff. -/
theorem uniform_exp (hc : GaussianSites.DegreeFour) {a A : ℝ} (h : B.Positive a A)
    {t : ℝ} (ht : 0 < t) : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      Integrable (fun s => exp (-t * sharp P B N s)) OU.μ ∧
      (∫ s, exp (-t * sharp P B N s) ∂OU.μ) ≤ C := by
  have hs : (B.scale t).Positive (t*a) (t*A) :=
    ⟨mul_pos ht h.pos,fun x => ⟨mul_le_mul_of_nonneg_left (h.leading x).1 ht.le,
      mul_le_mul_of_nonneg_left (h.leading x).2 ht.le⟩,fun x => by
        change |t * B.d x| ≤ _
        rw [abs_mul,abs_of_pos ht]
        exact mul_le_mul_of_nonneg_left (h.mass x) ht.le⟩
  obtain ⟨C,hC,hN⟩ := stopped_control P (B.scale t) hc hs
  refine ⟨∑' i, Interaction.majorant C i,fun N h1 => ?_⟩
  have he : (fun s => exp (-t * sharp P B N s)) =
      fun s => exp (-(stopped P (B.scale t) N).V s) := by
    funext s
    change _ = exp (-total P Symbol.one N (B.scale t) s)
    rw [total_scale,neg_mul]
  rw [he]
  exact ⟨(hN N h1).exp_integrable,hasSum_le (hN N h1).layer_bound (hN N h1).hasSum_weight
    (Interaction.majorant_summable hC).hasSum⟩

end Ordered.RingLoop
end
