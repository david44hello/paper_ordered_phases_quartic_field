-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowPull

/-! The Itô formula from the present to infinite time, conditioned on the past.
The deterministic parameter moves with the squares of the resolvent. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Profile.Built.FlowPath
open ScaleEvolution

variable {I : Type} [Fintype I] {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {M : Modes (I → ℝ) I} {B : Input M μ} {V : (I → ℝ) → ℝ}

omit [Fintype I] in
lemma rate_sq_int (M : Modes (I → ℝ) I) {a : ℝ} (ha : 0 ≤ a) (k : I) :
    IntegrableOn (fun s => M.r s k ^ 2) (Ioi a) := by
  have hl : Tendsto (fun s => -M.r s k) atTop (𝓝 0) := by
    change Tendsto (fun s => -(M.mass k + s)⁻¹) atTop (𝓝 0)
    simpa using (((tendsto_const_nhds (x := M.mass k)).add_atTop tendsto_id).inv_tendsto_atTop).neg
  refine integrableOn_Ioi_deriv_of_nonneg (g := fun s => -M.r s k)
    (M.r_deriv ha k).neg.continuousAt.continuousWithinAt (fun s hs => ?_) (fun _ _ => sq_nonneg _) hl
  have h := (M.r_deriv (ha.trans (le_of_lt hs)) k).fun_neg
  rwa [neg_neg] at h

lemma diagonal_test {f : State I Θ → ℝ} (hf : Test f) (w : Θ) : Test (fun y : I → ℝ => f (y,y,w)) := by
  induction hf with
  | const c => exact Test.const c
  | linear l =>
    have he : (fun y : I → ℝ => l (y,y,w)) = fun y => l (y,y,0) + l (0,0,w) := by
      funext y
      rw [← map_add]
      simp
    rw [he]
    exact (test_of (l.comp ((ContinuousLinearMap.id ℝ (I → ℝ)).prod
      ((ContinuousLinearMap.id ℝ (I → ℝ)).prod 0))) fun _ => rfl).add (Test.const _)
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

/-- The state of the test at clamped times. -/
def spot (B : Input M μ) (θ : ℝ → Θ) (s : ℝ) (x : Ω) : State I Θ :=
  (B.Y x,B.coord (max 0 s) x,θ (max 0 s))

/-- The rate of the test per unit of the squared resolvent in one mode. -/
def part (B : Input M μ) (V : (I → ℝ) → ℝ) (θ : ℝ → Θ) (c : I → Θ) (f : State I Θ → ℝ) (k : I)
    (s : ℝ) (x : Ω) :=
  D (axis k) (D (axis k) f) (spot B θ s x)/2 - D (0,0,c k) f (spot B θ s x) -
    slope B V k s x * D (axis k) f (spot B θ s x)

lemma rate_parts {θ : ℝ → Θ} (c : I → Θ) (f : State I Θ → ℝ) {s : ℝ} (hs : 0 ≤ s) (x : Ω) :
    rate B V f s (-∑ k, M.r s k ^ 2 • c k) (θ s) x = ∑ k, M.r s k ^ 2 * part B V θ c f k s x := by
  have hD (z : State I Θ) : D ((0:I → ℝ),(0:I → ℝ),-∑ k, M.r s k ^ 2 • c k) f z =
      -∑ k, M.r s k ^ 2 * D (0,0,c k) f z := by
    rw [← D_sum]
    unfold D
    rw [← map_neg]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Prod.fst_sum,Prod.snd_sum]
  unfold rate part spot
  rw [hD,max_eq_right hs,Finset.sum_div,sub_eq_add_neg,← Finset.sum_neg_distrib,← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold vel
  rw [max_eq_right hs]
  ring

variable (hV : Well V)
include hV

/-- Second moments of tests, uniform in time. -/
lemma state_bound {θ : ℝ → Θ} {w : Θ} (hθ : ContinuousOn θ (Ici 0)) (hl : Tendsto θ atTop (𝓝 w))
    {f : State I Θ → ℝ} (hf : Test f) : ∃ m, ∀ s ≥ 0, (∫ x, f (B.Y x,B.coord s x,θ s) ^ 2 ∂law B V) ≤ m := by
  have hc := evolve_cont (B := B) hV le_rfl (A := univ) MeasurableSet.univ (hf.pow 2) hθ
  have hL := evolve_limit (B := B) hV le_rfl (A := univ) MeasurableSet.univ (hf.pow 2) hl
  obtain ⟨m,hm⟩ := bounded_of_limit hc hL
  refine ⟨m,fun s hs => ?_⟩
  have h := (Real.le_norm_self _).trans (hm s hs)
  simpa only [Measure.restrict_univ] using h

lemma part_facts {θ : ℝ → Θ} {w : Θ} (hθ : ContinuousOn θ (Ici 0)) (hl : Tendsto θ atTop (𝓝 w))
    (c : I → Θ) {f : State I Θ → ℝ} (hf : Test f) (k : I) :
    Measurable (fun p : ℝ × Ω => part B V θ c f k p.1 p.2) ∧
      ∃ m, ∀ s ≥ 0, Integrable (part B V θ c f k s) (law B V) ∧ (∫ x, ‖part B V θ c f k s x‖ ∂law B V) ≤ m := by
  have hp := probability (B := B) hV
  have hmax : Continuous (fun s : ℝ => max 0 s) := continuous_const.max continuous_id
  have hθ' : Continuous (fun s => θ (max 0 s)) := hθ.comp_continuous hmax fun s => le_max_left _ _
  have hz (x) : Continuous (fun s => spot B θ s x) := continuous_const.prodMk
    ((continuous_fst.comp (place_cont B x)).prodMk hθ')
  have hsm (s : ℝ) {h : State I Θ → ℝ} (hh : Test h) : Measurable (fun x => h (spot B θ s x)) :=
    state_meas hh _
  have hcc (x) {h : State I Θ → ℝ} (hh : Test h) : Continuous (fun s => h (spot B θ s x)) :=
    hh.smooth.continuous.comp (hz x)
  have t₁ := (hf.dir (axis k)).dir (axis k)
  have t₂ := hf.dir ((0:I → ℝ),(0:I → ℝ),c k)
  have t₃ := hf.dir (axis k)
  have hslm (s : ℝ) : Measurable (slope B V k s) := by
    unfold slope place
    exact (mean_continuous hV (hV.test.dir _)).measurable.comp ((B.coord_meas _).prodMk measurable_const)
  constructor
  · exact measurable_uncurry_of_continuous_of_measurable (u := part B V θ c f k)
      (fun x => (((hcc x t₁).div_const 2).sub (hcc x t₂)).sub ((slope_cont hV k x).mul (hcc x t₃)))
      (fun s => (((hsm s t₁).div_const 2).sub (hsm s t₂)).sub ((hslm s).mul (hsm s t₃)))
  · obtain ⟨m₁,h₁⟩ := state_bound (B := B) hV hθ hl t₁
    obtain ⟨m₂,h₂⟩ := state_bound (B := B) hV hθ hl t₂
    obtain ⟨m₃,h₃⟩ := state_bound (B := B) hV hθ hl t₃
    obtain ⟨m₄,h₄⟩ := mean_moments (B := B) hV (hV.test.dir (e k)) 2
    simp only [sq_abs] at h₄
    refine ⟨((1+m₁) + (1+m₂) + (m₄+m₃)),fun s hs => ?_⟩
    have hsp (x) : spot B θ s x = (B.Y x,B.coord s x,θ s) := by unfold spot; rw [max_eq_right hs]
    have hsl (x) : slope B V k s x = meanV V (D (e k) V) (B.coord s x,M.amp s) := by
      unfold slope place; rw [max_eq_right hs]
    have i₁ := state_int (B := B) hV hs (t₁.pow 2) (θ s)
    have i₂ := state_int (B := B) hV hs (t₂.pow 2) (θ s)
    have i₃ := state_int (B := B) hV hs (t₃.pow 2) (θ s)
    have i₄ := (h₄ s hs).1
    let R := fun x => ((1 + D (axis k) (D (axis k) f) (B.Y x,B.coord s x,θ s) ^ 2) +
      (1 + D (0,0,c k) f (B.Y x,B.coord s x,θ s) ^ 2)) +
        (meanV V (D (e k) V) (B.coord s x,M.amp s) ^ 2 + D (axis k) f (B.Y x,B.coord s x,θ s) ^ 2)
    have hR : Integrable R (law B V) :=
      (((integrable_const _).add i₁).add ((integrable_const _).add i₂)).add (i₄.add i₃)
    have hle (x) : ‖part B V θ c f k s x‖ ≤ R x := by
      unfold part
      rw [hsp,hsl,Real.norm_eq_abs]
      have key (a b g d : ℝ) : |a/2 - b - g*d| ≤ ((1+a^2)+(1+b^2))+(g^2+d^2) := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (a-1),sq_nonneg (a+1),sq_nonneg (b-1),sq_nonneg (b+1),
          sq_nonneg (g-d),sq_nonneg (g+d)]
      exact key _ _ _ _
    have hm : Measurable (part B V θ c f k s) :=
      ((((hsm s t₁).div_const 2).sub (hsm s t₂)).sub ((hslm s).mul (hsm s t₃)))
    have hi : Integrable (part B V θ c f k s) (law B V) :=
      hR.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    refine ⟨hi,(integral_mono hi.norm hR hle).trans ?_⟩
    have e₁ := integral_add (((integrable_const (1:ℝ)).add i₁).add ((integrable_const (1:ℝ)).add i₂)) (i₄.add i₃)
    have e₂ := integral_add ((integrable_const (1:ℝ)).add i₁) ((integrable_const (1:ℝ)).add i₂)
    have e₃ := integral_add (integrable_const (1:ℝ)) i₁
    have e₄ := integral_add (integrable_const (1:ℝ)) i₂
    have e₅ := integral_add i₄ i₃
    simp only [Pi.add_apply] at e₁ e₂ e₃ e₄ e₅
    unfold R
    rw [e₁,e₂,e₃,e₄,e₅]
    simp only [integral_const,probReal_univ,smul_eq_mul,mul_one]
    linarith [h₁ s hs,h₂ s hs,h₃ s hs,(h₄ s hs).2]

/-- The accumulated rate up to infinite time is integrable. -/
theorem rate_prod {θ : ℝ → Θ} {w : Θ} (hθ : ContinuousOn θ (Ici 0)) (hl : Tendsto θ atTop (𝓝 w))
    (c : I → Θ) {f : State I Θ → ℝ} (hf : Test f) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun p : ℝ × Ω => ∑ k, M.r p.1 k ^ 2 * part B V θ c f k p.1 p.2)
      ((volume.restrict (Ioi a)).prod (law B V)) := by
  have hp := probability (B := B) hV
  refine integrable_finsetSum _ fun k _ => ?_
  obtain ⟨hm,m,hb⟩ := part_facts (B := B) hV hθ hl c hf k
  have hrm : Measurable (fun s : ℝ => M.r s k ^ 2) := by unfold Modes.r; fun_prop
  have hj : StronglyMeasurable (fun p : ℝ × Ω => M.r p.1 k ^ 2 * part B V θ c f k p.1 p.2) :=
    ((hrm.comp measurable_fst).mul hm).stronglyMeasurable
  refine (integrable_prod_iff hj.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hb s (ha.trans (le_of_lt hs))).1.const_mul _
  · refine ((rate_sq_int M ha k).mul_const m).mono' hj.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [norm_mul,Real.norm_of_nonneg (sq_nonneg (M.r s k))]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb s (ha.trans (le_of_lt hs))).2 (sq_nonneg _)

/-- The formula from time a to infinity, given the past at time a. -/
theorem evolve_return {θ : ℝ → Θ} {w : Θ} (hθ : ContinuousOn θ (Ici 0)) (hl : Tendsto θ atTop (𝓝 w))
    (c : I → Θ) (hd : ∀ s > 0, HasDerivAt θ (-∑ k, M.r s k ^ 2 • c k) s)
    {f : State I Θ → ℝ} (hf : Test f) (hb : Blind f) {a : ℝ} (ha : 0 ≤ a) :
    (law B V)[fun x => f (B.Y x,B.Y x,w) - f (B.Y x,B.coord a x,θ a) -
      ∫ s in Ioi a, ∑ k, M.r s k ^ 2 * part B V θ c f k s x | past B a] =ᵐ[law B V] 0 := by
  have hp := probability (B := B) hV
  have hprod := rate_prod (B := B) hV hθ hl c hf ha
  have i₁ : Integrable (fun x => f (B.Y x,B.Y x,w)) (law B V) := terminal_int hV (diagonal_test hf w)
  have i₂ := state_int (B := B) hV ha hf (θ a)
  have i₃ : Integrable (fun x => ∫ s in Ioi a, ∑ k, M.r s k ^ 2 * part B V θ c f k s x) (law B V) :=
    hprod.swap.integral_prod_left
  have hE := (i₁.sub i₂).sub i₃
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (past_le B a) hE (fun _ _ _ => integrableOn_zero)
    (fun A hA _ => ?_) aestronglyMeasurable_zero
  have hAf := past_le_full B a A hA
  let Fn := fun s => ∫ x in A, f (B.Y x,B.coord s x,θ s) ∂law B V
  have hc : ContinuousOn Fn (Ici a) := evolve_cont hV ha hAf hf (hθ.mono (Ici_subset_Ici.mpr ha))
  have hlim : Tendsto Fn atTop (𝓝 (∫ x in A, f (B.Y x,B.Y x,w) ∂law B V)) := evolve_limit hV ha hAf hf hl
  have hpA := hprod.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := A)))
  have hder (s : ℝ) (hs : s ∈ Ioi a) : HasDerivAt Fn
      (∫ x in A, ∑ k, M.r s k ^ 2 * part B V θ c f k s x ∂law B V) s := by
    have h := evolve_past (B := B) hV ha hs hA hf hb (hd s (ha.trans_lt hs))
    simp_rw [rate_parts (B := B) (V := V) (θ := θ) c f (ha.trans (le_of_lt hs))] at h
    exact h
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto (hc a self_mem_Ici) hder hpA.integral_prod_left hlim
  rw [integral_integral_swap hpA] at hF
  have h₁ := integral_sub (i₁.sub i₂).integrableOn (i₃.integrableOn (s := A))
  have h₂ := integral_sub (i₁.integrableOn (s := A)) (i₂.integrableOn (s := A))
  simp only [Pi.sub_apply] at h₁
  rw [h₁,h₂,hF]
  simp [Fn]

end Ordered.Profile.Built.FlowPath
end
