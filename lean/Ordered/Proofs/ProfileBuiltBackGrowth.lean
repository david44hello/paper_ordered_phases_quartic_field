-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltBackSpace

/-! Random functions of time, continuous in probability and with moments bounded in time, at a fixed graph. They are closed under sums and products and give continuous curves in the localized Hilbert space. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical InnerProductSpace
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

section Process
variable {Ω : Type} [MeasurableSpace Ω]

/-- Only times t ≥ 1 enter. -/
structure BackProcess (P : Measure Ω) (f : ℝ → Ω → ℝ) : Prop where
  meas : Measurable (fun z : ℝ × Ω => f (max z.1 1) z.2)
  curve : ∀ s ≥ 1, ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝[Ici 1] s) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ᵐ x ∂P, Tendsto (fun n => f (τ (φ n)) x) atTop (𝓝 (f s x))
  moments : ∀ q : ℕ, ∃ m, ∀ t ≥ 1, Integrable (fun x => |f t x|^q) P ∧ (∫ x, |f t x|^q ∂P) ≤ m

variable {P : Measure Ω}

theorem back_dominated {u b : Ω → ℝ} {m : ℝ} (hu : Measurable u) (h₀ : ∀ x, 0 ≤ u x)
    (hb : Integrable b P) (h : ∀ x, u x ≤ b x) (hm : ∫ x, b x ∂P ≤ m) :
    Integrable u P ∧ ∫ x, u x ∂P ≤ m := by
  have hi : Integrable u P := hb.mono' hu.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (h₀ x)]; exact h x)
  exact ⟨hi,(integral_mono hi hb h).trans hm⟩

namespace BackProcess
variable {f g : ℝ → Ω → ℝ}

theorem at_time (hf : BackProcess P f) {t : ℝ} (ht : 1 ≤ t) : Measurable (f t) := by
  have h := hf.meas.comp (measurable_prodMk_left (x := t))
  simpa only [Function.comp_def,max_eq_left ht] using h

theorem add (hf : BackProcess P f) (hg : BackProcess P g) :
    BackProcess P (fun t x => f t x + g t x) where
  meas := hf.meas.add hg.meas
  curve s hs τ hτ := by
    obtain ⟨φ,hφ,a⟩ := hf.curve s hs τ hτ
    obtain ⟨ψ,hψ,b⟩ := hg.curve s hs (τ ∘ φ) (hτ.comp hφ.tendsto_atTop)
    refine ⟨φ ∘ ψ,hφ.comp hψ,?_⟩
    filter_upwards [a,b] with x a b
    exact (a.comp hψ.tendsto_atTop).add b
  moments q := by
    obtain ⟨m,hm⟩ := hf.moments q
    obtain ⟨n,hn⟩ := hg.moments q
    refine ⟨2^(q-1)*(m+n),fun t ht => ?_⟩
    obtain ⟨a,b⟩ := hm t ht
    obtain ⟨a',b'⟩ := hn t ht
    refine back_dominated (((hf.at_time ht).add (hg.at_time ht)).abs.pow_const q)
      (fun x => by positivity) ((a.add a').const_mul (2^(q-1))) (fun x => ?_) ?_
    · exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) q).trans
        (add_pow_le (abs_nonneg _) (abs_nonneg _) q)
    · rw [integral_const_mul]
      simp only [Pi.add_apply]
      rw [integral_add a a']
      exact mul_le_mul_of_nonneg_left (add_le_add b b') (by positivity)

theorem mul (hf : BackProcess P f) (hg : BackProcess P g) :
    BackProcess P (fun t x => f t x * g t x) where
  meas := hf.meas.mul hg.meas
  curve s hs τ hτ := by
    obtain ⟨φ,hφ,a⟩ := hf.curve s hs τ hτ
    obtain ⟨ψ,hψ,b⟩ := hg.curve s hs (τ ∘ φ) (hτ.comp hφ.tendsto_atTop)
    refine ⟨φ ∘ ψ,hφ.comp hψ,?_⟩
    filter_upwards [a,b] with x a b
    exact (a.comp hψ.tendsto_atTop).mul b
  moments q := by
    obtain ⟨m,hm⟩ := hf.moments (q*2)
    obtain ⟨n,hn⟩ := hg.moments (q*2)
    refine ⟨m+n,fun t ht => ?_⟩
    obtain ⟨a,b⟩ := hm t ht
    obtain ⟨a',b'⟩ := hn t ht
    refine back_dominated (((hf.at_time ht).mul (hg.at_time ht)).abs.pow_const q)
      (fun x => by positivity) (a.add a') (fun x => ?_) ?_
    · simp only [Pi.add_apply,Pi.mul_apply,abs_mul,mul_pow,pow_mul]
      nlinarith [sq_nonneg (|f t x|^q - |g t x|^q),sq_nonneg (|f t x|^q + |g t x|^q)]
    · simp only [Pi.add_apply]
      rw [integral_add a a']
      exact add_le_add b b'

theorem coefficient [IsProbabilityMeasure P] {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 1)) {m : ℝ}
    (hm : ∀ t ≥ 1, |c t| ≤ m) : BackProcess P (fun t _ => c t) where
  meas := by
    have h : Continuous fun t : ℝ => c (max t 1) :=
      hc.comp_continuous (by fun_prop) fun t => le_max_right _ _
    exact h.measurable.comp measurable_fst
  curve s hs τ hτ := ⟨id,strictMono_id,.of_forall fun _ => (hc s hs).tendsto.comp hτ⟩
  moments q := ⟨m^q,fun t ht => ⟨integrable_const _,by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hm t ht) q⟩⟩

theorem const [IsProbabilityMeasure P] (c : ℝ) : BackProcess P (fun _ _ => c) :=
  coefficient continuousOn_const (m := |c|) fun _ _ => le_rfl

theorem sub [IsProbabilityMeasure P] (hf : BackProcess P f) (hg : BackProcess P g) :
    BackProcess P (fun t x => f t x - g t x) := by
  simpa only [neg_mul,one_mul,← sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem neg [IsProbabilityMeasure P] (hf : BackProcess P f) :
    BackProcess P (fun t x => -f t x) := by
  simpa only [neg_mul,one_mul] using (const (-1)).mul hf

theorem pow [IsProbabilityMeasure P] (hf : BackProcess P f) (n : ℕ) :
    BackProcess P (fun t x => f t x^n) := by
  induction n with
  | zero => simpa only [pow_zero] using const (P := P) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem div_const [IsProbabilityMeasure P] (hf : BackProcess P f) (c : ℝ) :
    BackProcess P (fun t x => f t x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

theorem sum [IsProbabilityMeasure P] {ι : Type} (s : Finset ι) {F : ι → ℝ → Ω → ℝ}
    (h : ∀ i, BackProcess P (F i)) : BackProcess P (fun t x => ∑ i ∈ s, F i t x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (P := P) 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- A random variable with all moments, constant in time. -/
theorem fixed {u : Ω → ℝ} (hu : Measurable u) (hm : ∀ q : ℕ, Integrable (fun x => |u x|^q) P) :
    BackProcess P (fun _ x => u x) where
  meas := hu.comp measurable_snd
  curve _ _ _ _ := ⟨id,strictMono_id,.of_forall fun _ => tendsto_const_nhds⟩
  moments q := ⟨_,fun _ _ => ⟨hm q,le_rfl⟩⟩

theorem freeze (hf : BackProcess P f) {t : ℝ} (ht : 1 ≤ t) : BackProcess P (fun _ x => f t x) :=
  fixed (hf.at_time ht) fun q => ((hf.moments q).choose_spec t ht).1

/-- The mean of a nonnegative process which vanishes at one time. The second moment removes large values. -/
theorem vanishes [IsProbabilityMeasure P] (hf : BackProcess P f) (h₀ : ∀ t x, 0 ≤ f t x) {s : ℝ}
    (hs : 1 ≤ s) (hz : ∀ x, f s x = 0) :
    Tendsto (fun t => ∫ x, f t x ∂P) (𝓝[Ici 1] s) (𝓝 0) := by
  obtain ⟨m,hm⟩ := hf.moments 2
  have hm₀ : 0 ≤ m := (integral_nonneg fun x => by positivity).trans (hm 1 le_rfl).2
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε/(2*(m+1))
  have hη : 0 < η := by positivity
  have hp (t x) : 0 < 1+η*f t x := by have := h₀ t x; positivity
  have hd : Tendsto (fun t => ∫ x, f t x/(1+η*f t x) ∂P) (𝓝[Ici 1] s) (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun τ hτ => ?_
    obtain ⟨φ,hφ,hc⟩ := hf.curve s hs τ hτ
    refine ⟨φ,?_⟩
    have h := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := atTop)
      (F := fun n x => f (τ (φ n)) x/(1+η*f (τ (φ n)) x)) (f := fun _ => 0) (fun _ => η⁻¹) ?_ ?_
      (integrable_const _) ?_
    · simpa only [integral_zero] using h
    · filter_upwards [(hτ.comp hφ.tendsto_atTop).eventually self_mem_nhdsWithin] with n hn
      have h := hf.at_time (show 1 ≤ τ (φ n) from hn)
      exact (h.div ((h.const_mul η).const_add 1)).aestronglyMeasurable
    · refine .of_forall fun n => .of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (h₀ _ x) (hp _ x).le),div_le_iff₀ (hp _ x),
        mul_add,mul_one,inv_mul_cancel_left₀ hη.ne']
      linarith [inv_pos.mpr hη]
    · filter_upwards [hc] with x h'
      rw [hz x] at h'
      have h'' := h'.div ((h'.const_mul η).const_add 1) (by norm_num)
      simpa only [mul_zero,add_zero,zero_div,Pi.div_def] using h''
  filter_upwards [(Metric.tendsto_nhds.mp hd) (ε/2) (by positivity),self_mem_nhdsWithin] with t h ht
  have hi : Integrable (f t) P := by
    have := ((hf.moments 1).choose_spec t ht).1
    simpa only [pow_one,abs_of_nonneg (h₀ t _)] using this
  have hi₂ : Integrable (fun x => f t x^2) P := by
    simpa only [abs_of_nonneg (h₀ t _)] using (hm t ht).1
  have hi₁ : Integrable (fun x => f t x/(1+η*f t x)) P := by
    refine hi.mono' ((hf.at_time ht).div (((hf.at_time ht).const_mul η).const_add 1)).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (h₀ t x) (hp t x).le)]
    exact div_le_self (h₀ t x) (by linarith [mul_nonneg hη.le (h₀ t x)])
  have hle : ∫ x, f t x ∂P ≤ (∫ x, f t x/(1+η*f t x) ∂P) + η*m := by
    have h₁ : ∫ x, f t x ∂P ≤ ∫ x, (f t x/(1+η*f t x) + η*f t x^2) ∂P := by
      refine integral_mono hi (hi₁.add (hi₂.const_mul η)) fun x => ?_
      have hq := hp t x
      have hq' := h₀ t x
      change f t x ≤ f t x/(1+η*f t x) + η*f t x^2
      rw [div_add' _ _ _ hq.ne',le_div_iff₀ hq]
      have := mul_nonneg hη.le (pow_nonneg hq' 3)
      nlinarith [mul_nonneg hη.le this]
    rw [integral_add hi₁ (hi₂.const_mul η),integral_const_mul] at h₁
    refine h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hη.le) _)
    simpa only [abs_of_nonneg (h₀ t _)] using (hm t ht).2
  have hηm : η*m < ε/2 := by
    unfold η
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  rw [Real.dist_eq,sub_zero] at h ⊢
  rw [abs_of_nonneg (integral_nonneg fun x => h₀ t x)]
  linarith [le_abs_self (∫ x, f t x/(1+η*f t x) ∂P)]

/-- Convergence in mean square gives almost sure convergence along a subsequence. -/
theorem curve_of_square (hm : Measurable (fun z : ℝ × Ω => f (max z.1 1) z.2))
    (hq : ∀ t ≥ 1, Integrable (fun x => |f t x|^2) P) {s : ℝ} (hs : 1 ≤ s)
    (h : Tendsto (fun r => ∫ x, (f r x - f s x)^2 ∂P) (𝓝[Ici 1] s) (𝓝 0)) (τ : ℕ → ℝ)
    (hτ : Tendsto τ atTop (𝓝[Ici 1] s)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂P, Tendsto (fun n => f (τ (φ n)) x) atTop (𝓝 (f s x)) := by
  have hf (t : ℝ) (ht : 1 ≤ t) : Measurable (f t) := by
    have h := hm.comp (measurable_prodMk_left (x := t))
    simpa only [Function.comp_def,max_eq_left ht] using h
  have hi (t : ℝ) (ht : 1 ≤ t) : Integrable (fun x => (f t x - f s x)^2) P := by
    refine (((hq t ht).add (hq s hs)).const_mul 2).mono'
      (((hf t ht).sub (hf s hs)).pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
    simp only [Pi.add_apply,sq_abs]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f t x + f s x)]
  have hd : TendstoInMeasure P (fun n x => (f (τ n) x - f s x)^2) atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have h' := (ENNReal.tendsto_ofReal (h.comp hτ))
    rw [ENNReal.ofReal_zero] at h'
    refine h'.congr' ?_
    filter_upwards [hτ.eventually self_mem_nhdsWithin] with n hn
    have hn : 1 ≤ τ n := hn
    have he : ((fun x => (f (τ n) x - f s x)^2) - fun _ => (0:ℝ)) =
        fun x => (f (τ n) x - f s x)^2 := by ext x; simp
    rw [he,eLpNorm_one_eq_lintegral_enorm
      (hi _ hn).aestronglyMeasurable,Function.comp_apply,
      ofReal_integral_eq_lintegral_ofReal (hi _ hn) (.of_forall fun x => sq_nonneg _)]
    exact lintegral_congr fun x => (Real.enorm_of_nonneg (sq_nonneg _)).symm
  obtain ⟨φ,hφ,hc⟩ := hd.exists_seq_tendsto_ae
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hc] with x hx
  have h₁ := hx.sqrt
  simp only [Real.sqrt_zero,Real.sqrt_sq_eq_abs] at h₁
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact h₁

end BackProcess
end Process

section Curves
variable {k : ℕ} {G : Collars.Grid (Fin k)} {v : Fin k → ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {M : ℝ}

/-- A size from second moments at each site. -/
theorem back_size_of (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M) {f : Ω → Fin k → ℝ}
    (hf : ∀ i, Measurable fun x => f x i) (hi : ∀ i, Integrable (fun x => |f x i|^2) P) {b : ℝ}
    (hb : M⁻¹ * ∑ i, G.w i * v i * ∫ x, |f x i|^2 ∂P ≤ b) :
    BackSize G v P M 2 f (Real.sqrt b) := by
  have h₀ : 0 ≤ M⁻¹ * ∑ i, G.w i * v i * ∫ x, |f x i|^2 ∂P :=
    mul_nonneg (inv_pos.mpr hM).le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hw i).le (hv i).le) (integral_nonneg fun x => by positivity))
  exact ⟨fun i => (hf i).aestronglyMeasurable,Real.sqrt_nonneg _,hi,
    hb.trans_eq (Real.sq_sqrt (h₀.trans hb)).symm⟩

theorem back_mem_of [SFinite P] (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M) {f : Ω → Fin k → ℝ}
    (hf : ∀ i, Measurable fun x => f x i) (hi : ∀ i, Integrable (fun x => |f x i|^2) P) :
    MemLp (fun z : Fin k × Ω => f z.2 z.1) 2 (local' G v P M) :=
  (back_size hw hv hM (back_size_of hw hv hM hf hi le_rfl)).1

variable {f : Fin k → ℝ → Ω → ℝ}

theorem back_process_mem [SFinite P] (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    (hf : ∀ i, BackProcess P (f i)) {t : ℝ} (ht : 1 ≤ t) :
    MemLp (fun z : Fin k × Ω => f z.1 t z.2) 2 (local' G v P M) :=
  back_mem_of (f := fun x i => f i t x) hw hv hM (fun i => (hf i).at_time ht)
    fun i => (((hf i).moments 2).choose_spec t ht).1

theorem back_process_size (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    (hf : ∀ i, BackProcess P (f i)) :
    ∃ m, ∀ t ≥ 1, BackSize G v P M 2 (fun x i => f i t x) m := by
  choose m hm using fun i => (hf i).moments 2
  refine ⟨Real.sqrt (M⁻¹ * ∑ i, G.w i * v i * m i),fun t ht => ?_⟩
  refine back_size_of hw hv hM (fun i => (hf i).at_time ht) (fun i => (hm i t ht).1) ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hm i t ht).2 (mul_nonneg (hw i).le (hv i).le)) (inv_pos.mpr hM).le

theorem back_process_joint (hf : ∀ i, BackProcess P (f i)) :
    Measurable (fun z : ℝ × (Fin k × Ω) => f z.2.1 (max z.1 1) z.2.2) := by
  have h : Measurable (fun z : Fin k × (ℝ × Ω) => f z.1 (max z.2.1 1) z.2.2) :=
    measurable_from_prod_countable_right fun i => (hf i).meas
  exact h.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

theorem back_sub {f g : Ω → Fin k → ℝ}
    (hf : MemLp (fun z : Fin k × Ω => f z.2 z.1) 2 (local' G v P M))
    (hg : MemLp (fun z : Fin k × Ω => g z.2 z.1) 2 (local' G v P M)) :
    backLp G v P M (fun x i => f x i - g x i) = backLp G v P M f - backLp G v P M g := by
  have h : MemLp (fun z : Fin k × Ω => (fun x i => f x i - g x i) z.2 z.1) 2 (local' G v P M) :=
    hf.sub hg
  rw [backLp,backLp,backLp,dif_pos h,dif_pos hf,dif_pos hg]
  exact MemLp.toLp_sub hf hg

theorem back_process_continuous [IsProbabilityMeasure P] (hw : ∀ i, 0 < G.w i)
    (hv : ∀ i, 0 < v i) (hM : 0 < M) (hf : ∀ i, BackProcess P (f i)) :
    Continuous fun t => backLp G v P M fun x i => f i (max t 1) x := by
  have hc : ContinuousOn (fun t => backLp G v P M fun x i => f i t x) (Ici 1) := by
    intro s hs
    have hs : 1 ≤ s := hs
    let D (i : Fin k) (t : ℝ) (x : Ω) := (f i t x - f i s x)^2
    have hD (i) : BackProcess P (D i) := ((hf i).sub ((hf i).freeze hs)).pow 2
    have hD₀ (i) := (hD i).vanishes (fun t x => sq_nonneg _) hs fun x => by simp [D]
    have hsum : Tendsto (fun t => Real.sqrt (M⁻¹ * ∑ i, G.w i * v i * ∫ x, D i t x ∂P))
        (𝓝[Ici 1] s) (𝓝 0) := by
      have h := ((tendsto_finsetSum Finset.univ fun i _ =>
        (hD₀ i).const_mul (G.w i * v i)).const_mul M⁻¹).sqrt
      simpa only [mul_zero,Finset.sum_const_zero,Real.sqrt_zero] using h
    rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun t => norm_nonneg _) ?_ hsum
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 1 ≤ t := ht
    rw [← back_sub (back_process_mem hw hv hM hf ht) (back_process_mem hw hv hM hf hs)]
    refine (back_size hw hv hM (back_size_of hw hv hM (fun i => ?_) (fun i => ?_) (le_of_eq ?_))).2
    · exact ((hf i).at_time ht).sub ((hf i).at_time hs)
    · have h := (((hD i).moments 1).choose_spec t ht).1
      simp only [pow_one,D,abs_pow] at h
      exact h
    · simp only [sq_abs,D]
  exact hc.comp_continuous (by fun_prop) fun t => le_max_right _ _

end Curves

end Ordered.Profile.Built
end
