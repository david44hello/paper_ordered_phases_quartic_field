-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowGraph

/-! Moments uniform in time, continuity in mean square, the observation form
and the exponential moments of the Gaussian companion. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Profile.Built.FlowSite
open ScaleEvolution Thermal FlowPath Collars

/-- Pathwise continuity and a uniform fourth moment give continuity in mean square. -/
theorem mean_square_cont {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → Ω → ℝ} (hc : ∀ x, Continuous (fun s => f s x)) (hm : ∀ s, Measurable (f s)) {m : ℝ}
    (h : ∀ s, Integrable (fun x => |f s x|^4) P ∧ (∫ x, |f s x|^4 ∂P) ≤ m) (t : ℝ) :
    Tendsto (fun s => ∫ x, (f s x - f t x)^2 ∂P) (𝓝 t) (𝓝 0) := by
  have hm0 : 0 ≤ m := (integral_nonneg fun _ => by positivity).trans (h 0).2
  let d := fun s x => (f s x - f t x)^2
  have hd0 (s x) : 0 ≤ d s x := sq_nonneg _
  have hdm (s) : Measurable (d s) := ((hm s).sub (hm t)).pow_const 2
  have hd2 (s x) : d s x ^ 2 ≤ 8 * (|f s x|^4 + |f t x|^4) := by
    have e₁ : |f s x|^4 = f s x ^ 4 := by rw [← abs_pow,abs_of_nonneg (by positivity)]
    have e₂ : |f t x|^4 = f t x ^ 4 := by rw [← abs_pow,abs_of_nonneg (by positivity)]
    rw [e₁,e₂]
    unfold d
    nlinarith [sq_nonneg (f s x + f t x),sq_nonneg (f s x ^ 2 - f t x ^ 2),
      sq_nonneg ((f s x + f t x)^2),mul_nonneg (sq_nonneg (f s x + f t x)) (sq_nonneg (f s x - f t x)),
      sq_nonneg (f s x ^ 2 + f t x ^ 2 - 2 * (f s x * f t x)),sq_nonneg (f s x * f t x)]
  have hi (s) : Integrable (fun x => 8 * (|f s x|^4 + |f t x|^4)) P := ((h s).1.add (h t).1).const_mul 8
  have hi2 (s) : Integrable (fun x => d s x ^ 2) P := (hi s).mono' ((hdm s).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hd2 s x)
  have hb (s) : (∫ x, d s x ^ 2 ∂P) ≤ 16 * m := by
    refine (integral_mono (hi2 s) (hi s) (hd2 s)).trans ?_
    rw [integral_const_mul,integral_add (h s).1 (h t).1]
    linarith [(h s).2,(h t).2]
  have hi1 (s) : Integrable (d s) P := by
    refine ((integrable_const (1:ℝ)).add (hi2 s)).mono' (hdm s).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hd0 s x)]
    change d s x ≤ 1 + d s x ^ 2
    nlinarith [sq_nonneg (d s x - 1)]
  have hmin (K : ℝ) (hK : 0 < K) : Tendsto (fun s => ∫ x, min (d s x) K ∂P) (𝓝 t) (𝓝 0) := by
    have hz : (∫ _ : Ω, (0:ℝ) ∂P) = 0 := integral_zero _ _
    rw [← hz]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (Eventually.of_forall fun s => ((hdm s).min measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun s => ae_of_all _ fun x => ?_) (integrable_const K) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (le_min (hd0 s x) hK.le)]
      exact min_le_right _ _
    · have hcx : Continuous (fun s => min (d s x) K) :=
        (((hc x).sub continuous_const).pow 2).min continuous_const
      have := hcx.tendsto t
      simpa [d,hK.le] using this
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := 32*m/ε + 1
  have hK : 0 < K := by positivity
  have hKε : 16*m/K ≤ ε/2 := by
    rw [div_le_iff₀ hK]
    have : ε/2 * K = 16*m + ε/2 := by unfold K; field_simp; ring
    linarith
  filter_upwards [(Metric.tendsto_nhds.mp (hmin K hK)) (ε/2) (by positivity)] with s hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun x => le_min (hd0 s x) hK.le)] at hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (hd0 s))]
  have himin : Integrable (fun x => min (d s x) K) P := (integrable_const K).mono'
    ((hdm s).min measurable_const).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (le_min (hd0 s x) hK.le)]; exact min_le_right _ _)
  have hle (x) : d s x ≤ min (d s x) K + d s x ^ 2 / K := by
    rcases le_total (d s x) K with hx | hx
    · rw [min_eq_left hx]; exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hx]
      refine le_add_of_nonneg_of_le hK.le ?_
      rw [le_div_iff₀ hK,sq]
      exact mul_le_mul_of_nonneg_left hx (hd0 s x)
  calc (∫ x, d s x ∂P) ≤ ∫ x, (min (d s x) K + d s x ^ 2 / K) ∂P :=
        integral_mono (hi1 s) (himin.add ((hi2 s).div_const K)) hle
    _ = (∫ x, min (d s x) K ∂P) + (∫ x, d s x ^ 2 ∂P)/K := by
        rw [integral_add himin ((hi2 s).div_const K),integral_div]
    _ < ε/2 + ε/2 := add_lt_add_of_lt_of_le hs ((div_le_div_of_nonneg_right (hb s) hK.le).trans hKε)
    _ = ε := by ring

variable {k : ℕ} {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}
  {F : FlowModes.Frame G.w L T} (κ β : Fin k → ℝ)
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Input F.M μ}

lemma state_site (M : Modes' k) (i : Fin k) : Test (fun z : State (Fin k) ℝ => M.synth z.2.1 i) :=
  test_of (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).comp M.synth).comp
    ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin k → ℝ) × ℝ)))) fun _ => rfl

lemma power_split (z : ℝ) (q : ℕ) : |z|^q ≤ 1 + z^(2*q) := by
  have h : z^(2*q) = (|z|^q)^2 := by rw [mul_comm,pow_mul,← sq_abs (z^q),abs_pow]
  rw [h]
  nlinarith [sq_nonneg (|z|^q - 1),abs_nonneg z]

/-- Moments of the observation, uniform in time, for any interaction. -/
theorem coord_moments {V : (Fin k → ℝ) → ℝ} (hV : Well V) (q : ℕ) (i : Fin k) : ∃ m, ∀ s ≥ 0,
    Integrable (fun x => |F.M.synth (B.coord s x) i|^q) (law B V) ∧
      (∫ x, |F.M.synth (B.coord s x) i|^q ∂law B V) ≤ m := by
  have hp := probability (B := B) hV
  let f : State (Fin k) ℝ → ℝ := fun z => F.M.synth z.2.1 i ^ (2*q)
  have hf : Test f := (state_site F.M i).pow _
  have hc := evolve_cont (B := B) (θ := fun _ => (0:ℝ)) hV le_rfl MeasurableSet.univ hf continuousOn_const
  have hl := evolve_limit (B := B) (θ := fun _ => (0:ℝ)) hV le_rfl MeasurableSet.univ hf tendsto_const_nhds
  obtain ⟨m,hm⟩ := bounded_of_limit hc hl
  refine ⟨1+m,fun s hs => ?_⟩
  have hi := (represent (B := B) (θ := fun _ => (0:ℝ)) hV le_rfl hs MeasurableSet.univ hf).1
  rw [integrableOn_univ] at hi
  have hb := hm s hs
  simp only [Measure.restrict_univ] at hb
  have hj : Integrable (fun x => 1 + F.M.synth (B.coord s x) i ^ (2*q)) (law B V) := (integrable_const _).add hi
  have hmeas : Measurable (fun x => |F.M.synth (B.coord s x) i|^q) :=
    ((((site_test F.M i).smooth.continuous.measurable.comp (B.coord_meas s)).norm).pow_const q)
  have hk : Integrable (fun x => |F.M.synth (B.coord s x) i|^q) (law B V) :=
    hj.mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact power_split _ _)
  refine ⟨hk,(integral_mono hk hj fun x => power_split _ _).trans ?_⟩
  rw [integral_add (integrable_const _) hi]
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one]
  exact add_le_add le_rfl ((Real.le_norm_self _).trans hb)

variable (hκ : ∀ i, 0 < κ i)
include hκ

/-- Moments of all three processes for every real time. -/
theorem path_moments (h0 : ∀ x, B.W 0 x = 0) (q : ℕ) (i : Fin k) : ∃ m, ∀ t,
    (Integrable (fun x => |pathX F B t x i|^q) (inter F κ β B) ∧
      Integrable (fun x => |pathg F κ β B t x i|^q) (inter F κ β B)) ∧
    (∫ x, |pathX F B t x i|^q ∂inter F κ β B) ≤ m ∧ (∫ x, |pathg F κ β B t x i|^q ∂inter F κ β B) ≤ m ∧
    (1 ≤ t → Integrable (fun x => |pathY F κ β B t x i|^q) (inter F κ β B) ∧
      (∫ x, |pathY F κ β B t x i|^q ∂inter F κ β B) ≤ m) := by
  have hW := well_valid G κ β hκ F.M
  obtain ⟨m₁,h₁⟩ := coord_moments (B := B) hW q i
  obtain ⟨m₂,h₂⟩ := coord_moments (B := B) (F := F) zero_well q i
  obtain ⟨m₃,h₃⟩ := mean_moments (B := B) hW (force_test G κ β F.M i) q
  rw [law_zero] at h₂
  refine ⟨max m₁ (max m₂ m₃),fun t => ⟨⟨(h₁ _ (le_max_left _ _)).1,(h₃ _ (le_max_left _ _)).1⟩,
    (h₁ _ (le_max_left _ _)).2.trans (le_max_left _ _),
    (h₃ _ (le_max_left _ _)).2.trans ((le_max_right _ _).trans (le_max_right _ _)),fun ht => ?_⟩⟩
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  obtain ⟨i₂,b₂⟩ := h₂ _ hs
  have hlaw := inn_law (B := B) hW h0 hs
  have hfm : Measurable (fun y : Fin k → ℝ => |F.M.synth y i|^q) :=
    ((site_test F.M i).smooth.continuous.measurable.norm).pow_const q
  have hm := inn_measurable (B := B) hW hs
  have hj := (integrable_map_measure (μ := μ) hfm.aestronglyMeasurable (B.coord_meas (t-1)).aemeasurable).mpr i₂
  have he := integral_map (μ := μ) (B.coord_meas (t-1)).aemeasurable (f := fun y => |F.M.synth y i|^q)
    hfm.aestronglyMeasurable
  rw [← hlaw] at hj he
  refine ⟨(integrable_map_measure hfm.aestronglyMeasurable hm.aemeasurable).mp hj,?_⟩
  have he' := integral_map (μ := inter F κ β B) hm.aemeasurable (f := fun y => |F.M.synth y i|^q)
    hfm.aestronglyMeasurable
  exact (he'.symm.trans he).le.trans (b₂.trans ((le_max_left _ _).trans (le_max_right _ _)))

theorem path_continuous (h0 : ∀ x, B.W 0 x = 0) (t : ℝ) (i : Fin k) :
    Tendsto (fun s => ∫ x, (pathX F B s x i - pathX F B t x i)^2 ∂inter F κ β B) (𝓝 t) (𝓝 0) ∧
    Tendsto (fun s => ∫ x, (pathg F κ β B s x i - pathg F κ β B t x i)^2 ∂inter F κ β B) (𝓝 t) (𝓝 0) := by
  have hp := probability (B := B) (well_valid G κ β hκ F.M)
  obtain ⟨m,hm⟩ := path_moments κ β hκ h0 4 i
  exact ⟨mean_square_cont (fun x => (continuous_apply i).comp (X_cont x))
      (fun s => (measurable_pi_apply i).comp (X_meas s)) (fun s => ⟨(hm s).1.1,(hm s).2.1⟩) t,
    mean_square_cont (fun x => g_cont κ β hκ x i) (fun s => g_meas κ β hκ s i)
      (fun s => ⟨(hm s).1.2,(hm s).2.2.1⟩) t⟩

omit [IsProbabilityMeasure μ] hκ in
lemma linear_modes (M : Modes' k) (b y : Fin k → ℝ) :
    (∑ i, b i * M.synth y i) = ∑ l, (∑ i, b i * M.b l i) * y l := by
  simp_rw [synth_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [IsProbabilityMeasure μ] hκ in
lemma square_modes (M : Modes' k) (b d : Fin k → ℝ) :
    (∑ l, (∑ i, b i * M.b l i)^2 * d l) = ∑ i, ∑ j, b i * b j * ∑ l, d l * M.b l i * M.b l j := by
  simp_rw [sq,Finset.sum_mul_sum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma pull_exp {P : Measure Ω} {U : Ω → Fin k → ℝ} (hU : Measurable U) {d : Fin k → ℝ}
    (hd : ∀ l, 0 ≤ d l) (hl : P.map U = independentNormal d) (M : Modes' k) (b : Fin k → ℝ) :
    Integrable (fun x => Real.exp (∑ i, b i * M.synth (U x) i)) P ∧
      (∫ x, Real.exp (∑ i, b i * M.synth (U x) i) ∂P) =
        Real.exp ((∑ i, ∑ j, b i * b j * ∑ l, d l * M.b l i * M.b l j)/2) := by
  let a : Fin k → ℝ := fun l => ∑ i, b i * M.b l i
  obtain ⟨h₁,h₂⟩ := normal_exp d a
  have hc : Continuous (fun y : Fin k → ℝ => Real.exp (∑ l, a l * y l)) := by fun_prop
  simp_rw [linear_modes]
  rw [← hl] at h₁ h₂
  refine ⟨(integrable_map_measure hc.aestronglyMeasurable hU.aemeasurable).mp h₁,?_⟩
  refine (integral_map (f := fun y : Fin k → ℝ => Real.exp (∑ l, a l * y l)) hU.aemeasurable
    hc.aestronglyMeasurable).symm.trans (h₂.trans ?_)
  simp_rw [Real.coe_toNNReal _ (hd _)]
  rw [← square_modes]

theorem path_gaussian (h0 : ∀ x, B.W 0 x = 0) (hC : ∀ i j, G.C i j = freeResolvent T 1 i j)
    {t : ℝ} (ht : 1 ≤ t) (b : Fin k → ℝ) :
    Integrable (fun x => Real.exp (∑ i, b i * pathY F κ β B t x i)) (inter F κ β B) ∧
      (∫ x, Real.exp (∑ i, b i * pathY F κ β B t x i) ∂inter F κ β B) =
      Real.exp ((∑ i, ∑ j, b i * b j * (G.C i j - freeResolvent T t i j)) / 2) := by
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  have hW := well_valid G κ β hκ F.M
  have hl := inn_law (B := B) hW h0 hs
  rw [diagonal_law (B.coord_normal hs) (B.mean hs) (fun i => F.M.r 0 i - F.M.r (t-1) i)
    (B.second hs le_rfl)] at hl
  obtain ⟨h₁,h₂⟩ := pull_exp κ hκ (inn_measurable (B := B) hW hs)
    (fun l => sub_nonneg.mpr (rate_le F.M hs l)) hl F.M b
  refine ⟨h₁,h₂.trans ?_⟩
  have he (i j : Fin k) : (∑ l, (F.M.r 0 l - F.M.r (t-1) l) * F.M.b l i * F.M.b l j) =
      G.C i j - freeResolvent T t i j := by
    have k₀ := F.kernel 0 le_rfl i j
    have k₁ := F.kernel (t-1) hs i j
    rw [add_zero,← hC] at k₀
    rw [add_sub_cancel] at k₁
    rw [← k₀,← k₁]
    unfold Modes.kernel
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]

theorem path_observe {t : ℝ} (ht : 1 ≤ t) :
    ∃ N : Ω → Fin k → ℝ, Measurable N ∧ IndepFun B.Φ N (inter F κ β B) ∧
      (∀ b : Fin k → ℝ, Integrable (fun x => Real.exp (∑ i, b i * N x i)) (inter F κ β B) ∧
        ∫ x, Real.exp (∑ i, b i * N x i) ∂inter F κ β B = Real.exp (∑ i, (t-1) * b i^2 / G.w i / 2)) ∧
      ∀ x i, pathX F B t x i = ∑ j, G.w j * freeResolvent T t i j * ((t-1)*B.Φ x j + N x j) := by
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  have hW := well_valid G κ β hκ F.M
  have hp : IsProbabilityMeasure (tilt μ (FlowPath.ratio B (well G κ β F.M) ∘ B.Y)) := probability hW
  obtain ⟨hl,hi⟩ := weighted_independent (w := FlowPath.ratio B (well G κ β F.M)) B.my (B.mw (t-1))
    (ratio_meas hW) (by
      have h := B.indep.comp measurable_id (measurable_pi_apply (t-1))
      simpa only [Function.comp_def,id_eq,Input.brown,max_eq_right hs] using h)
  have hlaw : μ.map (B.W (t-1)) = independentNormal (fun _ => t-1) :=
    diagonal_law (B.joint hs).snd (B.meanW _ hs) _ (B.ww _ hs _ le_rfl)
  rw [hlaw] at hl
  have hsm := F.M.synth.continuous.measurable
  refine ⟨fun x => F.M.synth (B.W (t-1) x),hsm.comp (B.mw _),hi.comp hsm hsm,fun b => ?_,fun x i => ?_⟩
  · obtain ⟨h₁,h₂⟩ := pull_exp (P := inter F κ β B) κ hκ (B.mw (t-1)) (fun _ => hs) hl F.M b
    refine ⟨h₁,h₂.trans ?_⟩
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc (j) : (∑ l, (t-1) * F.M.b l i * F.M.b l j) = (t-1) * if i = j then (G.w i)⁻¹ else 0 := by
      have h' : (∑ l, F.M.b l i * F.M.b l j) = if i = j then (G.w i)⁻¹ else 0 := by
        rw [F.complete]
        split_ifs <;> rfl
      rw [← h',Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hc]
    simp
    ring
  · have h := F.M.observation F.ortho B (t-1) x i
    unfold pathX
    rw [max_eq_right hs]
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    have hk := F.kernel (t-1) hs i j
    rw [add_sub_cancel] at hk
    rw [hk]
    rfl

end Ordered.Profile.Built.FlowSite
end
