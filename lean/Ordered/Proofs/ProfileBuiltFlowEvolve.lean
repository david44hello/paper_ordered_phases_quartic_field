-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowBase

/-! The Itô formula in expectation on every past event. Given the terminal
field and the noise up to time t, the observation is Gaussian. So expectations
of polynomials are polynomials in deterministic parameters. No stochastic
integral is used. A further deterministic parameter θ is allowed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.Profile.Built.FlowPath
open ScaleEvolution

section Algebra
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

lemma line (f : E → ℝ) (hf : Differentiable ℝ f) (x v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (D v f x) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • v) := by
    rw [zero_smul,add_zero]; exact (hf x).hasFDerivAt
  exact hf'.comp_hasDerivAt 0 h

/-- Compare directional derivatives along an affine map. -/
lemma D_affine {f : E → ℝ} {g : F → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    {x v : E} {y w : F} (h : ∀ t : ℝ, f (x + t • v) = g (y + t • w)) : D v f x = D w g y := by
  have h₁ := line f hf x v
  simp_rw [h] at h₁
  exact h₁.unique (line g hg y w)

lemma D_sum {J : Type} [Fintype J] (f : E → ℝ) (x : E) (c : J → ℝ) (v : J → E) :
    D (∑ j, c j • v j) f x = ∑ j, c j * D (v j) f x := by
  simp [D,map_sum]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma test_of {f : E → ℝ} (l : E →L[ℝ] ℝ) (h : ∀ x, l x = f x) : Test f := by
  have : f = fun x => l x := funext fun x => (h x).symm
  rw [this]
  exact Test.linear l

lemma slice {f : E × F → ℝ} (hf : Test f) (x : E) : Test (fun y => f (x,y)) := by
  induction hf with
  | const c => exact Test.const c
  | linear l =>
    have he : (fun y => l (x,y)) = fun y => l (x,0) + (l.comp (ContinuousLinearMap.inr ℝ E F)) y := by
      funext y
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,← map_add]
      simp
    rw [he]
    exact (Test.const _).add (Test.linear _)
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

end Algebra

variable {I : Type} [Fintype I] {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

abbrev State (I Θ : Type) := (I → ℝ) × (I → ℝ) × Θ
abbrev Par (I Θ : Type) := (I → ℝ) × (I → ℝ) × (I → ℝ) × Θ
abbrev Var (I : Type) := ((I → ℝ) × (I → ℝ)) × (I → ℝ)

def comb (p : Par I Θ) (z : Var I) : State I Θ :=
  (z.1.1,fun k => p.1 k * z.1.1 k + p.2.1 k * z.1.2 k + p.2.2.1 k * z.2 k,p.2.2.2)

def axis (k : I) : State I Θ := (0,e k,0)

lemma split_state (x : State I Θ) :
    x = (x.1,0,0) + ((∑ k, x.2.1 k • axis (Θ := Θ) k) + (0,0,x.2.2)) := by
  obtain ⟨a,b,c⟩ := x
  have h : (∑ k, b k • axis (Θ := Θ) k) = (0,b,0) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [axis,Prod.fst_sum]
    · funext i
      simp [axis,Prod.fst_sum,Prod.snd_sum,e,Pi.single_apply]
    · simp [axis,Prod.snd_sum]
  rw [h]
  simp

lemma comb_split {f : State I Θ → ℝ} (hf : Test f) : Split (fun p z => f (comb p z)) := by
  induction hf with
  | const c => simpa using (Split.pure (E := Par I Θ) (Z := Var I) (Test.const c) (Test.const 1))
  | linear l =>
    have he : (fun (p : Par I Θ) (z : Var I) => l (comb p z)) = fun p z =>
        l (z.1.1,0,0) + ((∑ k, (p.1 k * z.1.1 k + p.2.1 k * z.1.2 k + p.2.2.1 k * z.2 k) *
          l (axis k)) + l (0,0,p.2.2.2)) := by
      funext p z
      conv_lhs => rw [split_state (comb p z)]
      simp only [map_add,map_sum,map_smul,smul_eq_mul,comb]
    rw [he]
    let c := fun k => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k
    have h₁ : Split (fun (_ : Par I Θ) (z : Var I) => l (z.1.1,0,0)) := by
      have h := Split.pure (E := Par I Θ) (Test.const 1) (test_of (f := fun z : Var I => l (z.1.1,0,0))
        (l.comp ((ContinuousLinearMap.inl ℝ (I → ℝ) ((I → ℝ) × Θ)).comp
          ((ContinuousLinearMap.fst ℝ (I → ℝ) (I → ℝ)).comp
            (ContinuousLinearMap.fst ℝ ((I → ℝ) × (I → ℝ)) (I → ℝ))))) (fun _ => rfl))
      simp only [one_mul] at h
      exact h
    have h₃ : Split (fun (p : Par I Θ) (_ : Var I) => l (0,0,p.2.2.2)) := by
      have h := Split.pure (Z := Var I) (test_of (f := fun p : Par I Θ => l (0,0,p.2.2.2))
        (l.comp ((ContinuousLinearMap.inr ℝ (I → ℝ) ((I → ℝ) × Θ)).comp
          ((ContinuousLinearMap.inr ℝ (I → ℝ) Θ).comp
            ((ContinuousLinearMap.snd ℝ (I → ℝ) Θ).comp
              ((ContinuousLinearMap.snd ℝ (I → ℝ) ((I → ℝ) × Θ)).comp
                (ContinuousLinearMap.snd ℝ (I → ℝ) ((I → ℝ) × (I → ℝ) × Θ))))))) (fun _ => rfl))
                  (Test.const 1)
      simp only [mul_one] at h
      exact h
    refine h₁.add ((Split.sum fun k => ?_).add h₃)
    have a₁ : Test (fun p : Par I Θ => p.1 k) := test_of ((c k).comp (ContinuousLinearMap.fst ℝ _ _)) (fun _ => rfl)
    have a₂ : Test (fun p : Par I Θ => p.2.1 k) := test_of ((c k).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) (fun _ => rfl)
    have a₃ : Test (fun p : Par I Θ => p.2.2.1 k) := test_of ((c k).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _)))) (fun _ => rfl)
    have b₁ : Test (fun z : Var I => z.1.1 k) := test_of ((c k).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) (fun _ => rfl)
    have b₂ : Test (fun z : Var I => z.1.2 k) := test_of ((c k).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) (fun _ => rfl)
    have b₃ : Test (fun z : Var I => z.2 k) := test_of ((c k).comp (ContinuousLinearMap.snd ℝ _ _)) (fun _ => rfl)
    exact (((Split.pure a₁ b₁).add (Split.pure a₂ b₂)).add (Split.pure a₃ b₃)).mul
      (by simpa using (Split.pure (Test.const (l (axis k))) (Test.const 1)))
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

lemma comb_line (p v : Par I Θ) (z : Var I) (t : ℝ) :
    comb (p + t • v) z = comb p z + t • ((0 : I → ℝ),(comb v z).2.1,v.2.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [comb]
  · funext k
    simp only [comb,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    ring
  · simp [comb]

lemma comb_D {f : State I Θ → ℝ} (hf : Test f) (p v : Par I Θ) (z : Var I) :
    D v (fun p => f (comb p z)) p =
      (∑ k, (comb v z).2.1 k * D (axis k) f (comb p z)) + D (0,0,v.2.2.2) f (comb p z) := by
  rw [D_affine (((comb_split hf).left z).diff) hf.diff (y := comb p z)
    (w := ((0 : I → ℝ),(comb v z).2.1,v.2.2.2)) (fun t => by rw [comb_line])]
  conv_lhs => rw [split_state ((0 : I → ℝ),(comb v z).2.1,v.2.2.2)]
  rw [← D_sum]
  unfold D
  rw [← map_add]
  congr 1
  simp

/-- Integration by parts in the future noise. -/
lemma parts {ν₀ : Measure ((I → ℝ) × (I → ℝ))} [IsFiniteMeasure ν₀]
    (hm : ∀ g : Var I → ℝ, Test g → Integrable g (ν₀.prod (white I)))
    {f : State I Θ → ℝ} (hf : Test f) (p : Par I Θ) (k : I) :
    (∫ z, z.2 k * f (comb p z) ∂ν₀.prod (white I)) =
      p.2.2.1 k * ∫ z, D (axis k) f (comb p z) ∂ν₀.prod (white I) := by
  have hg : Test (fun z => f (comb p z)) := (comb_split hf).right p
  have hz : Test (fun z : Var I => z.2 k) := test_of ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)) (fun _ => rfl)
  have hd : Test (fun z => D (axis k) f (comb p z)) := (comb_split (hf.dir _)).right p
  rw [integral_prod _ (hm _ (hz.mul hg)),integral_prod _ (hm _ hd),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [(white_standard I).parts k _ (slice hg x),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [D_affine (slice hg x).diff hf.diff (y := comb p (x,y))
    (w := (0,p.2.2.1 k • e k,0)) (fun t => ?_)]
  · have : ((0 : I → ℝ),p.2.2.1 k • e k,(0:Θ)) = p.2.2.1 k • axis k := by simp [axis]
    rw [this]
    simp [D]
  · congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [comb]
    · funext i
      simp only [comb,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul,e,Pi.single_apply]
      split_ifs with h
      · subst h; ring
      · ring
    · simp [comb]

/-- Drift towards the terminal field, half the covariance Laplacian and the
motion of the deterministic parameter. -/
def gen (M : Modes (I → ℝ) I) (f : State I Θ → ℝ) (s : ℝ) (v : Θ) (x : State I Θ) :=
  (∑ k, M.r s k * (x.1 k - x.2.1 k) * D (axis k) f x) +
    (∑ k, M.r s k ^ 2 * D (axis k) (D (axis k) f) x) / 2 + D (0,0,v) f x

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {M : Modes (I → ℝ) I} {B : Input M μ} {V : (I → ℝ) → ℝ}

def par (M : Modes (I → ℝ) I) (θ : ℝ → Θ) (t s : ℝ) : Par I Θ :=
  (fun k => s * M.r s k,M.r s,fun k => M.r s k * Real.sqrt (s-t),θ s)

def parD (M : Modes (I → ℝ) I) (v : Θ) (t s : ℝ) : Par I Θ :=
  (fun k => M.r s k - s * M.r s k ^ 2,fun k => -M.r s k ^ 2,
    fun k => -M.r s k ^ 2 * Real.sqrt (s-t) + M.r s k * (1 / (2 * Real.sqrt (s-t))),v)

lemma par_deriv {θ : ℝ → Θ} {v : Θ} {t s : ℝ} (ht : 0 ≤ t) (hs : t < s) (hθ : HasDerivAt θ v s) :
    HasDerivAt (par M θ t) (parD M v t s) s := by
  have hr := fun k => M.r_deriv (ht.trans hs.le) k
  refine HasDerivAt.prodMk (hasDerivAt_pi.mpr fun k => ?_) (HasDerivAt.prodMk
    (hasDerivAt_pi.mpr fun k => ?_) (HasDerivAt.prodMk (hasDerivAt_pi.mpr fun k => ?_) hθ))
  · convert (hasDerivAt_id' s).mul (hr k) using 1
    ring
  · exact hr k
  · convert (hr k).mul (((hasDerivAt_id' s).sub_const t).sqrt (sub_pos.mpr hs).ne') using 1

lemma par_cont {θ : ℝ → Θ} {t : ℝ} (ht : 0 ≤ t) (hθ : ContinuousOn θ (Ici t)) :
    ContinuousOn (par M θ t) (Ici t) := by
  have hr : ContinuousOn (M.r) (Ici t) := continuousOn_pi.mpr fun k s hs =>
    (M.r_deriv (ht.trans hs) k).continuousAt.continuousWithinAt
  have hk := continuousOn_pi.mp hr
  refine ContinuousOn.prodMk (continuousOn_pi.mpr fun k => continuousOn_id.mul (hk k))
    (hr.prodMk (ContinuousOn.prodMk (continuousOn_pi.mpr fun k => (hk k).mul ?_) hθ))
  exact (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn

lemma par_limit {θ : ℝ → Θ} {v : Θ} {t : ℝ} (ht : 0 ≤ t) (hθ : Tendsto θ atTop (𝓝 v)) :
    Tendsto (par M θ t) atTop (𝓝 (fun _ => 1,0,0,v)) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hr (k) : Tendsto (fun s => M.r s k) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := M.mass k)).add_atTop tendsto_id).inv_tendsto_atTop
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun k => ?_) (Tendsto.prodMk_nhds
    (tendsto_pi_nhds.mpr hr) (Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun k => ?_) hθ))
  · have h : Tendsto (fun s : ℝ => 1 - M.mass k * M.r s k) atTop (𝓝 1) := by
      simpa using ((hr k).const_mul (M.mass k)).const_sub 1
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    have := M.pos k
    unfold Modes.r
    field_simp
    ring
  · have hq : Tendsto (fun s : ℝ => (Real.sqrt s)⁻¹) atTop (𝓝 0) :=
      Real.tendsto_sqrt_atTop.inv_tendsto_atTop
    refine squeeze_zero' ?_ ?_ hq
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
      exact mul_nonneg (M.r_pos hs.le k).le (Real.sqrt_nonneg _)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
      calc M.r s k * Real.sqrt (s-t) ≤ s⁻¹ * Real.sqrt s :=
            mul_le_mul (M.r_le hs k) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
              (inv_pos.mpr hs).le
        _ = (Real.sqrt s)⁻¹ := by
            have h := Real.sqrt_pos.mpr hs
            nth_rw 1 [← Real.mul_self_sqrt hs.le]
            field_simp

variable (hV : Well V)
include hV

/-- The base measure of a past event. -/
abbrev base (B : Input M μ) (V : (I → ℝ) → ℝ) (t : ℝ) (A : Set Ω) : Measure (Var I) :=
  (((law B V).restrict A).map (fun x => (B.Y x,B.W t x))).prod (white I)

omit hV in
lemma triple_free {t : ℝ} (ht : 0 ≤ t) {g : Var I → ℝ} (hg : Test g) :
    Integrable (fun x => g ((B.Y x,B.W t x),jump B t (t+1) x)) μ := by
  let time : Bool → ℝ := fun b => if b then t+1 else t
  have hj := B.normal Bool time (fun b => by cases b <;> simp [time] <;> linarith)
  let P₁ := ContinuousLinearMap.fst ℝ (I → ℝ) (Bool → I → ℝ)
  let P₂ := fun b => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => I → ℝ) b).comp
    (ContinuousLinearMap.snd ℝ (I → ℝ) (Bool → I → ℝ))
  have hG := hj.map_fun ((P₁.prod (P₂ false)).prod ((Real.sqrt (t+1-t))⁻¹ • (P₂ true - P₂ false)))
  have := hG.isGaussian_map
  have h := hg.integrable (μ.map (fun x => ((P₁.prod (P₂ false)).prod
    ((Real.sqrt (t+1-t))⁻¹ • (P₂ true - P₂ false))) (B.Y x,fun j => B.W (time j) x)))
  exact (integrable_map_measure h.aestronglyMeasurable hG.aemeasurable).mp h

lemma base_moments {t : ℝ} (ht : 0 ≤ t) {A : Set Ω} (hA : MeasurableSet[full B t] A)
    {g : Var I → ℝ} (hg : Test g) : Integrable g (base B V t A) := by
  unfold base
  rw [← triple hV ht (lt_add_one t) hA]
  have hm : Measurable (fun x => ((B.Y x,B.W t x),jump B t (t+1) x)) :=
    (B.my.prodMk (B.mw t)).prodMk (jump_meas B t _)
  exact (integrable_map_measure hg.smooth.continuous.aestronglyMeasurable hm.aemeasurable).mpr
    (int_of_free hV (triple_free ht hg)).restrict

theorem represent {θ : ℝ → Θ} {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) {A : Set Ω}
    (hA : MeasurableSet[full B t] A) {f : State I Θ → ℝ} (hf : Test f) :
    IntegrableOn (fun x => f (B.Y x,B.coord s x,θ s)) A (law B V) ∧
    (∫ x in A, f (B.Y x,B.coord s x,θ s) ∂law B V) =
      Split.mean (base B V t A) (fun p z => f (comb p z)) (par M θ t s) := by
  have hg : Test (fun z => f (comb (par M θ t s) z)) := (comb_split hf).right _
  have key (u : ℝ) (hu : t < u) (he : ∀ x, comb (par M θ t s) ((B.Y x,B.W t x),jump B t u x) =
      (B.Y x,B.coord s x,θ s)) : IntegrableOn (fun x => f (B.Y x,B.coord s x,θ s)) A (law B V) ∧
      (∫ x in A, f (B.Y x,B.coord s x,θ s) ∂law B V) =
      Split.mean (base B V t A) (fun p z => f (comb p z)) (par M θ t s) := by
    have hm : Measurable (fun x => ((B.Y x,B.W t x),jump B t u x)) :=
      (B.my.prodMk (B.mw t)).prodMk (jump_meas B t _)
    have hi := base_moments hV ht hA hg
    unfold Split.mean base at *
    rw [← triple hV ht hu hA] at hi ⊢
    rw [integral_map hm.aemeasurable hg.smooth.continuous.aestronglyMeasurable]
    have hj := (integrable_map_measure hg.smooth.continuous.aestronglyMeasurable
      hm.aemeasurable).mp hi
    simp only [Function.comp_def,he] at hj ⊢
    exact ⟨hj,trivial⟩
  rcases hs.eq_or_lt with rfl | hs
  · refine key (t+1) (lt_add_one t) fun x => Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
    simp only [comb,par,sub_self,Real.sqrt_zero,mul_zero,zero_mul,add_zero,Input.coord,Modes.observe]
    ring
  · refine key s hs fun x => Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
    have hq : Real.sqrt (s-t) * (Real.sqrt (s-t))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr hs)).ne'
    simp only [comb,par,jump,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Input.coord,Modes.observe]
    linear_combination (M.r s k * (B.W s x k - B.W t x k)) * hq

theorem evolve_cont {θ : ℝ → Θ} {t : ℝ} (ht : 0 ≤ t) {A : Set Ω}
    (hA : MeasurableSet[full B t] A) {f : State I Θ → ℝ} (hf : Test f)
    (hθ : ContinuousOn θ (Ici t)) :
    ContinuousOn (fun s => ∫ x in A, f (B.Y x,B.coord s x,θ s) ∂law B V) (Ici t) := by
  have h := ((comb_split hf).integrate (μ := base B V t A) (fun g hg => base_moments hV ht hA hg)).1
  exact (h.smooth.continuous.comp_continuousOn (par_cont (M := M) ht hθ)).congr
    fun s hs => (represent hV ht hs hA hf).2

theorem evolve_limit {θ : ℝ → Θ} {v : Θ} {t : ℝ} (ht : 0 ≤ t) {A : Set Ω}
    (hA : MeasurableSet[full B t] A) {f : State I Θ → ℝ} (hf : Test f)
    (hθ : Tendsto θ atTop (𝓝 v)) :
    Tendsto (fun s => ∫ x in A, f (B.Y x,B.coord s x,θ s) ∂law B V) atTop
      (𝓝 (∫ x in A, f (B.Y x,B.Y x,v) ∂law B V)) := by
  have h := ((comb_split hf).integrate (μ := base B V t A) (fun g hg => base_moments hV ht hA hg)).1
  have hl := (h.smooth.continuous.tendsto _).comp (par_limit (M := M) ht hθ)
  have he : Split.mean (base B V t A) (fun p z => f (comb p z)) (fun _ => 1,0,0,v) =
      ∫ x in A, f (B.Y x,B.Y x,v) ∂law B V := by
    have hg : Test (fun z => f (comb ((fun _ => 1,0,0,v) : Par I Θ) z)) := (comb_split hf).right _
    have hm : Measurable (fun x => ((B.Y x,B.W t x),jump B t (t+1) x)) :=
      (B.my.prodMk (B.mw t)).prodMk (jump_meas B t _)
    unfold Split.mean base
    rw [← triple hV ht (lt_add_one t) hA,
      integral_map hm.aemeasurable hg.smooth.continuous.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [comb]
  rw [he] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  exact (represent hV ht hs hA hf).2.symm

/-- The derivative at later times, on every event of the full past. -/
theorem evolve_deriv {θ : ℝ → Θ} {v : Θ} {t s : ℝ} (ht : 0 ≤ t) (hs : t < s) {A : Set Ω}
    (hA : MeasurableSet[full B t] A) {f : State I Θ → ℝ} (hf : Test f) (hθ : HasDerivAt θ v s) :
    HasDerivAt (fun s => ∫ x in A, f (B.Y x,B.coord s x,θ s) ∂law B V)
      (∫ x in A, gen M f s v (B.Y x,B.coord s x,θ s) ∂law B V) s := by
  have hp := probability (B := B) hV
  let ν := base B V t A
  have hm (g : Var I → ℝ) (hg : Test g) : Integrable g ν := base_moments hV ht hA hg
  obtain ⟨hT,hD⟩ := (comb_split hf).integrate (μ := ν) hm
  have hd := (hT.diff (par M θ t s)).hasFDerivAt.comp_hasDerivAt s (par_deriv (M := M) ht hs hθ)
  have hd' : HasDerivAt (fun s => ∫ x in A, f (B.Y x,B.coord s x,θ s) ∂law B V)
      (D (parD M v t s) (Split.mean ν (fun p z => f (comb p z))) (par M θ t s)) s := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact (represent hV ht hu.le hA hf).2
  convert hd' using 1
  rw [(hD _ _).2]
  let p := par M θ t s
  have hx (k : I) : Test (fun z : State I Θ => z.1 k) := test_of ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k).comp (ContinuousLinearMap.fst ℝ _ _)) (fun _ => rfl)
  have hy (k : I) : Test (fun z : State I Θ => z.2.1 k) := test_of ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) (fun _ => rfl)
  have hG : Test (gen M f s v) := by
    refine ((Test.sum fun k => ((Test.const (M.r s k)).mul ((hx k).sub (hy k))).mul
      (hf.dir (axis k))).add ?_).add (hf.dir _)
    simpa only [div_eq_mul_inv] using (Test.sum fun k => (Test.const (M.r s k ^ 2)).mul
      ((hf.dir (axis k)).dir (axis k))).mul (Test.const (2:ℝ)⁻¹)
  rw [(represent hV ht hs.le hA hG).2]
  unfold Split.mean
  have hz (k : I) : Test (fun z : Var I => z.2 k) := test_of ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)) (fun _ => rfl)
  have hpq : 0 < Real.sqrt (s-t) := Real.sqrt_pos.mpr (sub_pos.mpr hs)
  let q := fun k => M.r s k * (1 / (2 * Real.sqrt (s-t)))
  have he (z : Var I) : gen M f s v (comb p z) =
      D (parD M v t s) (fun p => f (comb p z)) p +
        ∑ k, (M.r s k ^ 2 / 2 * D (axis k) (D (axis k) f) (comb p z) -
          q k * (z.2 k * D (axis k) f (comb p z))) := by
    rw [comb_D hf]
    unfold gen
    rw [Finset.sum_sub_distrib,Finset.sum_div]
    have h₁ : (∑ k, M.r s k * ((comb p z).1 k - (comb p z).2.1 k) * D (axis k) f (comb p z)) =
        (∑ k, (comb (parD M v t s) z).2.1 k * D (axis k) f (comb p z)) -
          ∑ k, q k * (z.2 k * D (axis k) f (comb p z)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [comb,parD,p,par,q]
      ring
    have h₂ : (∑ k, M.r s k ^ 2 * D (axis k) (D (axis k) f) (comb p z) / 2) =
        ∑ k, M.r s k ^ 2 / 2 * D (axis k) (D (axis k) f) (comb p z) :=
      Finset.sum_congr rfl fun _ _ => by ring
    have h₃ : (parD M v t s).2.2.2 = v := rfl
    rw [h₁,h₂,h₃]
    ring
  have i₁ (k) (c : ℝ) : Integrable (fun z => c * D (axis k) (D (axis k) f) (comb p z)) ν :=
    (hm _ ((comb_split ((hf.dir _).dir _)).right p)).const_mul _
  have i₂ (k) (c : ℝ) : Integrable (fun z => c * (z.2 k * D (axis k) f (comb p z))) ν :=
    (hm _ ((hz k).mul ((comb_split (hf.dir _)).right p))).const_mul _
  change (∫ z, gen M f s v (comb p z) ∂ν) = _
  simp_rw [he]
  have i₃ (k) (_ : k ∈ Finset.univ) : Integrable (fun z =>
      M.r s k ^ 2 / 2 * D (axis k) (D (axis k) f) (comb p z) -
        q k * (z.2 k * D (axis k) f (comb p z))) ν := (i₁ k _).sub (i₂ k _)
  rw [integral_add (hD _ _).1 (integrable_finsetSum _ i₃),integral_finsetSum _ i₃]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun k _ => ?_)
  rw [integral_sub (i₁ k _) (i₂ k _),integral_const_mul,integral_const_mul,
    parts hm (hf.dir (axis k)) p k]
  have : p.2.2.1 k = M.r s k * Real.sqrt (s-t) := rfl
  rw [this]
  unfold q
  field_simp
  ring

end Ordered.Profile.Built.FlowPath
end
