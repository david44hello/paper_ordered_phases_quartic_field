-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopGlueScalar
public import Ordered.Proofs.RingLoopGlueLaw
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! Section 22, sewing. A free Gaussian family on [0,2h] is an affine
function of its values at 0 and h plus a bridge independent of them. On the
loop the outward and the reversed return bridge are independent, and both
have the law of the bridge on the line. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace Ordered.RingLoop.Cut

variable {Ω Λ ι : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {P : Measure Ω} {Q : Measure Λ} {h : ℝ} {w : ℕ → ℝ}
  {G : ℝ → ℕ → Ω → ℝ} {X : ℝ → ℕ → Λ → ℝ} {c : ℕ → ℝ → ℝ}

/-- Independent standardized channels on the times [0,2h], with covariance
c at distance u. -/
structure Free (P : Measure Ω) (h : ℝ) (G : ℝ → ℕ → Ω → ℝ) (c : ℕ → ℝ → ℝ) : Prop where
  pos : 0 < h
  meas : ∀ t i, Measurable (G t i)
  gaussian : IsGaussianProcess (fun p : Icc (0:ℝ) (2*h) × ℕ => G p.1 p.2) P
  mean : ∀ t ∈ Icc (0:ℝ) (2*h), ∀ i, (∫ ω, G t i ω ∂P) = 0
  cov : ∀ t ∈ Icc (0:ℝ) (2*h), ∀ s ∈ Icc (0:ℝ) (2*h), ∀ i j,
    cov[G t i,G s j; P] = if i = j then c i |t-s| else 0

/-- Both covariances are combinations of their values at the two ends. -/
def Regress (w : ℕ → ℝ) (h : ℝ) (c : ℕ → ℝ → ℝ) : Prop := ∀ i t,
  c i t = left (w i) h t * c i 0 + right (w i) h t * c i h ∧
  c i (h-t) = left (w i) h t * c i h + right (w i) h t * c i 0

/-- The nominal time τ on [0,h] is read at the actual time θ. -/
def Reads (h : ℝ) (c : ℕ → ℝ → ℝ) (σ : ι → ℕ) (τ θ : ι → ℝ) : Prop := ∀ p,
  θ p ∈ Icc (0:ℝ) (2*h) ∧ c (σ p) |θ p - 0| = c (σ p) (τ p) ∧
    c (σ p) |θ p - h| = c (σ p) (h - τ p)

def ends (G : ℝ → ℕ → Ω → ℝ) (h : ℝ) : ℕ ⊕ ℕ → Ω → ℝ := Sum.elim (G 0) (G h)

def bridge (G : ℝ → ℕ → Ω → ℝ) (w : ℕ → ℝ) (h : ℝ) (σ : ι → ℕ) (τ θ : ι → ℝ) (p : ι) : Ω → ℝ :=
  fun ω => G (θ p) (σ p) ω - left (w (σ p)) h (τ p) * G 0 (σ p) ω -
    right (w (σ p)) h (τ p) * G h (σ p) ω

namespace Free
variable (F : Free P h G c)
include F

theorem zero_mem : (0:ℝ) ∈ Icc (0:ℝ) (2*h) := ⟨le_rfl,by linarith [F.pos]⟩
theorem half_mem : h ∈ Icc (0:ℝ) (2*h) := ⟨F.pos.le,by linarith [F.pos]⟩

theorem square {t : ℝ} (ht : t ∈ Icc (0:ℝ) (2*h)) (i : ℕ) : MemLp (G t i) 2 P :=
  (F.gaussian.hasGaussianLaw_eval (⟨t,ht⟩,i)).memLp_two

theorem linear {S : Type} {Y : S → Ω → ℝ}
    (hY : ∀ s, ∃ (i : ℕ) (t x y z : ℝ), t ∈ Icc (0:ℝ) (2*h) ∧
      ∀ ω, Y s ω = x * G t i ω + y * G 0 i ω + z * G h i ω) :
    IsGaussianProcess Y P := by
  apply combine F.gaussian
  intro s
  obtain ⟨i,t,x,y,z,ht,he⟩ := hY s
  exact ⟨(⟨t,ht⟩,i),(⟨0,F.zero_mem⟩,i),(⟨h,F.half_mem⟩,i),x,y,z,he⟩

theorem ends_form (s : ℕ ⊕ ℕ) : ∃ (i : ℕ) (t x y z : ℝ), t ∈ Icc (0:ℝ) (2*h) ∧
    ∀ ω, ends G h s ω = x * G t i ω + y * G 0 i ω + z * G h i ω := by
  rcases s with i|i
  · exact ⟨i,0,1,0,0,F.zero_mem,fun ω => by simp [ends]⟩
  · exact ⟨i,h,1,0,0,F.half_mem,fun ω => by simp [ends]⟩

theorem ends_meas (s : ℕ ⊕ ℕ) : Measurable (ends G h s) := by
  rcases s with i|i <;> exact F.meas _ _

variable {σ : ι → ℕ} {τ θ θ' : ι → ℝ}

theorem bridge_meas (p : ι) : Measurable (bridge G w h σ τ θ p) :=
  ((F.meas _ _).sub ((F.meas _ _).const_mul _)).sub ((F.meas _ _).const_mul _)

theorem bridge_form (H : Reads h c σ τ θ) (p : ι) :
    ∃ (i : ℕ) (t x y z : ℝ), t ∈ Icc (0:ℝ) (2*h) ∧
      ∀ ω, bridge G w h σ τ θ p ω = x * G t i ω + y * G 0 i ω + z * G h i ω :=
  ⟨σ p,θ p,1,-left (w (σ p)) h (τ p),-right (w (σ p)) h (τ p),(H p).1,
    fun ω => by unfold bridge; ring1⟩

theorem bridge_square (H : Reads h c σ τ θ) (p : ι) : MemLp (bridge G w h σ τ θ p) 2 P :=
  ((F.square (H p).1 _).sub ((F.square F.zero_mem _).const_mul _)).sub
    ((F.square F.half_mem _).const_mul _)

theorem bridge_mean (H : Reads h c σ τ θ) (p : ι) :
    (∫ ω, bridge G w h σ τ θ p ω ∂P) = 0 := by
  have := F.gaussian.isProbabilityMeasure
  have hi {t : ℝ} (ht : t ∈ Icc (0:ℝ) (2*h)) (i : ℕ) : Integrable (G t i) P :=
    (F.square ht i).integrable (by norm_num)
  have h₁ : Integrable (fun ω => G (θ p) (σ p) ω - left (w (σ p)) h (τ p) * G 0 (σ p) ω) P :=
    (hi (H p).1 _).sub ((hi F.zero_mem _).const_mul _)
  unfold bridge
  rw [integral_sub h₁ ((hi F.half_mem _).const_mul _),
    integral_sub (hi (H p).1 _) ((hi F.zero_mem _).const_mul _),
    integral_const_mul,integral_const_mul,F.mean _ (H p).1,F.mean _ F.zero_mem,
    F.mean _ F.half_mem]
  ring

theorem bridge_left (H : Reads h c σ τ θ) (p : ι) {s : ℝ} (hs : s ∈ Icc (0:ℝ) (2*h)) (j : ℕ) :
    cov[bridge G w h σ τ θ p,G s j; P] = if σ p = j then
      c (σ p) |θ p - s| - left (w (σ p)) h (τ p) * c (σ p) |0-s| -
        right (w (σ p)) h (τ p) * c (σ p) |h-s| else 0 := by
  have := F.gaussian.isProbabilityMeasure
  have h₁ := F.square (H p).1 (σ p)
  have h₂ := (F.square F.zero_mem (σ p)).const_mul (left (w (σ p)) h (τ p))
  have h₃ := (F.square F.half_mem (σ p)).const_mul (right (w (σ p)) h (τ p))
  have h₄ := F.square hs j
  have h₅ : MemLp (fun ω => G (θ p) (σ p) ω - left (w (σ p)) h (τ p) * G 0 (σ p) ω) 2 P :=
    h₁.sub h₂
  unfold bridge
  rw [covariance_fun_sub_left h₅ h₃ h₄,covariance_fun_sub_left h₁ h₂ h₄,
    covariance_const_mul_left,covariance_const_mul_left,F.cov _ (H p).1 _ hs,
    F.cov _ F.zero_mem _ hs,F.cov _ F.half_mem _ hs]
  split_ifs <;> ring

variable (hc : Regress w h c)
include hc

theorem orthogonal (H : Reads h c σ τ θ) (p : ι) (s : ℕ ⊕ ℕ) :
    cov[ends G h s,bridge G w h σ τ θ p; P] = 0 := by
  rw [covariance_comm]
  have hz : |0-h| = h := by rw [zero_sub,abs_neg,abs_of_pos F.pos]
  rcases s with j|j
  · refine (F.bridge_left H p F.zero_mem j).trans ?_
    split_ifs
    · rw [(H p).2.1,sub_self,abs_zero,sub_zero,abs_of_pos F.pos,(hc _ _).1]
      ring
    · rfl
  · refine (F.bridge_left H p F.half_mem j).trans ?_
    split_ifs
    · rw [(H p).2.2,sub_self,abs_zero,hz,(hc _ _).2]
      ring
    · rfl

theorem bridge_cov (H : Reads h c σ τ θ) (H' : Reads h c σ τ θ') (p q : ι) :
    cov[bridge G w h σ τ θ p,bridge G w h σ τ θ' q; P] = if σ p = σ q then
      c (σ p) |θ p - θ' q| - left (w (σ p)) h (τ p) * c (σ p) (τ q) -
        right (w (σ p)) h (τ p) * c (σ p) (h - τ q) else 0 := by
  have := F.gaussian.isProbabilityMeasure
  have h₀ := F.bridge_square (w := w) H p
  have h₁ := F.square (H' q).1 (σ q)
  have h₂ := (F.square F.zero_mem (σ q)).const_mul (left (w (σ q)) h (τ q))
  have h₃ := (F.square F.half_mem (σ q)).const_mul (right (w (σ q)) h (τ q))
  have h₄ : MemLp (fun ω => G (θ' q) (σ q) ω - left (w (σ q)) h (τ q) * G 0 (σ q) ω) 2 P :=
    h₁.sub h₂
  have e₁ : cov[bridge G w h σ τ θ p,G 0 (σ q); P] = 0 := by
    rw [covariance_comm]; exact F.orthogonal hc H p (.inl (σ q))
  have e₂ : cov[bridge G w h σ τ θ p,G h (σ q); P] = 0 := by
    rw [covariance_comm]; exact F.orthogonal hc H p (.inr (σ q))
  conv_lhs => rw [show bridge G w h σ τ θ' q = fun ω => G (θ' q) (σ q) ω -
    left (w (σ q)) h (τ q) * G 0 (σ q) ω - right (w (σ q)) h (τ q) * G h (σ q) ω from rfl]
  rw [covariance_fun_sub_right h₀ h₄ h₃,covariance_fun_sub_right h₀ h₁ h₂,
    covariance_const_mul_right,covariance_const_mul_right,e₁,e₂,
    F.bridge_left H p (H' q).1]
  split_ifs with he
  · rw [abs_sub_comm 0,abs_sub_comm h,he,(H' q).2.1,(H' q).2.2]
    ring
  · ring

theorem split (H : Reads h c σ τ θ) :
    IndepFun (fun ω s => ends G h s ω) (fun ω p => bridge G w h σ τ θ p ω) P := by
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero (X := ends G h)
    (Y := bridge G w h σ τ θ) (F.linear ?_) (fun s => (F.ends_meas s).aemeasurable)
    (fun p => (F.bridge_meas p).aemeasurable) (fun s p => F.orthogonal hc H p s)
  rintro (s|p)
  · exact F.ends_form s
  · exact F.bridge_form H p

theorem split_two (H : Reads h c σ τ θ) (H' : Reads h c σ τ θ') :
    IndepFun (fun ω s => ends G h s ω)
      (fun ω => (fun p => bridge G w h σ τ θ p ω,fun p => bridge G w h σ τ θ' p ω)) P := by
  let Y : ι ⊕ ι → Ω → ℝ := Sum.elim (bridge G w h σ τ θ) (bridge G w h σ τ θ')
  have hi : IndepFun (fun ω s => ends G h s ω) (fun ω p => Y p ω) P := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero (X := ends G h) (Y := Y)
      (F.linear ?_) (fun s => (F.ends_meas s).aemeasurable) ?_ ?_
    · rintro (s|p|p)
      · exact F.ends_form s
      · exact F.bridge_form H p
      · exact F.bridge_form H' p
    · rintro (p|p) <;> exact (F.bridge_meas p).aemeasurable
    · rintro s (p|p)
      · exact F.orthogonal hc H p s
      · exact F.orthogonal hc H' p s
  let r : (ι ⊕ ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun f => (fun p => f (.inl p),fun p => f (.inr p))
  have hr : Measurable r := by unfold r; fun_prop
  exact hi.comp measurable_id hr

/-- Bridges read at two times are independent when their cross covariance vanishes. -/
theorem separate (H : Reads h c σ τ θ) (H' : Reads h c σ τ θ')
    (hz : ∀ p q, σ p = σ q → c (σ p) |θ p - θ' q| = left (w (σ p)) h (τ p) * c (σ p) (τ q) +
      right (w (σ p)) h (τ p) * c (σ p) (h - τ q)) :
    IndepFun (fun ω p => bridge G w h σ τ θ p ω) (fun ω p => bridge G w h σ τ θ' p ω) P := by
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero (X := bridge G w h σ τ θ)
    (Y := bridge G w h σ τ θ') (F.linear ?_) (fun s => (F.bridge_meas s).aemeasurable)
    (fun p => (F.bridge_meas p).aemeasurable) (fun p q => ?_)
  · rintro (p|p)
    · exact F.bridge_form H p
    · exact F.bridge_form H' p
  · rw [F.bridge_cov hc H H']
    split_ifs with he
    · rw [hz p q he]; ring
    · rfl

/-- Equal bridge covariances give equal bridge laws, across two free families. -/
theorem same_bridge {d : ℕ → ℝ → ℝ} (F' : Free Q h X d) (hd : Regress w h d)
    (H : Reads h c σ τ θ) (H' : Reads h d σ τ θ')
    (he : ∀ p q, σ p = σ q → c (σ p) |θ p - θ q| - left (w (σ p)) h (τ p) * c (σ p) (τ q) -
        right (w (σ p)) h (τ p) * c (σ p) (h - τ q) =
      d (σ p) |θ' p - θ' q| - left (w (σ p)) h (τ p) * d (σ p) (τ q) -
        right (w (σ p)) h (τ p) * d (σ p) (h - τ q)) :
    P.map (fun ω p => bridge G w h σ τ θ p ω) = Q.map (fun ω p => bridge X w h σ τ θ' p ω) := by
  refine same_law (fun p => F.bridge_meas p) (fun p => F'.bridge_meas p)
    (F.linear (F.bridge_form H)) (F'.linear (F'.bridge_form H'))
    (F.bridge_mean H) (F'.bridge_mean H') (fun p q => ?_)
  rw [F.bridge_cov hc H H,F'.bridge_cov hd H' H']
  split_ifs with h
  · exact he p q h
  · rfl

end Free

/-! The two covariances of the paper. -/

variable (hw : ∀ i, 0 < w i) {σ : ι → ℕ} {τ : ι → ℝ}
include hw

theorem line_regress (hh : 0 < h) : Regress w h (fun i => line (w i)) :=
  fun i t => ⟨line_left (hw i) hh t,line_right (hw i) hh t⟩

theorem ring_regress (hh : 0 < h) : Regress w h (fun i => ring (w i) h) :=
  fun i t => ⟨ring_left (hw i) hh t,ring_right (hw i) hh t⟩

omit hw in
theorem forward (c : ℕ → ℝ → ℝ) (hτ : ∀ p, τ p ∈ Icc 0 h) : Reads h c σ τ τ := fun p => by
  obtain ⟨h₀,h₁⟩ := hτ p
  refine ⟨⟨h₀,by linarith⟩,?_,?_⟩
  · rw [sub_zero,abs_of_nonneg h₀]
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₁)]

omit hw in
theorem backward (hτ : ∀ p, τ p ∈ Icc 0 h) :
    Reads h (fun i => ring (w i) h) σ τ (fun p => 2*h - τ p) := fun p => by
  obtain ⟨h₀,h₁⟩ := hτ p
  refine ⟨⟨by linarith,by linarith⟩,?_,?_⟩
  · simp only [sub_zero]
    rw [abs_of_nonneg (by linarith),ring_period]
  · simp only
    rw [show 2*h-τ p-h = h-τ p by ring1,abs_of_nonneg (sub_nonneg.mpr h₁)]

variable (L : Free P h G (fun i => line (w i))) (R : Free Q h X (fun i => ring (w i) h))
  (hτ : ∀ p, τ p ∈ Icc 0 h)
include R hτ

theorem loop_separate :
    IndepFun (fun ω p => bridge X w h σ τ τ p ω)
      (fun ω p => bridge X w h σ τ (fun p => 2*h - τ p) p ω) Q := by
  refine R.separate (ring_regress hw R.pos) (forward _ hτ) (backward hτ) fun p q _ => ?_
  obtain ⟨h₁,h₂⟩ := hτ p
  obtain ⟨h₃,h₄⟩ := hτ q
  rw [abs_of_nonpos (by linarith),show -(τ p - (2*h-τ q)) = 2*h-τ p-τ q by ring1]
  exact across (hw _) R.pos _ _

include L

theorem outward_law :
    Q.map (fun ω p => bridge X w h σ τ τ p ω) = P.map (fun ω p => bridge G w h σ τ τ p ω) :=
  R.same_bridge (ring_regress hw R.pos) L (line_regress hw R.pos) (forward _ hτ) (forward _ hτ)
    fun _ _ _ => bridge_same (hw _) R.pos _ _

theorem inward_law :
    Q.map (fun ω p => bridge X w h σ τ (fun p => 2*h - τ p) p ω) =
      P.map (fun ω p => bridge G w h σ τ τ p ω) := by
  refine R.same_bridge (ring_regress hw R.pos) L (line_regress hw R.pos) (backward hτ)
    (forward _ hτ) fun p q _ => ?_
  rw [show 2*h-τ p-(2*h-τ q) = -(τ p-τ q) by ring1,abs_neg]
  exact bridge_same (hw _) R.pos _ _

end Ordered.RingLoop.Cut
end
