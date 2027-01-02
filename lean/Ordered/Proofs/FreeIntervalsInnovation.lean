-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsStationary
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! §22. Orthogonality and Gaussianity of the standardized innovation.
Its independence is from the entire past, not just a single slice. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open ProbabilityTheory Ordered.RingModes.Noise
namespace OU

abbrev History := ℝ × ℕ → ℝ
variable (R : Rate) {a b d : ℝ}

def history (a : ℝ) (ω : Path) (p : ℝ × ℕ) := coord R (min a p.1) p.2 ω
@[instance_reducible] def past (a : ℝ) := MeasurableSpace.comap (history R a) inferInstance

theorem history_meas (a : ℝ) : Measurable (history R a) := Measurable.of_eval fun _ => meas _ _ _

theorem sub (a : ℝ) : past R a ≤ (inferInstance : MeasurableSpace Path) :=
  (history_meas R a).comap_le

theorem mono : Monotone (past R) := by
  intro a b h
  apply Measurable.comap_le
  let f : History → History := fun x p => x (min a p.1,p.2)
  have he : history R a = f ∘ history R b := by
    funext ω p
    simp only [history,f,Function.comp_apply,← min_assoc,min_eq_right h]
  rw [he]
  exact (show Measurable f from Measurable.of_eval fun _ => measurable_pi_apply _).comp
    (Measurable.of_comap_le le_rfl)

def current (a : ℝ) (h : History) (i : ℕ) := h (a,i)
theorem current_meas (a : ℝ) : Measurable (current a) := Measurable.of_eval fun _ =>
  measurable_pi_apply _

theorem current_history (a : ℝ) : current a ∘ history R a = x R a := by
  funext ω i
  simp [x,current,history]

theorem adapted (a : ℝ) : Measurable[past R a] (x R a) := by
  rw [← current_history]
  exact (current_meas a).comp (Measurable.of_comap_le le_rfl)

def decay (d : ℝ) (i : ℕ) := Real.exp (-d * R.ω i)
def sd (d : ℝ) (i : ℕ) := Real.sqrt (1 - (decay R d i)^2)

theorem decay_pos (d : ℝ) (i : ℕ) : 0 < decay R d i := Real.exp_pos _
theorem decay_lt (hd : 0 < d) (i : ℕ) : decay R d i < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hd)
    (zero_lt_one.trans_le (R.gap _)))

theorem sd_sq_pos (hd : 0 < d) (i : ℕ) : 0 < 1 - decay R d i ^ 2 := by
  nlinarith [decay_pos R d i,decay_lt R hd i]

theorem sd_pos (hd : 0 < d) (i : ℕ) : 0 < sd R d i :=
  Real.sqrt_pos.mpr (sd_sq_pos R hd i)

def noise (a b : ℝ) (i : ℕ) : Path → ℝ :=
  (sd R (b-a) i)⁻¹ • (coord R b i - decay R (b-a) i • coord R a i)
def fresh (a b : ℝ) (ω : Path) (i : ℕ) := noise R a b i ω

theorem noise_meas (a b : ℝ) (i : ℕ) : Measurable (noise R a b i) :=
  ((meas R b i).sub ((meas R a i).const_smul _)).const_smul _

theorem joint (a b : ℝ) :
    IsGaussianProcess (Sum.elim (fun p : ℝ × ℕ => coord R (min a p.1) p.2) (noise R a b)) law := by
  classical
  apply (gaussian R).of_isGaussianProcess
  rintro (p|i)
  · exact ⟨{(min a p.1,p.2)},.proj ⟨(min a p.1,p.2),by simp⟩,fun _ => rfl⟩
  let I : Finset (ℝ × ℕ) := {(a,i),(b,i)}
  let L (t : ℝ) (ht : (t,i) ∈ I) : (I → ℝ) →L[ℝ] ℝ := .proj ⟨(t,i),ht⟩
  exact ⟨I,(sd R (b-a) i)⁻¹ • (L b (by simp [I]) - decay R (b-a) i • L a (by simp [I])),
    fun _ => rfl⟩

theorem coord_mem (t : ℝ) (i : ℕ) : MemLp (coord R t i) 2 law :=
  ((gaussian R).hasGaussianLaw_eval (t,i)).memLp_two

theorem noise_mean (a b : ℝ) (i : ℕ) : (∫ ω, noise R a b i ω ∂law) = 0 := by
  simp only [noise,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [integral_const_mul,integral_sub ((coord_mem _ _ _).integrable (by norm_num))
    (((coord_mem _ _ _).integrable (by norm_num)).const_mul _),integral_const_mul,mean,mean]
  ring

theorem noise_cov (h : a < b) (i j : ℕ) : covariance (noise R a b i) (noise R a b j) law =
    if i = j then 1 else 0 := by
  rw [noise,noise,covariance_smul_left,covariance_smul_right,
    covariance_sub_sub (coord_mem _ _ _) ((coord_mem _ _ _).const_smul _)
      (coord_mem _ _ _) ((coord_mem _ _ _).const_smul _)]
  simp only [covariance_smul_left,covariance_smul_right,cov,sub_self,abs_zero,neg_zero,
    zero_mul,Real.exp_zero,abs_sub_comm a b,abs_of_pos (sub_pos.mpr h)]
  by_cases hij : i = j
  · subst j
    simp only [ite_true,show Real.exp (-(b-a) * R.ω i) = decay R (b-a) i from rfl]
    have hs := sd_pos R (sub_pos.mpr h) i
    have he : sd R (b-a) i ^ 2 = 1 - decay R (b-a) i ^ 2 := Real.sq_sqrt
      (sd_sq_pos R (sub_pos.mpr h) i).le
    field_simp
    linarith
  simp [hij]

theorem fresh_law (h : a < b) : MeasurePreserving (fresh R a b) law μ :=
  standard (noise_meas R a b) ((joint R a b).comp_right Sum.inr)
    (noise_mean R a b) (noise_cov R h)

theorem orthogonal (h : a < b) {s : ℝ} (hs : s ≤ a) (i j : ℕ) :
    covariance (coord R s i) (noise R a b j) law = 0 := by
  rw [noise,covariance_smul_right,covariance_sub_right (coord_mem _ _ _)
    (coord_mem _ _ _) ((coord_mem _ _ _).const_smul _),covariance_smul_right,cov,cov]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,abs_of_nonneg (sub_nonneg.mpr (hs.trans h.le)),
      abs_of_nonneg (sub_nonneg.mpr hs),decay,← Real.exp_add,
      show -(b-s) * R.ω i = -(b-a) * R.ω i + -(a-s) * R.ω i by ring,sub_self,mul_zero]
  simp [hij]

theorem independent (h : a < b) : IndepFun (history R a) (fresh R a b) law :=
  (joint R a b).indepFun_of_covariance_eq_zero
    (fun _ => (meas _ _ _).aemeasurable) (fun i => (noise_meas R a b i).aemeasurable)
    (fun p i => orthogonal R h (min_le_left _ _) p.2 i)

def update (d : ℝ) (u z : State) (i : ℕ) := decay R d i * u i + sd R d i * z i

theorem update_meas (d : ℝ) : Measurable (Function.uncurry (update R d)) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
    (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))

theorem evolve (h : a < b) (ω : Path) :
    update R (b-a) (x R a ω) (fresh R a b ω) = x R b ω := by
  funext i
  simp only [update,fresh,noise,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,x,← mul_assoc,
    mul_inv_cancel₀ (sd_pos R (sub_pos.mpr h) i).ne',one_mul,add_sub_cancel]

end OU

end Ordered.MeridianApprox.FreeIntervals
end
