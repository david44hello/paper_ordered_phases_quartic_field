-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopFrame
public import Ordered.Proofs.RingLoopGlueBridge

/-! Section 22, sewing. The standardized line and the loop state are free
Gaussian families on one period, with the line and the ring covariance. The
cosine and sine coordinates of the loop mix two independent channels of
equal frequency. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude Pressure

variable {n : ℕ} {R b : ℝ} {P : Model n R b}

section Channels
variable {T : ℝ} (Z : Oscillators P T)

theorem osc_meas (c : Channel n) (t : ℝ) : Measurable (fun z => Z.X c z t) :=
  (Z.joint c).comp (measurable_id.prodMk measurable_const)

theorem osc_gaussian :
    IsGaussianProcess (fun p : Channel n × Icc (0:ℝ) T => fun z => Z.X p.1 z p.2) Z.μ := by
  classical
  constructor
  intro I
  let C := I.image Prod.fst
  let S := I.image Prod.snd
  let V : C → Z.Ω → S → ℝ := fun c z t => Z.X c.1 z t.1
  have hV (c : C) : HasGaussianLaw (V c) Z.μ := by
    have hm : Measurable (V c) := Measurable.of_eval fun t => osc_meas Z _ _
    refine ⟨hm.aemeasurable,isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
    let e := Fintype.equivFin S
    obtain ⟨q,_,hq⟩ := Z.law c.1 (Fintype.card S) (fun i => ((e.symm i).1 : ℝ))
      (fun i => (e.symm i).1.2) (fun i => L (Pi.single (e.symm i) 1))
    refine ⟨0,q,?_⟩
    rw [Measure.map_map L.measurable hm,← hq.map_eq]
    congr 1
    funext z
    rw [Function.comp_apply,Cut.dual_sum]
    exact (e.symm.sum_comp (fun t => L (Pi.single t 1) * V c z t)).symm
  have hi : iIndepFun V Z.μ := by
    have h := Z.independent.precomp (g := fun c : C => c.1) Subtype.val_injective
    exact h.comp (fun _ f (t : S) => f t.1)
      (fun _ => Measurable.of_eval fun t => measurable_pi_apply _)
  let L : (C → S → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ)
      ⟨i.1.2,Finset.mem_image_of_mem _ i.2⟩).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C => S → ℝ)
      ⟨i.1.1,Finset.mem_image_of_mem _ i.2⟩)
  exact (hi.hasGaussianLaw hV).map L

theorem osc_square (c : Channel n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    MemLp (fun z => Z.X c z t) 2 Z.μ :=
  ((osc_gaussian Z).hasGaussianLaw_eval (c,⟨t,ht⟩)).memLp_two

theorem osc_mean (c : Channel n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    (∫ z, Z.X c z t ∂Z.μ) = 0 := by
  obtain ⟨q,_,h⟩ := Z.law c 1 (fun _ => t) (fun _ => ht) (fun _ => 1)
  have he := h.integral_eq
  simpa using he

private theorem osc_var (c : Channel n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    Var[fun z => Z.X c z t; Z.μ] = P.scalar T c t t := by
  obtain ⟨q,hq,h⟩ := Z.law c 1 (fun _ => t) (fun _ => ht) (fun _ => 1)
  have he := h.variance_eq
  simp only [Finset.univ_unique,Finset.sum_singleton,one_mul] at he hq
  rw [he,variance_id_gaussianReal,hq]

theorem scalar_comm (c : Channel n) (t s : ℝ) : P.scalar T c t s = P.scalar T c s t := by
  rw [Model.scalar,Model.scalar,abs_sub_comm]

theorem osc_cov (c d : Channel n) {t s : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hs : s ∈ Icc (0:ℝ) T) :
    cov[fun z => Z.X c z t,fun z => Z.X d z s; Z.μ] =
      if c = d then P.scalar T c t s else 0 := by
  split_ifs with h
  · subst d
    obtain ⟨q,hq,hl⟩ := Z.law c 2 ![t,s] (by intro i; fin_cases i <;> assumption) (fun _ => 1)
    have he := hl.variance_eq
    rw [variance_id_gaussianReal,hq] at he
    simp only [Fin.sum_univ_two,one_mul,Matrix.cons_val_zero,Matrix.cons_val_one] at he
    rw [variance_fun_add (osc_square Z c ht) (osc_square Z c hs),osc_var Z c ht,osc_var Z c hs,
      scalar_comm c s t] at he
    linarith
  · have hi := (Z.independent.indepFun h).comp (measurable_pi_apply t) (measurable_pi_apply s)
    exact hi.covariance_eq_zero (osc_square Z c ht) (osc_square Z d hs)

end Channels

theorem cov_four {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B C D : Ω → ℝ} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (hC : MemLp C 2 μ)
    (hD : MemLp D 2 μ) (x y u v : ℝ) :
    cov[fun ω => x * A ω + y * B ω,fun ω => u * C ω + v * D ω; μ] =
      x * (u * cov[A,C; μ]) + x * (v * cov[A,D; μ]) +
        (y * (u * cov[B,C; μ]) + y * (v * cov[B,D; μ])) := by
  change cov[(fun ω => x * A ω) + (fun ω => y * B ω),
    (fun ω => u * C ω) + (fun ω => v * D ω); μ] = _
  rw [covariance_add_left (hA.const_mul _) (hB.const_mul _) ((hC.const_mul _).add (hD.const_mul _)),
    covariance_add_right (hA.const_mul _) (hC.const_mul _) (hD.const_mul _),
    covariance_add_right (hB.const_mul _) (hC.const_mul _) (hD.const_mul _)]
  simp only [covariance_const_mul_left,covariance_const_mul_right]
  ring

def flip (c : Channel n) : Channel n := (-c.1,c.2)

theorem flip_flip (c : Channel n) : flip (flip c) = c := by simp [flip]

theorem omega_flip (P : Model n R b) (c : Channel n) : P.omega (flip c) = P.omega c := by
  simp [Model.omega,flip]

theorem scalar_flip (P : Model n R b) (T : ℝ) (c : Channel n) (t s : ℝ) :
    P.scalar T (flip c) t s = P.scalar T c t s := by
  rw [Model.scalar,Model.scalar,omega_flip]

def main (P : Model n R b) (c : Channel n) : ℝ :=
  if c.1 = 0 then √(2*P.omega c) else
    if 0 < c.1 then √(2*P.omega c)/√2 else -(√(2*P.omega c)/√2)
def side (P : Model n R b) (c : Channel n) : ℝ := if c.1 = 0 then 0 else √(2*P.omega c)/√2

theorem half_square (P : Model n R b) (c : Channel n) :
    √(2*P.omega c)/√2 * (√(2*P.omega c)/√2) = P.omega c := by
  have h := P.omega_pos c
  rw [div_mul_div_comm,Real.mul_self_sqrt (by positivity),Real.mul_self_sqrt (by norm_num)]
  ring

theorem state_form (Z : Oscillators P (1*b)) (z : Z.Ω) (t : ℝ) (i : ℕ) :
    loopState Z z t i = main P (channel P i) * Z.X (channel P i) z t +
      side P (channel P i) * Z.X (flip (channel P i)) z t := by
  unfold loopState main side flip
  dsimp only
  split_ifs <;> ring

/-- The orthogonal rotation of the two channels with opposite index. -/
theorem mixing (P : Model n R b) (c d : Channel n) (T t s : ℝ) :
    main P c * (main P d * if c = d then P.scalar T c t s else 0) +
      main P c * (side P d * if c = flip d then P.scalar T c t s else 0) +
      (side P c * (main P d * if flip c = d then P.scalar T (flip c) t s else 0) +
      side P c * (side P d * if flip c = flip d then P.scalar T (flip c) t s else 0)) =
      if c = d then 2*P.omega c*P.scalar T c t s else 0 := by
  have hf : Function.Injective (flip : Channel n → Channel n) :=
    Function.LeftInverse.injective flip_flip
  rw [scalar_flip]
  simp only [hf.eq_iff]
  by_cases h : c = d
  · subst d
    by_cases h₀ : c.1 = 0
    · have hω := P.omega_pos c
      have hs := Real.mul_self_sqrt (show 0 ≤ 2*P.omega c by positivity)
      simp only [main,side,h₀,ite_true,zero_mul,mul_zero,add_zero]
      linear_combination P.scalar T c t s * hs
    · have h₁ : c ≠ flip c := fun he => h₀ (by
        have := congrArg Prod.fst he
        simp only [flip] at this
        omega)
      have hs := half_square P c
      simp only [main,side,h₀,h₁,Ne.symm h₁,ite_true,ite_false,mul_zero,zero_add,add_zero]
      split_ifs <;> linear_combination 2 * P.scalar T c t s * hs
  · by_cases h₁ : c = flip d
    · have h₂ : flip c = d := by rw [h₁,flip_flip]
      have h₀ : d.1 ≠ 0 := fun he => h (by rw [h₁]; ext <;> simp [flip,he])
      have hc : c.1 = -d.1 := congrArg Prod.fst h₁
      have h₃ : c.1 ≠ 0 := by omega
      have ho : P.omega c = P.omega d := by rw [h₁,omega_flip]
      simp only [main,side,h,h₂,h₀,h₃,ho,ite_true,ite_false,mul_zero,zero_add,add_zero]
      rcases lt_or_gt_of_ne h₀ with hd|hd
      · rw [ite_eq_left (show 0 < c.1 by omega),ite_eq_right (show ¬ 0 < d.1 by omega),
          ite_eq_left h₁]
        ring
      · rw [ite_eq_right (show ¬ 0 < c.1 by omega),ite_eq_left hd,ite_eq_left h₁]
        ring
    · have h₂ : flip c ≠ d := fun he => h₁ (by rw [← he,flip_flip])
      simp [h,h₁,h₂]

theorem rate_pos (P : Model n R b) (i : ℕ) : 0 < (rate P).ω i :=
  zero_lt_one.trans_le ((rate P).gap i)

/-- The loop state, read as a free family with the ring covariance. -/
theorem loop_free (Z : Oscillators P (1*b)) :
    Cut.Free Z.μ (b/2) (fun t i z => loopState Z z t i)
      (fun i => Cut.ring ((rate P).ω i) (b/2)) where
  pos := half_pos P.period
  meas t i := by
    simp only [state_form]
    exact ((osc_meas Z _ _).const_mul _).add ((osc_meas Z _ _).const_mul _)
  gaussian := by
    apply Cut.combine (osc_gaussian Z)
    rintro ⟨⟨t,ht⟩,i⟩
    have ht' : t ∈ Icc (0:ℝ) (1*b) := by rwa [mul_div_cancel₀ b two_ne_zero,← one_mul b] at ht
    exact ⟨(channel P i,⟨t,ht'⟩),(flip (channel P i),⟨t,ht'⟩),(channel P i,⟨t,ht'⟩),
      main P (channel P i),side P (channel P i),0,fun z => by simp only [state_form]; ring⟩
  mean t ht i := by
    have ht' : t ∈ Icc (0:ℝ) (1*b) := by rwa [mul_div_cancel₀ b two_ne_zero,← one_mul b] at ht
    have hi (c) := (osc_square Z c ht').integrable (by norm_num)
    simp only [state_form]
    rw [integral_add ((hi _).const_mul _) ((hi _).const_mul _),integral_const_mul,
      integral_const_mul,osc_mean Z _ ht',osc_mean Z _ ht']
    ring
  cov t ht s hs i j := by
    have ht' : t ∈ Icc (0:ℝ) (1*b) := by rwa [mul_div_cancel₀ b two_ne_zero,← one_mul b] at ht
    have hs' : s ∈ Icc (0:ℝ) (1*b) := by rwa [mul_div_cancel₀ b two_ne_zero,← one_mul b] at hs
    have h₁ (c) := (osc_square Z c ht')
    have h₂ (c) := (osc_square Z c hs')
    simp only [state_form]
    rw [cov_four (h₁ _) (h₁ _) (h₂ _) (h₂ _)]
    simp only [osc_cov Z _ _ ht' hs']
    refine (mixing P (channel P i) (channel P j) (1*b) t s).trans ?_
    simp only [(channel P).injective.eq_iff]
    split_ifs
    · rw [rate_eq,Model.scalar]
      exact Cut.ring_loop (P.omega_pos _) P.period _
    · rfl

/-- The stationary line in the same reading. -/
theorem line_free (P : Model n R b) :
    Cut.Free Ordered.RingModes.Noise.law (b/2) (OU.coord (rate P))
      (fun i => Cut.line ((rate P).ω i)) where
  pos := half_pos P.period
  meas := OU.meas _
  gaussian := (OU.gaussian (rate P)).comp_right
    (fun p : Icc (0:ℝ) (2*(b/2)) × ℕ => (p.1.1,p.2))
  mean t _ i := OU.mean _ t i
  cov t _ s _ i j := by rw [OU.cov,abs_sub_comm]; rfl

end Ordered.RingLoop
end
