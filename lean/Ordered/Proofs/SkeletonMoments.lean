-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonFourth
public import Ordered.Proofs.SkeletonSigns

/-!
# Counting-coordinate moments and differentiation in the bare masses

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

open LatticeGibbs

variable {ι : Type} [Fintype ι]

/-- Arbitrary onsite masses will vary in all of ℝ^ι. Nonnegative
couplings here refer to ferromagnetic edges. -/
structure Gas (ι : Type) where
  J : ι → ι → ℝ
  l : ι → ℝ
  sym : ∀ i j, J i j = J j i
  fer : ∀ i j, 0 ≤ J i j
  diag : ∀ i, J i i = 0
  pos : ∀ i, 0 < l i

def Obs (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial ι ℝ, ∀ X, f X = MvPolynomial.eval X p

namespace Obs

variable {f g : (ι → ℝ) → ℝ}

omit [Fintype ι] in
theorem coord (i : ι) : Obs (fun X => X i) :=
  ⟨MvPolynomial.X i,fun _ => (MvPolynomial.eval_X i).symm⟩

omit [Fintype ι] in
theorem one : Obs (fun _ : ι → ℝ => (1:ℝ)) :=
  ⟨1,fun X => (map_one (MvPolynomial.eval X)).symm⟩

omit [Fintype ι] in
theorem mul (hf : Obs f) (hg : Obs g) : Obs (fun X => f X * g X) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun X => by dsimp only; erw [hp,hq,map_mul]⟩

omit [Fintype ι] in
theorem pow (hf : Obs f) (n : ℕ) : Obs (fun X => f X ^ n) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^n,fun X => by dsimp only; erw [hp,map_pow]⟩

omit [Fintype ι] in
theorem quad (a b c d : ι) : Obs (fun X => X a * X b * X c * X d) :=
  (((coord a).mul (coord b)).mul (coord c)).mul (coord d)

end Obs

namespace Gas

variable (A : Gas ι) (m : ι → ℝ)

def ρ := Quartic.weight A.J 0 m A.l
def ν := Quartic.gibbsMeasure A.J 0 m A.l
def Z := ∫ X, A.ρ m X
def integral (f : (ι → ℝ) → ℝ) := ∫ X, A.ρ m X * f X
def E (f : (ι → ℝ) → ℝ) := ∫ X, f X ∂A.ν m
def G (i j : ι) := A.E m fun X => X i * X j
def H (i j k l : ι) := A.E m fun X => X i * X j * X k * X l
def cov (i j k : ι) := A.H m i i j k - A.G m i i * A.G m j k

instance prob : IsProbabilityMeasure (A.ν m) :=
  Quartic.isProbabilityMeasure_gibbsMeasure _ _ _ _ A.pos

theorem Z_pos : 0 < A.Z m := Quartic.partitionFn_pos _ _ _ _ A.pos

theorem E_eq (f : (ι → ℝ) → ℝ) : A.E m f = A.integral m f / A.Z m :=
  Quartic.integral_gibbsMeasure _ _ _ _ A.pos _

theorem symm (i j : ι) : A.G m i j = A.G m j i := by
  unfold G
  congr 1
  funext X
  ring

theorem count_eq : weight (fun _ => 1) (fun i j => -A.J i j) m A.l = A.ρ m := by
  classical
  have he : edges (fun _ => 1) (fun i j => -A.J i j) = A.J := by
    funext i j
    by_cases h : i = j
    · simp [h,edges,A.diag]
    · simp [h,edges]
  rw [counting_weight,he]
  have hm : mass (fun _ => 1) (fun i j => -A.J i j) m = m := by
    funext i
    simp [mass,A.diag]
  rw [hm,show coupling (fun _ => 1) A.l = A.l by ext; simp [coupling]]
  rfl

theorem G_eq (i j : ι) :
    A.G m i j = pair (fun _ => 1) (fun i j => -A.J i j) m A.l i j := by
  rw [G,E_eq,pair,mean,Skeleton.Z,A.count_eq]
  rfl

theorem H_eq (i j k l : ι) :
    A.H m i j k l = four (fun _ => 1) (fun i j => -A.J i j) m A.l i j k l := by
  rw [H,E_eq,four,mean,Skeleton.Z,A.count_eq]
  rfl

theorem positive (i j : ι) : 0 ≤ A.G m i j := by
  rw [A.G_eq]
  exact pair_nonneg (fun _ => one_pos) (fun a b _ => neg_nonpos.mpr (A.fer a b))
    (regular_quartic (fun _ => one_pos) A.pos _ _) i j

theorem integrable {f : (ι → ℝ) → ℝ} (hf : Obs f) : Integrable f (A.ν m) := by
  obtain ⟨p,hp⟩ := hf
  rw [funext hp]
  exact Quartic.integrable_eval _ _ _ _ A.pos _

theorem integrable_w {f : (ι → ℝ) → ℝ} (hf : Obs f) :
    Integrable (fun X => A.ρ m X * f X) := by
  obtain ⟨p,hp⟩ := hf
  rw [funext hp]
  exact Quartic.integrable_weight_mul_eval _ _ _ _ A.pos _

theorem density_mono {u v : ι → ℝ} (h : u ≤ v) (X : ι → ℝ) :
    A.ρ v X ≤ A.ρ u X := by
  unfold ρ Quartic.weight Quartic.logWeight
  rw [Real.exp_le_exp]
  apply add_le_add_left
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_right (h i) (sq_nonneg (X i))]

theorem integral_cont {f : (ι → ℝ) → ℝ} (hf : Obs f) :
    ContinuousOn (fun r => A.integral r f) (Ici m) := by
  refine continuousOn_of_dominated (F := fun r X => A.ρ r X * f X)
    (fun r _ => (A.integrable_w r hf).aestronglyMeasurable) ?_
    (A.integrable_w m hf).norm ?_
  · intro r hr
    filter_upwards with X
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_pos (show 0 < A.ρ r X from Real.exp_pos _),
      abs_of_pos (show 0 < A.ρ m X from Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (A.density_mono hr X) (abs_nonneg _)
  · refine .of_forall fun X => ?_
    unfold ρ Quartic.weight Quartic.logWeight
    fun_prop

theorem E_cont {f : (ι → ℝ) → ℝ} (hf : Obs f) :
    ContinuousOn (fun r => A.E r f) (Ici m) := by
  have hz : ContinuousOn A.Z (Ici m) := by
    simpa only [integral,mul_one] using! A.integral_cont m Obs.one
  simp_rw [E_eq]
  exact (A.integral_cont m hf).div hz (fun _ _ => (A.Z_pos _).ne')

variable [DecidableEq ι]

theorem density_deriv (i : ι) (X : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u => A.ρ (m + u • dir i) X)
      (A.ρ (m + t • dir i) X * (-(X i ^ 2) / 2)) t := by
  have he : ∀ u : ℝ, Quartic.logWeight A.J 0 (m + u • dir i) A.l X =
      Quartic.logWeight A.J 0 m A.l X + u * (-(X i ^ 2)/2) := by
    intro u
    unfold Quartic.logWeight
    rw [← sub_eq_iff_eq_add',add_sub_add_right_eq_sub,← Finset.sum_sub_distrib]
    have h (j : ι) : ((0:ι → ℝ) j * X j - (m + u • dir i) j / 2 * X j^2 - A.l j * X j^4) -
        ((0:ι → ℝ) j * X j - m j / 2 * X j^2 - A.l j * X j^4) =
        if i = j then u * (-(X i ^ 2)/2) else 0 := by
      by_cases e : i = j <;> simp [dir,e]
      ring
    simp_rw [h]
    simp
  unfold ρ Quartic.weight
  simp_rw [he]
  simpa only [one_mul] using!
    ((((hasDerivAt_id' t).mul_const (-(X i ^ 2)/2)).const_add
      (Quartic.logWeight A.J 0 m A.l X)).exp)

theorem integral_deriv {f : (ι → ℝ) → ℝ} (hf : Obs f) (i : ι) :
    HasDerivAt (fun t : ℝ => A.integral (m + t • dir i) f)
      (-(A.integral m (fun X => X i ^ 2 * f X))/2) 0 := by
  let g := fun X => X i ^ 2 * f X
  have hg : Obs g := ((Obs.coord i).pow 2).mul hf
  let F := fun (t : ℝ) X => A.ρ (m + t • dir i) X * f X
  let d := fun (t : ℝ) X => (-(1:ℝ)/2) * (A.ρ (m + t • dir i) X * g X)
  have hdiff (X) (t : ℝ) : HasDerivAt (fun u => F u X) (d t X) t := by
    unfold F d g
    convert (A.density_deriv m i X t).mul_const (f X) using 1
    ring
  have hbound : ∀ᵐ X ∂volume, ∀ t ∈ Icc (-1:ℝ) 1, ‖d t X‖ ≤
      ‖(-(1:ℝ)/2) * (A.ρ (m-dir i) X * g X)‖ := by
    refine .of_forall fun X t ht => ?_
    have hu : m-dir i ≤ m+t • dir i := by
      intro j
      by_cases h : i = j <;> simp [dir,h]
      linarith [ht.1]
    simp only [d,norm_mul,Real.norm_eq_abs,abs_of_pos (show 0 < A.ρ (m-dir i) X from Real.exp_pos _),
      abs_of_pos (show 0 < A.ρ (m+t • dir i) X from Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (A.density_mono hu X)
      (abs_nonneg _)) (abs_nonneg _)
  have dh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := d)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (.of_forall fun _ => (A.integrable_w _ hf).aestronglyMeasurable)
    (A.integrable_w _ hf) ((A.integrable_w _ hg).const_mul _).aestronglyMeasurable
    hbound ((A.integrable_w _ hg).const_mul _).norm (.of_forall fun X t _ => hdiff X t)
  have hh := dh.2
  unfold d at hh
  rw [zero_smul,add_zero,integral_const_mul] at hh
  convert hh using 1
  · rfl
  unfold integral g
  ring

theorem E_deriv {f : (ι → ℝ) → ℝ} (hf : Obs f) (i : ι) :
    HasDerivAt (fun t : ℝ => A.E (m + t • dir i) f)
      ((A.G m i i * A.E m f - A.E m (fun X => X i^2 * f X)) / 2) 0 := by
  have hz : HasDerivAt (fun t : ℝ => A.Z (m+t • dir i))
      (-A.integral m (fun X => X i*X i)/2) 0 := by
    simpa only [integral, mul_one, sq] using! (A.integral_deriv m Obs.one i)
  have hp := A.Z_pos m
  have hd := (A.integral_deriv m hf i).div hz (by simpa using hp.ne')
  rw [zero_smul,add_zero] at hd
  simp only [G,E_eq]
  convert hd using 1
  field_simp
  ring

theorem G_deriv (i j k : ι) :
    HasDerivAt (fun t : ℝ => A.G (m+t • dir i) j k) (-(A.cov m i j k)/2) 0 := by
  have hd := A.E_deriv m ((Obs.coord j).mul (Obs.coord k)) i
  have he : A.E m (fun X => X i ^ 2 * (X j * X k)) = A.H m i i j k := by
    unfold H
    congr 1
    funext X
    ring
  rw [he] at hd
  unfold cov
  rw [neg_sub]
  exact hd

end Gas
end Ordered.Skeleton
