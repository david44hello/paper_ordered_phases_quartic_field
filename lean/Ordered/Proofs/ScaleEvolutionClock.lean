-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionObservation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! The apparent drift in the free observation cancels. Its coordinates
are centered jointly Gaussian, with cross covariance the integrated
square of the resolvent up to the earlier time. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open ProbabilityTheory
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

variable {Ω : Type} [MeasurableSpace Ω] {M : Modes E I} {μ : Measure Ω}

namespace Modes

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] in
lemma clock {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (i : I) :
    (∫ r in Ioc s t, M.r r i ^ 2) = M.r s i - M.r t i := by
  have hd (x) (hx : x ∈ uIcc s t) :
      HasDerivAt (fun r => -M.r r i) (M.r x i ^ 2) x := by
    rw [uIcc_of_le ht] at hx
    simpa using! (M.r_deriv (hs.trans hx.1) i).neg
  have hc : ContinuousOn (fun x => M.r x i ^ 2) (uIcc s t) := by
    rw [uIcc_of_le ht]
    exact fun r hr => ((M.r_deriv (hs.trans hr.1) i).continuousAt.pow 2).continuousWithinAt
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] in
lemma cross {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (i : I) :
    M.r s i * M.r t i * (s*t*M.r 0 i + s) = M.r 0 i - M.r s i := by
  have h := M.pos i
  have h₁ := add_pos_of_pos_of_nonneg h hs
  have h₂ := add_pos_of_pos_of_nonneg h (hs.trans ht)
  simp only [r,add_zero]
  field_simp
  ring

def allObs {J : Type} [Fintype J] (M : Modes E I) (t : J → ℝ) :
    ((I → ℝ) × (J → I → ℝ)) →L[ℝ] (J → I → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z j => M.obsMap (t j) (z.1, z.2 j)
    map_add' := by intros; ext; simp [obsMap,observe]; ring
    map_smul' := by intros; ext; simp [obsMap,observe]; ring
  }

end Modes

namespace Input
variable (B : Input M μ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem gaussian {J : Type} [Fintype J] (t : J → ℝ) (h : ∀ j, 0 ≤ t j) :
    HasGaussianLaw (fun x j => B.coord (t j) x) μ :=
  (B.normal J t h).map_fun (M.allObs t)

lemma coord_normal {s : ℝ} (hs : 0 ≤ s) : HasGaussianLaw (B.coord s) μ :=
  (B.joint hs).map_fun (M.obsMap s)

lemma coord_L2 {s : ℝ} (hs : 0 ≤ s) (i : I) : MemLp (fun x => B.coord s x i) 2 μ :=
  ((B.coord_normal hs).map_fun
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i)).memLp_two

lemma coord_mean {s : ℝ} (hs : 0 ≤ s) (i : I) : (∫ x, B.coord s x i ∂μ) = 0 := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
  change (∫ x, L (B.coord s x) ∂μ) = 0
  rw [L.integral_comp_comm (B.coord_normal hs).integrable,B.mean hs,map_zero]

theorem second {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (i j : I) :
    (∫ x, B.coord s x i * B.coord t x j ∂μ) = (M.r 0 i - M.r s i) * e i j := by
  let L := fun k => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k
  have hy (k) : MemLp (fun x => B.Y x k) 2 μ :=
    ((B.joint hs).fst.map_fun (L k)).memLp_two
  have hw (u) (hu : 0 ≤ u) (k) : MemLp (fun x => B.W u x k) 2 μ :=
    ((B.joint hu).snd.map_fun (L k)).memLp_two
  have hyy := ((hy i).integrable_mul (hy j)).const_mul (s*t)
  have hyw := ((hy i).integrable_mul (hw t (hs.trans ht) j)).const_mul s
  have hwy := ((hy j).integrable_mul (hw s hs i)).const_mul t
  have hww := (hw s hs i).integrable_mul (hw t (hs.trans ht) j)
  have he (x) : B.coord s x i * B.coord t x j = M.r s i * M.r t j *
      (s*t*(B.Y x i * B.Y x j) + s*(B.Y x i * B.W t x j) +
        t*(B.Y x j * B.W s x i) + (B.W s x i * B.W t x j)) := by
    unfold coord Modes.observe
    ring
  simp_rw [he]
  erw [integral_const_mul,integral_add ((hyy.add hyw).add hwy) hww,
    integral_add (hyy.add hyw) hwy,integral_add hyy hyw,
    integral_const_mul,integral_const_mul,integral_const_mul,
    B.yy, B.yw t (hs.trans ht),B.yw s hs,B.ww s hs t ht]
  by_cases h : j = i
  · subst j
    simpa [e] using Modes.cross (M := M) hs ht i
  · simp [e,h]

theorem cov [IsProbabilityMeasure μ] {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (i j : I) :
    cov[fun x => B.coord s x i,fun x => B.coord t x j; μ] =
      (M.r 0 i - M.r s i) * e i j := by
  rw [covariance_eq_sub (B.coord_L2 hs i) (B.coord_L2 (hs.trans ht) j),
    B.coord_mean hs,zero_mul,sub_zero]
  exact B.second hs ht i j

/-- Orthogonality to every coordinate of an arbitrary finite past. -/
theorem independent [IsProbabilityMeasure μ] {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    {J : Type} [Fintype J] (r : J → ℝ) (hr : ∀ j, r j ∈ Icc 0 s) :
    IndepFun (fun x (p : J × I) => B.coord (r p.1) x p.2)
      (fun x i => B.coord t x i - B.coord s x i) μ := by
  let T := Option (Option J)
  let time : T → ℝ := fun a => a.elim t (fun b => b.elim s r)
  have hp (j) : 0 ≤ time j := by
    rcases j with _|(_|i)
    · exact hs.trans ht
    · exact hs
    · exact (hr i).1
  let L : (T → I → ℝ) →L[ℝ] ((J × I → ℝ) × (I → ℝ)) :=
    LinearMap.toContinuousLinearMap {
      toFun := fun z => (fun p => z (some (some p.1)) p.2, z none - z (some none))
      map_add' := by intros; ext <;> simp; ring
      map_smul' := by intros; ext <;> simp; ring
    }
  refine HasGaussianLaw.indepFun_of_covariance_eval
    (X := fun (p : J × I) x => B.coord (r p.1) x p.2)
    (Y := fun i x => B.coord t x i - B.coord s x i)
    ((B.gaussian time hp).map_fun L) (fun p i => ?_)
  have hr' := hr p.1
  rw [covariance_fun_sub_right (B.coord_L2 hr'.1 p.2)
    (B.coord_L2 (hs.trans ht) i) (B.coord_L2 hs i),
    B.cov hr'.1 (hr'.2.trans ht),B.cov hr'.1 hr'.2, sub_self]

end Input
end Ordered.ScaleEvolution
end
