-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsTilt
public import Ordered.Proofs.ScaleEvolution

/-!
# Differentiated heat polynomials and the two initial values

Sections 20, 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

open Ordered.Scale
open scoped InnerProductSpace

namespace Dotted

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Formal derivatives with respect to the quartic interpolation at a fixed
field. The undotted and dotted inputs are *exponential* coefficients. -/
def first (da : A) := -da
def second (a da db : A) := -db + a*da
def third (a b da db dc : A) := -dc + da*b + a*db - da*(a*a)

theorem evolution (D : Diffusion A) {a b da db dc : A}
    (ha : D.L a = 0) (hb : D.L b = 0)
    (hda : D.L da = 0) (hdb : D.L db = 0) (hdc : D.L dc = 0) :
    D.L (first da + second a da db) = D.energy (first da) (Diffusion.P a) ∧
    D.L (third a b da db dc) =
      D.energy (first da) (Diffusion.R a b) +
        D.energy (Diffusion.P a) (second a da db) := by
  simp only [first,second,third,Diffusion.P,Diffusion.R,map_neg,map_add,map_sub,map_smul,
    LinearMap.neg_apply, D.product,D.leibniz,ha,hb,hda,hdb,hdc,neg_zero,mul_zero,zero_add,
    neg_neg, D.symm da a]
  refine ⟨trivial, ?_⟩
  algebra

theorem endpoint (E : A →ₐ[ℝ] A) {a b da db dc U W dU dW : A}
    (ha : E a = -U) (hb : E b = ((1:ℝ)/2) • (U*U) - W)
    (hda : E da = -dU) (hdb : E db = U*dU - dW)
    (hdc : E dc = dU*W + U*dW - ((1:ℝ)/2) • (dU*(U*U))) :
    E (first da + second a da db) = dU+dW ∧ E (third a b da db dc) = 0 := by
  simp only [first,second,third,map_neg,map_add,map_sub,map_mul,ha,hb,hda,hdb,hdc]
  constructor <;> algebra

end Dotted

namespace Grid

variable {ι : Type} [Fintype ι] (G : Grid ι) (k l b : ι → ℝ)

/-- The fields in these three expectations are Gaussian. -/
def coeff₁ (u : ℝ) :=
  ∫ x, -(G.graph (interpolate k l u) b).U (fun i y => y i) x ∂G.μ

def coeff₂ (u : ℝ) :=
  let g := G.graph (interpolate k l u) b
  ∫ x, expCoefficient₂ (g.U (fun i y => y i) x) (g.W (fun i y => y i) x) ∂G.μ

def coeff₃ (u : ℝ) :=
  let g := G.graph (interpolate k l u) b
  ∫ x, expCoefficient₃ (g.U (fun i y => y i) x) (g.W (fun i y => y i) x) ∂G.μ

variable {A : Type*} [CommRing A] [Algebra ℝ A]

open Dotted

theorem initial [IsProbabilityMeasure G.μ] (hw : WickRule G.μ G.C (fun i x => x i))
    (x : A →ₐ[ℝ] ℝ) {u : ℝ} {a b' da db dc : A}
    (ha : x a = G.coeff₁ k l b u) (hb : x b' = G.coeff₂ k l b u)
    (hda : HasDerivAt (G.coeff₁ k l b) (x da) u)
    (hdb : HasDerivAt (G.coeff₂ k l b) (x db) u)
    (hdc : HasDerivAt (G.coeff₃ k l b) (x dc) u) :
    x (first da + second a da db) = deriv (G.lower k l b) u ∧
      x (third a b' da db dc) = deriv (G.upper k l b) u := by
  have hf (v : ℝ) := Graph.formal_coefficients (g := G.graph (interpolate k l v) b) hw
  have hlow : G.lower k l b = fun v => -G.coeff₁ k l b v +
      logCoefficient₂ (G.coeff₁ k l b v) (G.coeff₂ k l b v) := by
    funext v
    exact congrArg₂ (· + ·) (hf v).1.symm (hf v).2.1.symm
  have hupp : G.upper k l b = fun v => logCoefficient₃ (G.coeff₁ k l b v)
      (G.coeff₂ k l b v) (G.coeff₃ k l b v) := by
    funext v
    exact (hf v).2.2.symm
  simp only [first,second,third,map_neg,map_add,map_sub,map_mul,ha,hb,hlow,hupp,
    logCoefficient₂,logCoefficient₃]
  constructor
  · convert (hda.neg.add (hdb.neg.add ((hda.pow 2).div_const 2))).deriv.symm using 1
    ring
  · convert (((hdc.neg.add (hda.mul hdb)).sub ((hda.pow 3).div_const 3))).deriv.symm using 1
    ring

end Grid

namespace Grid

open Dotted

variable {ι : Type} [Fintype ι] (G : Grid ι) (k l b : ι → ℝ)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℝ}
    (P : ScalePath E c)

/-- A test algebra for the Gaussian and interacting paths. T averages
along Y and X averages along the interacting process. force pairs the
gradient of its test with the velocity H g. All polynomial inputs are
for the exponential, before taking logarithms. -/
structure Coefficients (A : Type*) [CommRing A] [Algebra ℝ A] (M u : ℝ) where
  D : Diffusion A
  T : D.Propagation 1
  X : ℝ → A →ₗ[ℝ] ℝ
  force : ℝ → A →ₗ[ℝ] ℝ
  finalMean : A →ₗ[ℝ] ℝ
  initial : ∀ f, X 1 f = T.start f
  ito : ∀ f t, 1 ≤ t → HasDerivAt (fun s => X s f) (X t (D.L f) - force t f) t
  limit : ∀ f, Tendsto (fun t => X t f) atTop (𝓝 (finalMean (T.terminalMap f)))
  a : A
  β : A
  da : A
  db : A
  dc : A
  ha : D.L a = 0
  hb : D.L β = 0
  hda : D.L da = 0
  hdb : D.L db = 0
  hdc : D.L dc = 0
  start_a : T.start a = G.coeff₁ k l b u
  start_b : T.start β = G.coeff₂ k l b u
  start_da : HasDerivAt (G.coeff₁ k l b) (T.start da) u
  start_db : HasDerivAt (G.coeff₂ k l b) (T.start db) u
  start_dc : HasDerivAt (G.coeff₃ k l b) (T.start dc) u
  U : A
  W : A
  dU : A
  dW : A
  end_a : T.terminalMap a = -U
  end_b : T.terminalMap β = ((1:ℝ)/2) • (U*U) - W
  end_da : T.terminalMap da = -dU
  end_db : T.terminalMap db = U*dU - dW
  end_dc : T.terminalMap dc = dU*W + U*dW - ((1:ℝ)/2) • (dU*(U*U))
  expected : finalMean (dU+dW) = G.terminal k l b u
  gradient : ∀ t, 1 ≤ t → X t (D.energy (first da) (Diffusion.P a)) =
    M * ⟪P.dp t, P.H t (P.p t)⟫_ℝ
  velocity : ∀ t, 1 ≤ t → force t (first da + second a da db) =
    M * ⟪P.dp t + P.dr t, P.H t (P.p t + P.r t + P.e t)⟫_ℝ
  mixed : ∀ t, 1 ≤ t →
    T.T t (D.energy (first da) (Diffusion.R a β) +
      D.energy (Diffusion.P a) (second a da db)) = M * P.J t 0
  drift_int : IntegrableOn P.drift (Ioi 1)
  mixed_int : IntegrableOn (fun t => P.J t 0) (Ioi 1)

variable {G k l b P} {A : Type*} [CommRing A] [Algebra ℝ A] {M u : ℝ}

/-- Both integrated evolution identities, including the sign of the third
coefficient. Only the Gaussian exponential coefficients at scale zero,
the diffusion product rule and the two propagation laws enter. -/
theorem Coefficients.evolution [IsProbabilityMeasure G.μ] (Q : G.Coefficients k l b P A M u)
    (hw : WickRule G.μ G.C (fun i x => x i)) : G.Evolution k l b P M u := by
  obtain ⟨hlo,hhi⟩ := G.initial k l b hw Q.T.start Q.start_a Q.start_b
    Q.start_da Q.start_db Q.start_dc
  obtain ⟨hl₁,hl₂⟩ := Dotted.evolution Q.D Q.ha Q.hb Q.hda Q.hdb Q.hdc
  obtain ⟨he₁,he₂⟩ := Dotted.endpoint Q.T.terminalMap Q.end_a Q.end_b Q.end_da Q.end_db Q.end_dc
  let F := first Q.da + second Q.a Q.da Q.db
  let S := third Q.a Q.β Q.da Q.db Q.dc
  refine ⟨Q.drift_int,Q.mixed_int,?_,?_⟩
  · have hd (t : ℝ) (ht : t ∈ Ici (1:ℝ)) :
        HasDerivAt (fun s => Q.X s F) (M * P.drift t) t := by
      have hh := Q.ito F t ht
      unfold F at hh ⊢
      rw [hl₁,Q.gradient t ht,Q.velocity t ht,← mul_sub] at hh
      exact hh
    have hlim := Q.limit F
    unfold F at hlim
    rw [he₁,Q.expected] at hlim
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (Q.drift_int.const_mul M) hlim
    rw [integral_const_mul,Q.initial] at h
    unfold F at h
    rw [hlo] at h
    linarith
  · have hd (t : ℝ) (ht : t ∈ Ici (1:ℝ)) :
        HasDerivAt (fun s => Q.T.T s S) (M * P.J t 0) t := by
      have hh := Q.T.derivative S t ht
      unfold S at hh ⊢
      rw [hl₂,Q.mixed t ht] at hh
      exact hh
    have hlim := Q.T.limit S
    unfold S at hlim
    rw [he₂,map_zero] at hlim
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (Q.mixed_int.const_mul M) hlim
    rw [integral_const_mul,Q.T.initial] at h
    unfold S at h
    rw [hhi] at h
    linarith

end Grid

end Ordered.Collars
