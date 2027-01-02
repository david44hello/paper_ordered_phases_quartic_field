-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsSpin
public import Ordered.Proofs.CollarsSize

/-!
# Scaling the cubic Wick prescription before the mesh limit

Sections 20, 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

open Ordered.Scale

/-- Residual d at infinite radius (§19). -/
def dFlat (lam μ a : ℝ) :=
  -1 + a^2 * (1+μ) - 3*lam/Real.pi * a*(1-a) -
    6*lam^2/Real.pi^2 * a^2 * Real.log a

def massChange (p : ℝ) := 1/(2*p^2) - 1/2

def bMass (lam μ p a : ℝ) := (1+dFlat lam μ a)/(2*p^2) - 1/2

/-- Exact matching of the limiting residual after the infinite lattice
diagonal and cube differences have been evaluated. -/
theorem matched (lam μ : ℝ) {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    bMass lam μ p a + 6*(lam*a/p)*((1/p-1)/(4*Real.pi)) +
      48*(lam*a/p)^2*(Real.log p/(16*Real.pi^2)) = dFlat lam μ (a/p)/2 := by
  unfold bMass dFlat
  rw [Real.log_div ha.ne' hp.ne']
  field_simp
  ring

structure Reference where
  γ : ℝ
  j : ℝ
  h : ℝ
  tri : ℝ

namespace Reference

def rows {ι : Type} (K : Reference) : Rows ι :=
  ⟨fun _ => K.γ, fun _ => K.j, fun _ => K.h, fun _ => K.tri⟩

def dilate (K : Reference) (p : ℝ) : Reference := ⟨p*K.γ,K.j,p*K.h,K.tri⟩

def residual (K E : Reference) (k b : ℝ) :=
  b + 6*k*(E.γ-K.γ) + 48*k^2*(K.j-E.j)

def shift (K E : Reference) (k b : ℝ) :=
  scalar k b (E.γ-K.γ) K.j (E.h-K.h) (K.tri-E.tri)

end Reference

namespace Grid

variable {ι : Type} [Fintype ι] (G : Grid ι) (K E : Reference) (k b : ℝ)

def homogeneousLog := G.localPressure K.rows (fun _ => k) (fun _ => b)

def finiteAt : Prop := 0 < G.Z (fun _ => k) (G.residual K.rows (fun _ => k) (fun _ => b))

/-- Two changes from K and from E to the common compact covariance give
a direct K to E identity. No covariance convergence is needed here. -/
theorem homogeneous_change (hp : G.finiteAt K k b) :
    G.homogeneousLog K k b = G.homogeneousLog E k (K.residual E k b) +
      (∑ i, G.w i) * K.shift E k b := by
  have hb : G.residual K.rows (fun _ => k) (fun _ => b) =
      G.residual E.rows (fun _ => k) (fun _ => K.residual E k b) := by
    funext i
    simp only [residual,adjusted,delta,Reference.rows,Reference.residual]
    ring
  have hpe : G.finiteAt E k (K.residual E k b) := by
    unfold finiteAt
    rw [← hb]
    exact hp
  unfold homogeneousLog
  rw [local_eq _ _ _ _ hp, local_eq _ _ _ _ hpe, hb, add_assoc, add_right_inj]
  unfold single
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rowScalar,Reference.rows,Reference.residual,Reference.shift,delta,scalar]
  ring

theorem homogeneous_vacuum :
    G.homogeneousLog K k b =
      Real.log (∫ x, Real.exp (-G.localAction K.rows (fun _ => k) (fun _ => b) x) ∂G.μ) +
      (∑ i, G.w i) * vacuum k K.h K.tri := by
  simp [homogeneousLog, localPressure, single, Reference.rows, Finset.sum_mul]

end Grid

/-- Two tori with the same site labels. The sole measure identity is the
free Gaussian substitution X_small = sqrt(p) X_big. The Wick square in
the mass change absorbs a parameter-independent constant into norm. -/
structure Dilation (H p : ℝ) where
  n : ℕ
  small : Grid (Fin n)
  big : Grid (Fin n)
  M : Reference
  E : Reference
  norm : ℝ
  volumes : ∀ i, big.w i = p^3 * small.w i
  volume : (∑ i, big.w i) = H^3
  change : ∀ f : (Fin n → ℝ) → ℝ, Measurable f →
    (∫ x, f x ∂small.μ) = ∫ x, Real.exp (norm - massChange p *
      single big.w (fun i => wick M.γ (x i) false)) * f (fun i => Real.sqrt p * x i) ∂big.μ

namespace Dilation

variable {H p : ℝ} (D : Dilation H p)

/-- The quartic and its local cubic counterterm have exactly the
required powers of p, before any free change of density. -/
theorem action (hp : 0 < p) (lam μ a : ℝ) (x : Fin D.n → ℝ) :
    massChange p * single D.big.w (fun i => wick D.M.γ (x i) false) +
      D.small.localAction (D.M.dilate p).rows (fun _ => lam*a) (fun _ => dFlat lam μ a/2)
        (fun i => Real.sqrt p * x i) =
      D.big.localAction D.M.rows (fun _ => lam*a/p) (fun _ => bMass lam μ p a) x := by
  unfold Grid.localAction single
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : Real.sqrt p ^ 4 = p^2 := by
    rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt hp.le]
  simp only [Reference.rows,Reference.dilate,wick,Bool.false_eq_true,ite_true,ite_false,
    D.volumes,mul_pow,hs,Real.sq_sqrt hp.le,massChange,bMass]
  field_simp
  ring

def original (lam μ a : ℝ) :=
  D.small.homogeneousLog (D.M.dilate p) (lam*a) (dFlat lam μ a/2) / (H/p)^3

def large (k b : ℝ) := D.big.homogeneousLog D.E k b / H^3

def normalized (lam μ q b : ℝ) :=
  D.large (lam*q) b - D.large lam (dFlat lam μ 1/2)

def converted (lam μ a : ℝ) := D.M.residual D.E (lam*a/p) (bMass lam μ p a)
def correction (lam μ a : ℝ) := D.M.shift D.E (lam*a/p) (bMass lam μ p a)

theorem log_change (hp : 0 < p) (lam μ a : ℝ)
    (hf : D.big.finiteAt D.M (lam*a/p) (bMass lam μ p a)) :
    D.small.homogeneousLog (D.M.dilate p) (lam*a) (dFlat lam μ a/2) =
      D.norm + D.big.homogeneousLog D.M (lam*a/p) (bMass lam μ p a) := by
  let f := fun x => Real.exp (-D.small.localAction (D.M.dilate p).rows
    (fun _ => lam*a) (fun _ => dFlat lam μ a/2) x)
  let g := fun x => Real.exp (-D.big.localAction D.M.rows
    (fun _ => lam*a/p) (fun _ => bMass lam μ p a) x)
  have hm : Measurable f := by
    simp only [f,Grid.localAction,single,wick,Bool.false_eq_true,ite_false,ite_true]
    fun_prop
  have hfg : (∫ x, f x ∂D.small.μ) = Real.exp D.norm * ∫ x, g x ∂D.big.μ := by
    rw [D.change f hm,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [f,g,← Real.exp_add]
    rw [← D.action hp lam μ a x]
    congr 1
    ring
  have hg : 0 < ∫ x, g x ∂D.big.μ := by
    have hh : (∫ x, g x ∂D.big.μ) = Real.exp (-single D.big.w
        (D.big.offset D.M.rows (fun _ => lam*a/p) (fun _ => bMass lam μ p a))) *
        D.big.Z (fun _ => lam*a/p) (D.big.residual D.M.rows (fun _ => lam*a/p)
          (fun _ => bMass lam μ p a)) := by
      unfold g Grid.Z Grid.weightFn
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Grid.action_change, ← Real.exp_add]
      congr 1
      ring
    rw [hh]
    exact mul_pos (Real.exp_pos _) hf
  rw [Grid.homogeneous_vacuum, Grid.homogeneous_vacuum]
  unfold f g at hfg
  rw [hfg, Real.log_mul (Real.exp_pos _).ne' hg.ne', Real.log_exp]
  have hs : (∑ i, D.big.w i) = p^3 * ∑ i, D.small.w i := by
    simp only [D.volumes,Finset.mul_sum]
  rw [hs]
  simp only [vacuum,Reference.dilate]
  field_simp
  ring

theorem finite (hp : 0 < p) (hH : 0 < H) (lam μ a : ℝ)
    (hf : D.big.finiteAt D.M (lam*a/p) (bMass lam μ p a)) :
    D.original lam μ a = p^3 * (D.norm/H^3 + D.large (lam*(a/p)) (D.converted lam μ a) +
      D.correction lam μ a) := by
  rw [original, D.log_change hp _ _ _ hf, D.big.homogeneous_change _ D.E _ _ hf, D.volume]
  unfold large converted correction
  rw [← mul_div_assoc]
  field_simp
  ring

end Dilation

/-- Limiting scalar. h is already the combined fourth row, so no divergent
individual fourth row is ever passed to a limit. -/
def flatScalar (lam μ : ℝ) (h tri : ℝ → ℝ) (p a : ℝ) :=
  let k := lam*a/p
  let δ := (1/p-1)/(4*Real.pi)
  (-3)*k*δ^2 - bMass lam μ p a * δ + 12*k^2*h p + 288*k^3*tri p

/-- Inputs for the mesh limit in (fpres:finite). The two log limits use
the same relative pressure P. The large torus limit permits converging
residuals. -/
structure Approximation (lam μ H p : ℝ) (h tri : ℝ → ℝ) (P : ℝ → ℝ → ℝ) where
  D : ℕ → Dilation H p
  positive : ∀ i a, 0 < a →
    (D i).big.finiteAt (D i).M (lam*a/p) (bMass lam μ p a)
  diagonal : Tendsto (fun i => (D i).E.γ - (D i).M.γ) atTop (𝓝 ((1/p-1)/(4*Real.pi)))
  cube : Tendsto (fun i => (D i).M.j - (D i).E.j) atTop (𝓝 (Real.log p/(16*Real.pi^2)))
  fourth : Tendsto (fun i => (D i).E.h - (D i).M.h -
    4*((D i).E.γ - (D i).M.γ)*(D i).M.j) atTop (𝓝 (h p))
  triangle : Tendsto (fun i => (D i).M.tri - (D i).E.tri) atTop (𝓝 (tri p))
  original : ∀ a : ℝ, 0 < a → Tendsto (fun i =>
    (D i).original lam μ a - (D i).original lam μ 1) atTop (𝓝 (P (H/p) a))
  limit : ∀ q : ℝ, 0 < q → ∀ b : ℕ → ℝ, Tendsto b atTop (𝓝 (dFlat lam μ q/2)) →
    Tendsto (fun i => (D i).normalized lam μ q (b i)) atTop (𝓝 (P H q))

namespace Approximation

variable {lam μ H p a : ℝ} {h tri : ℝ → ℝ} {P : ℝ → ℝ → ℝ}
    (W : Approximation lam μ H p h tri P)

theorem converted_limit (hp : 0 < p) (ha : 0 < a) :
    Tendsto (fun i => (W.D i).converted lam μ a) atTop (𝓝 (dFlat lam μ (a/p)/2)) := by
  rw [← matched lam μ hp ha]
  exact ((W.diagonal.const_mul (6*(lam*a/p))).const_add (bMass lam μ p a)).add
    (W.cube.const_mul (48*(lam*a/p)^2))

theorem correction_limit :
    Tendsto (fun i => (W.D i).correction lam μ a) atTop (𝓝 (flatScalar lam μ h tri p a)) := by
  let k := lam*a/p
  exact ((((W.diagonal.pow 2).const_mul (-3*k)).sub
    (W.diagonal.const_mul (bMass lam μ p a))).add
      (W.fourth.const_mul (12*k^2))).add (W.triangle.const_mul (288*k^3))

include W in
theorem scale {a' : ℝ} (hp : 0 < p) (hH : 0 < H) (ha : 0 < a) (ha' : 0 < a') :
    P (H/p) a - P (H/p) a' = p^3 * (P H (a/p) - P H (a'/p) +
      (flatScalar lam μ h tri p a - flatScalar lam μ h tri p a')) := by
  have h₁ := W.limit _ (div_pos ha hp) _ (W.converted_limit hp ha)
  have h₂ := W.limit _ (div_pos ha' hp) _ (W.converted_limit hp ha')
  have hr := ((h₁.sub h₂).add ((W.correction_limit (a := a)).sub
    (W.correction_limit (a := a')))).const_mul (p^3)
  have hl := (W.original a ha).sub (W.original a' ha')
  refine tendsto_nhds_unique (hl.congr (fun i => ?_)) hr
  rw [(W.D i).finite hp hH lam μ a (W.positive i a ha),
    (W.D i).finite hp hH lam μ a' (W.positive i a' ha')]
  unfold Dilation.normalized
  ring

end Approximation

/-- Lower inputs for a Flat instance. The continuity in side length
will be derived by scaling at a fixed side. -/
structure Lattices (lam μ : ℝ) where
  P : ℝ → ℝ → ℝ
  h : ℝ → ℝ
  tri : ℝ → ℝ
  h_cont : ContinuousOn h (Ioi 0)
  tri_cont : ContinuousOn tri (Ioi 0)
  parameter : ∀ H : ℝ, 0 < H → ContinuousOn (P H) (Ioi 0)
  approximation : ∀ H : ℝ, 0 < H → ∀ p : ℝ, 0 < p → Approximation lam μ H p h tri P
  C : ℝ
  nonneg : 0 ≤ C
  rectangles : ∀ a ∈ ratios, ∀ H, 2 ≤ H → ∀ n : ℕ, 0 < n →
    ∃ u v w z : ℕ → ℝ, Tendsto u atTop (𝓝 (P H a)) ∧
      Tendsto z atTop (𝓝 (P (n*H) a)) ∧
      ∀ᶠ i in atTop, Nonempty (Rectangle n H C (u i) (v i)) ∧
        Nonempty (Rectangle n H C (v i) (w i)) ∧ Nonempty (Rectangle n H C (w i) (z i))

namespace Lattices

variable {lam μ H a : ℝ} (L : Lattices lam μ)

def S := flatScalar lam μ L.h L.tri

theorem normalized (hH : 0 < H) : L.P H 1 = 0 := by
  have h := (L.approximation H hH 1 one_pos).original 1 one_pos
  simp only [sub_self, div_one] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem scalar_cont (a : ℝ) : ContinuousAt (fun p => L.S p a) 1 := by
  have hh := L.h_cont.continuousAt (Ioi_mem_nhds (zero_lt_one' ℝ))
  have ht := L.tri_cont.continuousAt (Ioi_mem_nhds (zero_lt_one' ℝ))
  unfold S flatScalar bMass
  dsimp only
  fun_prop (disch := norm_num)

theorem side (hH : 0 < H) (ha : 0 < a) : ContinuousAt (fun t => L.P t a) H := by
  let f (p : ℝ) := p^3 * (L.P H (a/p) - L.P H (1/p) + (L.S p a - L.S p 1))
  have hp : ContinuousAt (fun t => H/t) H := by fun_prop (disch := positivity)
  have h₁ : ContinuousAt (fun p => L.P H (a/p)) 1 :=
    ((L.parameter H hH).continuousAt (Ioi_mem_nhds (by simpa using ha : 0 < a/(1:ℝ)))).comp
      (show ContinuousAt (fun p => a/p) 1 by fun_prop (disch := norm_num))
  have h₂ : ContinuousAt (fun p => L.P H (1/p)) 1 :=
    ((L.parameter H hH).continuousAt (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1/1))).comp
      (show ContinuousAt (fun p : ℝ => 1/p) 1 by fun_prop (disch := norm_num))
  have hc : ContinuousAt f 1 :=
    (continuousAt_id.pow 3).mul ((h₁.sub h₂).add ((L.scalar_cont a).sub (L.scalar_cont 1)))
  have hc' : ContinuousAt f (H/H) := by rwa [div_self hH.ne']
  refine (hc'.comp hp).congr ?_
  filter_upwards [Ioi_mem_nhds hH] with t ht
  have ht' : 0 < t := ht
  have hr := div_pos hH ht'
  have h := (L.approximation H hH _ hr).scale hr hH ha one_pos
  rw [show H / (H/t) = t by field_simp, L.normalized ht', sub_zero] at h
  exact h.symm

/-- Both the infinite-volume error and the infinite-volume scaling law
for this object are now theorems of the preceding finite-grid data. -/
def flat : Flat where
  P := L.P
  S := L.S
  C := 3*L.C
  nonneg := mul_nonneg (by norm_num) L.nonneg
  normalized _ hH := L.normalized (by linarith)
  parameter H hH := (L.parameter H (by linarith)).mono
    (fun a ha => show 0 < a by linarith [show 1/5 ≤ a from ha.1])
  side a ha H hH := L.side (by linarith) (by linarith [show 1/5 ≤ a from ha.1])
  multiples a ha := multiples_of_rectangles (L.rectangles a ha)
  scale p hp a ha H hH := by
    have hp' : 0 < p := by linarith [hp.1]
    have h := (L.approximation H hH p hp').scale hp' hH
      (show 0 < a by linarith [ha.1]) hp'
    rw [div_self hp'.ne'] at h
    exact h

end Lattices

end Ordered.Collars
