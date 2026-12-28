-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltCoefPoly

/-! At a fixed time the first two coefficients are the scale polynomials. Their field gradients, also of the derivative in the coupling, are p, r and their dotted forms. The product of two gradients is the pairing with the squared propagator. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Ordered.Profile.Built.Coef
open ScaleEvolution Collars

variable {k : ℕ} {G : Collars.Grid (Fin k)} {K l β : Fin k → ℝ}
  {M : Modes (Fin k → ℝ) (Fin k)} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {A₀ : ℝ}

def polyP (G : Collars.Grid (Fin k)) (K l β : Fin k → ℝ) (M : Modes (Fin k → ℝ) (Fin k)) :
    Alg (Joint k) (Fin k) := Scale.Diffusion.P (ca G K l β M)

def polyR (G : Collars.Grid (Fin k)) (K l β : Fin k → ℝ) (M : Modes (Fin k → ℝ) (Fin k)) :
    Alg (Joint k) (Fin k) := Scale.Diffusion.R (ca G K l β M) (cb G K l β M)

theorem dot_P : dot (polyP G K l β M) = Dotted.first (dot (ca G K l β M)) := map_neg _ _

theorem dot_R : dot (polyR G K l β M) =
    Dotted.second (ca G K l β M) (dot (ca G K l β M)) (dot (cb G K l β M)) := by
  unfold polyR Scale.Diffusion.R Dotted.second
  have h : dot (ca G K l β M * ca G K l β M) = ca G K l β M * dot (ca G K l β M) +
      ca G K l β M * dot (ca G K l β M) := along_mul _ _ _
  rw [map_add,map_neg,map_smul,h]
  refine Subtype.ext (funext fun z => ?_)
  change -(dot (cb G K l β M)).1 z + (1/2:ℝ) * ((ca G K l β M).1 z * (dot (ca G K l β M)).1 z +
    (ca G K l β M).1 z * (dot (ca G K l β M)).1 z) =
    -(dot (cb G K l β M)).1 z + (ca G K l β M).1 z * (dot (ca G K l β M)).1 z
  ring

section Values
variable (h : Thermal.MarkovHeatSemigroup G.w L T A₀)
  (hK : ∀ s ≥ 0, M.kernel s = Thermal.freeResolvent T (1+s)) {t : ℝ} (ht : 1 ≤ t)

/-- The scale graph at the coupling parameter u. -/
abbrev graphAt (h : Thermal.MarkovHeatSemigroup G.w L T A₀) (K l β : Fin k → ℝ) (t u : ℝ) :
    Scale.Graph (Fin k) := scaled G T (Collars.Grid.interpolate K l u) β h.symm t

include hK ht in
theorem graph_eq (u : ℝ) : Site.graph M (G.graph (Collars.Grid.interpolate K l u) β) (t-1) =
    graphAt h K l β t u := by
  have he := hK (t-1) (sub_nonneg.mpr ht)
  rw [show 1+(t-1) = t by ring] at he
  unfold Site.graph graphAt scaled Collars.Grid.graph
  simp only [he]

include hK ht in
theorem value_P (u : ℝ) (x : Fin k → ℝ) :
    (polyP G K l β M).1 ((u,x),M.amp (t-1)) = (graphAt h K l β t u).Pfield x := by
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  rw [← graph_eq h hK ht u,← Site.mean M _ hs x]
  change -avg (lifted M).b (white (Fin k)) (exp₁ G K l β) ((u,x),M.amp (t-1)) = _
  rw [avg_fix]
  unfold avg Split.mean
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change -((-1:ℝ) * _) = _
  rw [neg_one_mul,neg_neg]
  rfl

include hK ht in
theorem value_R (u : ℝ) (x : Fin k → ℝ) :
    (polyR G K l β M).1 ((u,x),M.amp (t-1)) = (graphAt h K l β t u).Rfield x := by
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  have hP := value_P (K := K) (l := l) (β := β) h hK ht u x
  rw [← graph_eq h hK ht u,← Site.mean M _ hs x] at hP
  rw [← graph_eq h hK ht u,← Site.second_action M _ hs x]
  have hB : (cb G K l β M).1 ((u,x),M.amp (t-1)) = avg M.b (white (Fin k))
      (Action.sites (G.graph (Collars.Grid.interpolate K l u) β)).B (x,M.amp (t-1)) := by
    change avg (lifted M).b (white (Fin k)) (exp₂ G K l β) ((u,x),M.amp (t-1)) = _
    rw [avg_fix]
    unfold avg Split.mean
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    let a := actU G K l β (u,ScaleEvolution.shift M.b (x,M.amp (t-1)) y)
    let b := actW G K l β (u,ScaleEvolution.shift M.b (x,M.amp (t-1)) y)
    change (1/2:ℝ) * (a*a) + (-1:ℝ) * b = a^2/2 - b
    ring
  have hA : (ca G K l β M).1 ((u,x),M.amp (t-1)) = -M.atScale
      ((Action.sites (G.graph (Collars.Grid.interpolate K l u) β)).P M (white (Fin k))) (t-1) x := by
    rw [← hP]
    exact (neg_neg _).symm
  change -(cb G K l β M).1 ((u,x),M.amp (t-1)) + (1/2:ℝ) * ((ca G K l β M).1 ((u,x),M.amp (t-1)) *
    (ca G K l β M).1 ((u,x),M.amp (t-1))) = _
  rw [hA,hB]
  unfold Action.R Modes.atScale
  ring

theorem line_zero (x y : Fin k → ℝ) : Collars.Polynomial.line x y 0 = x := by
  funext i
  simp [Collars.Polynomial.line]

/-- A field gradient at one point of the algebra. -/
def HasGrad (w : Fin k → ℝ) (f : Alg (Joint k) (Fin k)) (a : Params (Joint k) (Fin k))
    (φ : Fin k → ℝ) : Prop :=
  ∀ y : Fin k → ℝ, D (((0:ℝ),y),(0 : Fin k → ℝ)) f.1 a = Scale.single w (fun i => φ i * y i)

include hK ht in
theorem grad_P (u : ℝ) (x : Fin k → ℝ) : HasGrad G.w (polyP G K l β M) ((u,x),M.amp (t-1))
    (Collars.Polynomial.p (graphAt h K l β t u) x) := by
  intro y
  have h₁ := line_deriv (polyP G K l β M) x y (M.amp (t-1)) u
  have h₂ := Collars.Polynomial.first_deriv (graphAt h K l β t u) x y 0
  rw [line_zero] at h₂
  simp only [value_P h hK ht] at h₁
  exact h₁.unique h₂

include hK ht in
theorem grad_R (u : ℝ) (x : Fin k → ℝ) : HasGrad G.w (polyR G K l β M) ((u,x),M.amp (t-1))
    (Collars.Polynomial.r (graphAt h K l β t u) x) := by
  intro y
  have h₁ := line_deriv (polyR G K l β M) x y (M.amp (t-1)) u
  have h₂ := Collars.Polynomial.second_deriv (graphAt h K l β t u) x y 0
  rw [line_zero] at h₂
  simp only [value_R h hK ht] at h₁
  exact h₁.unique h₂

theorem graph_vary (t u : ℝ) : graphAt h K l β t u =
    Collars.Polynomial.vary (scaled G T l β h.symm t) (K-l) u := by
  have he : Collars.Grid.interpolate K l u = Collars.Polynomial.line l (K-l) u := by
    funext i
    simp only [Collars.Grid.interpolate,Collars.Polynomial.line,Pi.sub_apply]
    ring
  unfold graphAt Collars.Polynomial.vary scaled
  simp only [he]

/-- Differentiation in the coupling acts on the coefficients of a field gradient. -/
theorem grad_dot {f : Alg (Joint k) (Fin k)} {φ : ℝ → Fin k → ℝ} {ψ : Fin k → ℝ}
    {w x σ : Fin k → ℝ} {u : ℝ} (hf : ∀ v, HasGrad w f ((v,x),σ) (φ v))
    (hd : ∀ i, HasDerivAt (fun v => φ v i) (ψ i) u) : HasGrad w (dot f) ((u,x),σ) ψ := by
  intro y
  have h₁ := dot_deriv (along (((0:ℝ),y),(0 : Fin k → ℝ)) f) x σ u
  have h₂ : HasDerivAt (fun v => Scale.single w (fun i => φ v i * y i))
      (Scale.single w (fun i => ψ i * y i)) u := by
    unfold Scale.single
    exact HasDerivAt.fun_sum fun i _ => ((hd i).mul_const (y i)).const_mul (w i)
  have h₃ : (fun v => (along (((0:ℝ),y),(0 : Fin k → ℝ)) f).1 ((v,x),σ)) =
      fun v => Scale.single w (fun i => φ v i * y i) := funext fun v => hf v y
  rw [h₃] at h₁
  have h₄ : dot (along (((0:ℝ),y),(0 : Fin k → ℝ)) f) =
      along (((0:ℝ),y),(0 : Fin k → ℝ)) (dot f) := along_comm _ _ _
  rw [h₄] at h₁
  exact h₁.unique h₂

include hK ht in
theorem grad_dP (u : ℝ) (x : Fin k → ℝ) : HasGrad G.w (dot (polyP G K l β M))
    ((u,x),M.amp (t-1))
    (Collars.Polynomial.p (Collars.Polynomial.dotted (graphAt h K l β t u) (K-l)) x) := by
  refine grad_dot (fun v => grad_P h hK ht v x) fun i => ?_
  simp only [graph_vary h]
  exact Collars.Polynomial.dot_first _ _ _ _ _

include hK ht in
theorem grad_dR (u : ℝ) (x : Fin k → ℝ) : HasGrad G.w (dot (polyR G K l β M))
    ((u,x),M.amp (t-1)) (Collars.Polynomial.dotR (graphAt h K l β t u) (K-l) x) := by
  refine grad_dot (fun v => grad_R h hK ht v x) fun i => ?_
  simp only [graph_vary h]
  exact Collars.Polynomial.dot_r _ _ _ _ _

theorem HasGrad.add {w : Fin k → ℝ} {f g : Alg (Joint k) (Fin k)} {a : Params (Joint k) (Fin k)}
    {φ ψ : Fin k → ℝ} (hf : HasGrad w f a φ) (hg : HasGrad w g a ψ) :
    HasGrad w (f+g) a (fun i => φ i + ψ i) := by
  intro y
  change D _ (fun z => f.1 z + g.1 z) a = _
  rw [Test.D_add f.2 g.2]
  dsimp only
  rw [hf y,hg y]
  unfold Scale.single
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable (ho : M.Orthonormal G.w)
include ho hK ht

theorem pairing_grad {f g : Alg (Joint k) (Fin k)} {z : Joint k} {φ ψ : Fin k → ℝ}
    (hf : HasGrad G.w f (z,M.amp (t-1)) φ) (hg : HasGrad G.w g (z,M.amp (t-1)) ψ) :
    (pairing (lifted M) f g).1 (z,M.amp (t-1)) =
      Scale.pair G.w (fun i j => φ i * square G T t i j * ψ j) := by
  have h₁ (n : Fin k) : pairTerm (lifted M) f.1 g.1 (z,M.amp (t-1)) n =
      ∑ i, ∑ j, G.w i * G.w j * (φ i * (M.amp (t-1) n^4 * (M.b n i * M.b n j)) * ψ j) := by
    unfold pairTerm
    change M.amp (t-1) n^4 * (D ((0,M.b n),0) f.1 (z,M.amp (t-1)) *
      D ((0,M.b n),0) g.1 (z,M.amp (t-1))) = _
    rw [hf,hg]
    unfold Scale.single
    rw [Finset.sum_mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [pairing_val,Finset.sum_congr rfl fun n _ => h₁ n]
  unfold Scale.pair
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
  dsimp only
  rw [square_eq ho hK ht,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]

theorem force_grad {f : Alg (Joint k) (Fin k)} {z : Joint k} {φ : Fin k → ℝ}
    (hf : HasGrad G.w f (z,M.amp (t-1)) φ) (g : Fin k → ℝ) :
    ∑ n, M.amp (t-1) n^4 * (modal M G.w g n * D ((lifted M).v n) f.1 (z,M.amp (t-1))) =
      ∑ i, G.w i * (φ i * ∑ j, G.w j * square G T t i j * g j) := by
  have h₁ (n : Fin k) : M.amp (t-1) n^4 *
      (modal M G.w g n * D ((lifted M).v n) f.1 (z,M.amp (t-1))) =
      ∑ i, ∑ j, G.w i * (φ i * (G.w j * (M.amp (t-1) n^4 * (M.b n i * M.b n j)) * g j)) := by
    change M.amp (t-1) n^4 * (modal M G.w g n * D ((0,M.b n),0) f.1 (z,M.amp (t-1))) = _
    rw [hf]
    unfold Scale.single modal
    rw [mul_comm (∑ j, _),Finset.sum_mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun n _ => h₁ n]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [square_eq ho hK ht]
  simp only [Finset.mul_sum,Finset.sum_mul]

end Values
end Ordered.Profile.Built.Coef
end
