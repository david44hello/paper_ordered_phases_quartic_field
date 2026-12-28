-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowIto
public import Ordered.Proofs.ProfileBuiltFlowReturn

/-! The gradients of the two scale polynomials as one polynomial in the field
and the propagator. Its heat equation leaves the term P''C²p. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Profile.Built.FlowSite
open ScaleEvolution Thermal FlowPath Collars

abbrev Ker (k : ℕ) := Fin k → Fin k → ℝ

variable {k : ℕ} (G : Collars.Grid (Fin k)) (κ β : Fin k → ℝ)

def d₁ (z : Fin k → ℝ) (K : Ker k) (a : Fin k) :=
  4 * κ a * (z a ^ 3 - 3 * (G.C a a - K a a) * z a) + 2 * β a * z a
def d₂ (z : Fin k → ℝ) (K : Ker k) (a : Fin k) := 12 * κ a * (z a ^ 2 - (G.C a a - K a a)) + 2 * β a
def d₃ (z : Fin k → ℝ) (a : Fin k) := 24 * κ a * z a

def rowq (z : Fin k → ℝ) (K : Ker k) (i j : Fin k) :=
  96 * κ i * κ j * ((G.C i j ^ 3 - K i j ^ 3) * z i + K i j ^ 3 * (z i - z j)) -
    K i j * d₂ G κ β z K i * d₁ G κ β z K j - K i j ^ 2 / 2 * d₃ κ z i * d₂ G κ β z K j

/-- The sum of both gradients at propagator K. -/
def grad (z : Fin k → ℝ) (K : Ker k) (i : Fin k) := d₁ G κ β z K i + ∑ j, G.w j * rowq G κ β z K i j

def withKernel (K : Ker k) (hK : ∀ i j, K j i = K i j) : Scale.Graph (Fin k) := ⟨G.w,κ,β,G.C,K,G.sym,hK⟩

lemma grad_eq (K : Ker k) (hK : ∀ i j, K j i = K i j) (z : Fin k → ℝ) (i : Fin k) :
    grad G κ β z K i = Polynomial.p (withKernel G κ β K hK) z i + Polynomial.r (withKernel G κ β K hK) z i := by
  rfl

def gradState (M : Modes' k) (i : Fin k) (z : State (Fin k) (Ker k)) : ℝ := grad G κ β (M.synth z.2.1) z.2.2 i

lemma grad_test (M : Modes' k) (i : Fin k) : Test (gradState G κ β M i) := by
  have hz (a : Fin k) : Test (fun z : State (Fin k) (Ker k) => M.synth z.2.1 a) :=
    test_of (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a).comp M.synth).comp
      ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Ker k)).comp
        (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin k → ℝ) × Ker k)))) fun _ => rfl
  have hK (a b : Fin k) : Test (fun z : State (Fin k) (Ker k) => z.2.2 a b) :=
    test_of (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Fin k → ℝ) a)).comp
      ((ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Ker k)).comp
        (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin k → ℝ) × Ker k)))) fun _ => rfl
  have hD (a : Fin k) := (Test.const (E := State (Fin k) (Ker k)) (G.C a a)).sub (hK a a)
  have h₁ (a : Fin k) : Test (fun z : State (Fin k) (Ker k) => d₁ G κ β (M.synth z.2.1) z.2.2 a) :=
    ((Test.const (4 * κ a)).mul (((hz a).pow 3).sub (((Test.const 3).mul (hD a)).mul (hz a)))).add
      ((Test.const (2 * β a)).mul (hz a))
  have h₂ (a : Fin k) : Test (fun z : State (Fin k) (Ker k) => d₂ G κ β (M.synth z.2.1) z.2.2 a) :=
    ((Test.const (12 * κ a)).mul (((hz a).pow 2).sub (hD a))).add (Test.const (2 * β a))
  have h₃ (a : Fin k) : Test (fun z : State (Fin k) (Ker k) => d₃ κ (M.synth z.2.1) a) :=
    (Test.const (24 * κ a)).mul (hz a)
  refine (h₁ i).add (Test.sum fun j => (Test.const (G.w j)).mul ?_)
  have hs : Test (fun z : State (Fin k) (Ker k) => z.2.2 i j ^ 2 / 2) := by
    simpa only [div_eq_mul_inv] using ((hK i j).pow 2).mul (Test.const (2:ℝ)⁻¹)
  exact (((Test.const (96 * κ i * κ j)).mul ((((Test.const (G.C i j ^ 3)).sub ((hK i j).pow 3)).mul (hz i)).add
    (((hK i j).pow 3).mul ((hz i).sub (hz j))))).sub (((hK i j).mul (h₂ i)).mul (h₁ j))).sub
      ((hs.mul (h₃ i)).mul (h₂ j))

lemma grad_blind (M : Modes' k) (i : Fin k) : Blind (gradState G κ β M i) := fun _ _ _ => rfl

/-- First and second derivative from the values on one line. -/
lemma second_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hf : Test f)
    {x u : E} {P : ℝ → ℝ} {c : ℝ} (h₁ : ∀ t, HasDerivAt (fun s : ℝ => f (x + s • u)) (P t) t)
    (h₂ : HasDerivAt P c 0) : D u f x = P 0 ∧ D u (D u f) x = c := by
  have hd (t : ℝ) : D u f (x + t • u) = P t := by
    have h : HasDerivAt (fun s : ℝ => x + s • u) u t := by
      simpa using ((hasDerivAt_id' t).smul_const u).const_add x
    exact ((hf.diff (x + t • u)).hasFDerivAt.comp_hasDerivAt t h).unique (h₁ t)
  constructor
  · simpa using hd 0
  · have hl := line (D u f) (hf.dir u).diff x u
    simp_rw [hd] at hl
    exact hl.unique h₂

variable (S : Scale.Graph (Fin k))

def thirdRow (i j : Fin k) (x y u v : ℝ) :=
  -S.K i j * (24 * S.lam i * S.deriv₁ j y * u^2 + 2 * Polynomial.third S i x * S.deriv₂ j y * (u*v) +
    S.deriv₂ i x * Polynomial.third S j y * v^2) -
      S.K i j ^ 2 / 2 * (48 * S.lam i * Polynomial.third S j y * (u*v) +
        24 * S.lam j * Polynomial.third S i x * v^2)

lemma third_deriv (i j : Fin k) (x y u v : ℝ) :
    HasDerivAt (fun t : ℝ => Polynomial.hessianRow S i j (x+t*u) (y+t*v) u v) (thirdRow S i j x y u v) 0 := by
  have a : HasDerivAt (fun t : ℝ => x+t*u) u 0 := by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const u).const_add x
  have b : HasDerivAt (fun t : ℝ => y+t*v) v 0 := by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add y
  have b₁ := (S.deriv₁_deriv j _).comp (0:ℝ) b
  have a₂ := (Polynomial.deriv₂_deriv S i _).comp (0:ℝ) a
  have b₂ := (Polynomial.deriv₂_deriv S j _).comp (0:ℝ) b
  have a₃ := a.const_mul (24 * S.lam i)
  have b₃ := b.const_mul (24 * S.lam j)
  have e₁ := (((a₃.mul_const u).mul b₁).add ((a₂.mul b₂).mul_const v)).const_mul (S.K i j)
  have e₂ := ((b₂.const_mul (24 * S.lam i * u)).add ((a₃.mul b₃).mul_const v)).const_mul (S.K i j ^ 2 / 2)
  have h := ((hasDerivAt_const (0:ℝ) (96 * S.lam i * S.lam j * Polynomial.cube S i j u v)).sub e₁).sub e₂
  unfold Polynomial.hessianRow
  refine h.congr_deriv ?_
  unfold thirdRow Polynomial.third
  simp only [Function.comp_apply,zero_mul,add_zero]
  ring

lemma hessian_linear (z : Fin k → ℝ) (c : Fin k → ℝ) (b : Fin k → Fin k → ℝ) (i : Fin k) :
    (∑ l, c l * Polynomial.hessian S z (b l) i) = Polynomial.hessian S z (fun a => ∑ l, c l * b l a) i := by
  unfold Polynomial.hessian Scale.single
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h (u v : ℝ) : Polynomial.hessianRow S i j (z i) (z j) u v =
      Polynomial.hessianRow S i j (z i) (z j) 1 0 * u + Polynomial.hessianRow S i j (z i) (z j) 0 1 * v := by
    unfold Polynomial.hessianRow Polynomial.cube; ring
  rw [h (∑ l, c l * b l i),Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h]
  ring

/-- Derivatives of the gradient polynomial in one mode. -/
theorem grad_modes (M : Modes' k) (i l : Fin k) (K : Ker k) (hK : ∀ i j, K j i = K i j)
    (a y : Fin k → ℝ) : let S := withKernel G κ β K hK
    let z := M.synth y
    D (axis l) (gradState G κ β M i) (a,y,K) = S.deriv₂ i (z i) * M.b l i + Polynomial.hessian S z (M.b l) i ∧
    D (axis l) (D (axis l) (gradState G κ β M i)) (a,y,K) =
      Polynomial.third S i (z i) * M.b l i ^ 2 +
        ∑ j, G.w j * thirdRow S i j (z i) (z j) (M.b l i) (M.b l j) := by
  intro S z
  let P := fun t : ℝ => S.deriv₂ i (Polynomial.line z (M.b l) t i) * M.b l i +
    Polynomial.hessian S (Polynomial.line z (M.b l) t) (M.b l) i
  have hl (t : ℝ) : gradState G κ β M i ((a,y,K) + t • axis l) =
      Polynomial.p S (Polynomial.line z (M.b l) t) i + Polynomial.r S (Polynomial.line z (M.b l) t) i := by
    have e₁ : ((a,y,K) : State (Fin k) (Ker k)) + t • axis l = (a,y + t • e l,K) := by simp [axis]
    have e₂ : M.synth (y + t • e l) = Polynomial.line z (M.b l) t := funext fun i => synth_line M y l t i
    rw [e₁]
    unfold gradState
    rw [e₂]
    exact grad_eq G κ β K hK _ i
  have h₁ (t : ℝ) : HasDerivAt (fun s : ℝ => gradState G κ β M i ((a,y,K) + s • axis l)) (P t) t := by
    simp_rw [hl]
    exact ((S.deriv₁_deriv i _).comp t (Polynomial.line_deriv z (M.b l) t i)).add
      (Polynomial.hessian_deriv S z (M.b l) t i)
  have h₂ : HasDerivAt P (Polynomial.third S i (z i) * M.b l i ^ 2 +
      ∑ j, G.w j * thirdRow S i j (z i) (z j) (M.b l i) (M.b l j)) 0 := by
    have c₁ := ((Polynomial.deriv₂_deriv S i _).comp (0:ℝ) (Polynomial.line_deriv z (M.b l) 0 i)).mul_const (M.b l i)
    have c₂ : HasDerivAt (fun t : ℝ => Polynomial.hessian S (Polynomial.line z (M.b l) t) (M.b l) i)
        (∑ j, G.w j * thirdRow S i j (z i) (z j) (M.b l i) (M.b l j)) 0 := by
      unfold Polynomial.hessian Scale.single
      exact HasDerivAt.fun_sum fun j _ => (third_deriv S i j _ _ _ _).const_mul _
    refine (c₁.add c₂).congr_deriv ?_
    simp only [Polynomial.line,zero_mul,add_zero]
    ring
  have h := second_line (grad_test G κ β M i) h₁ h₂
  refine ⟨h.1.trans ?_,h.2⟩
  have hz : Polynomial.line z (M.b l) 0 = z := by funext i; simp [Polynomial.line]
  unfold P
  rw [hz]

/-- Derivative of the gradient polynomial in the propagator. -/
theorem grad_kernel (M : Modes' k) (i : Fin k) (K c : Ker k) (a y : Fin k → ℝ) : let z := M.synth y
    D (0,0,c) (gradState G κ β M i) (a,y,K) = 12 * κ i * c i i * z i + ∑ j, G.w j *
      (96 * κ i * κ j * (-(3 * K i j ^ 2 * c i j) * z i + 3 * K i j ^ 2 * c i j * (z i - z j)) -
        (c i j * d₂ G κ β z K i * d₁ G κ β z K j + K i j * (12 * κ i * c i i) * d₁ G κ β z K j +
          K i j * d₂ G κ β z K i * (12 * κ j * c j j * z j)) -
        (K i j * c i j * d₃ κ z i * d₂ G κ β z K j + K i j ^ 2 / 2 * d₃ κ z i * (12 * κ j * c j j))) := by
  intro z
  refine (line _ (grad_test G κ β M i).diff _ _).unique ?_
  have hl (t : ℝ) : gradState G κ β M i ((a,y,K) + t • ((0:Fin k → ℝ),(0:Fin k → ℝ),c)) = grad G κ β z (K + t • c) i := by
    have e₁ : ((a,y,K) : State (Fin k) (Ker k)) + t • ((0:Fin k → ℝ),(0:Fin k → ℝ),c) = (a,y,K + t • c) := by simp
    rw [e₁]; rfl
  simp_rw [hl]
  have hk (p q : Fin k) : HasDerivAt (fun t : ℝ => (K + t • c) p q) (c p q) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (c p q)).const_add (K p q)
  have h₁ (p : Fin k) : HasDerivAt (fun t : ℝ => d₁ G κ β z (K + t • c) p) (12 * κ p * c p p * z p) 0 := by
    unfold d₁
    convert ((((((hk p p).const_sub (G.C p p)).const_mul 3).mul_const (z p)).const_sub (z p ^ 3)
      ).const_mul (4 * κ p)).add_const (2 * β p * z p) using 1
    ring
  have h₂ (p : Fin k) : HasDerivAt (fun t : ℝ => d₂ G κ β z (K + t • c) p) (12 * κ p * c p p) 0 := by
    unfold d₂
    convert ((((hk p p).const_sub (G.C p p)).const_sub (z p ^ 2)).const_mul (12 * κ p)).add_const (2 * β p) using 1
    ring
  refine (h₁ i).add (HasDerivAt.fun_sum fun j _ => HasDerivAt.const_mul _ ?_)
  have c₃ := (hk i j).pow 3
  have e₁ := (((c₃.const_sub (G.C i j ^ 3)).mul_const (z i)).add (c₃.mul_const (z i - z j))).const_mul (96 * κ i * κ j)
  have e₂ := ((hk i j).mul (h₂ i)).mul (h₁ j)
  have e₃ := ((((hk i j).pow 2).div_const 2).mul_const (d₃ κ z i)).mul (h₂ j)
  unfold rowq
  refine ((e₁.sub e₂).sub e₃).congr_deriv ?_
  simp only [zero_smul,add_zero,Pi.mul_apply,Pi.pow_apply]
  push_cast
  ring

/-- The heat equation of the gradient in one mode. -/
theorem grad_heat (M : Modes' k) (i l : Fin k) (K : Ker k) (hK : ∀ i j, K j i = K i j) (a y : Fin k → ℝ) :
    let S := withKernel G κ β K hK
    D (axis l) (D (axis l) (gradState G κ β M i)) (a,y,K) / 2 -
      D (0,0,fun p q => M.b l p * M.b l q) (gradState G κ β M i) (a,y,K) =
    S.deriv₂ i (M.synth y i) * ∑ j, G.w j * (M.b l i * M.b l j) * Polynomial.p S (M.synth y) j := by
  intro S
  rw [(grad_modes G κ β M i l K hK a y).2,grad_kernel]
  rw [add_div,Finset.sum_div,add_sub_add_comm,← Finset.sum_sub_distrib,Finset.mul_sum]
  have h0 : Polynomial.third (withKernel G κ β K hK) i (M.synth y i) * M.b l i ^ 2 / 2 -
      12 * κ i * (M.b l i * M.b l i) * M.synth y i = 0 := by
    unfold Polynomial.third withKernel; ring
  rw [h0,zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e₁ (p) : S.deriv₁ p (M.synth y p) = d₁ G κ β (M.synth y) K p := rfl
  have e₂ (p) : S.deriv₂ p (M.synth y p) = d₂ G κ β (M.synth y) K p := rfl
  unfold thirdRow Polynomial.p
  change G.w j * (-S.K i j * (24 * S.lam i * S.deriv₁ j (M.synth y j) * _ + _ * S.deriv₂ j (M.synth y j) * _ +
    S.deriv₂ i (M.synth y i) * _ * _) - _) / 2 - _ = _
  rw [e₁,e₂,e₂]
  unfold Polynomial.third d₃ S withKernel
  unfold d₂
  ring

end Ordered.Profile.Built.FlowSite
end
