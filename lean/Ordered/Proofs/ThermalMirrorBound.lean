-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalMirror
public import Ordered.Proofs.TimeWalkStrip

/-! Cauchy–Schwarz under reflection in the two boundary planes. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Ordered.ThermalTrace
open Thermal

variable {I : Type} [Fintype I] [DecidableEq I] {m N : ℕ} [NeZero N]
  {ε : ℝ} {w lam : I → ℝ} {L : I → I → ℝ} (a : TimeAction N ε w lam L) (r : I → ℝ)

theorem cauchy (hN : N = m+1+(m+1)) (F G : Action.Test I m)
    (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G))
    (h₁ : MemLp (front (N := N) F) 2 (system a r).law)
    (h₂ : MemLp (rear (N := N) F) 2 (system a r).law)
    (h₃ : MemLp (front (N := N) G) 2 (system a r).law)
    (h₄ : MemLp (rear (N := N) G) 2 (system a r).law) :
    let μ := (system a r).law
    (∫ X, front F X * rear G X ∂μ)^2 ≤
      (∫ X, front F X * rear F X ∂μ) * ∫ X, front G X * rear G X ∂μ := by
  intro μ
  apply polynomial (positive a r hN F hf) (positive a r hN G hg)
  intro t
  let Q : Action.Test I m := fun p v => F p v + t * G p v
  have hq : Measurable (Function.uncurry Q) := hf.add (hg.const_mul _)
  have hp := positive a r hN Q hq
  let cross := fun X : ZMod N × I → ℝ => front F X * rear G X + front G X * rear F X
  have hi : Integrable (fun X => front F X * rear F X) μ := h₁.integrable_mul h₂
  have hj : Integrable (fun X => front G X * rear G X) μ := h₃.integrable_mul h₄
  have hu : Integrable (fun X => front F X * rear G X) μ := h₁.integrable_mul h₄
  have hv : Integrable (fun X => front G X * rear F X) μ := h₃.integrable_mul h₂
  have hk : Integrable cross μ := hu.add hv
  have hl : Integrable (fun X => front F X * rear F X + t * cross X) μ :=
    hi.add (hk.const_mul _)
  have he (X : ZMod N × I → ℝ) : front Q X * rear Q X =
      front F X * rear F X + t * cross X + t^2 * (front G X * rear G X) := by
    unfold Q cross front rear; ring
  simp_rw [he] at hp
  rw [integral_add hl (hj.const_mul _),integral_add hi (hk.const_mul _),
    integral_const_mul, integral_const_mul] at hp
  unfold cross at hp
  rw [integral_add hu hv,← exchange a r hN F G hf hg] at hp
  convert hp using 1
  ring

def point (j : Fin m) (i : I) : Action.Test I m := fun _ u => u j i

def plane (R : Pair I → Slice I) (b : I → ℝ) : Action.Test I m :=
  fun p _ => ∑ i, b i * R p i

theorem reflected (hN : N = m+1+(m+1)) (j : Fin m) (i : I) (R : Pair I → Slice I)
    (hR : Measurable R) (e : I → ZMod N × I)
    (he : ∀ (X : ZMod N × I → ℝ) k, R (endpoints (m+1) X) k = X (e k)) :
    (system a r).reflects (TimeWalk.embedT N (M := m+1) j,i)
      ((((m+1)+(j.rev.val+1):ℕ):ZMod N),i) e := by
  intro b _
  let F := point j i
  let G : Action.Test I m := plane R b
  have hf : Measurable (Function.uncurry F) := by unfold F point Function.uncurry; fun_prop
  have hg : Measurable (Function.uncurry G) := by unfold G plane Function.uncurry; fun_prop
  have hx : front F = fun X : ZMod N × I → ℝ => X (TimeWalk.embedT N (M := m+1) j,i) := by
    ext X; simp [front,F,point,inside,TimeWalk.embedT]
  have hy : rear F = fun X : ZMod N × I → ℝ => X ((((m+1)+(j.rev.val+1):ℕ):ZMod N),i) := rfl
  have hu : front G = Prediction.linear (fun k (X : ZMod N × I → ℝ) => X (e k)) b := by
    ext X; simp [front,G,plane,Prediction.linear,he]
  have hv : rear (N := N) G = front G := rfl
  have h := cauchy a r hN F G hf hg
  rw [hx,hy,hv,hu] at h
  have hp := (system a r).positive
  have hb : MemLp (Prediction.linear (fun k (X : ZMod N × I → ℝ) => X (e k)) b)
      2 (system a r).law := Prediction.face_lp _ _ hp e b
  have hc := h (Prediction.coordinate _ _ hp _) (Prediction.coordinate _ _ hp _) hb hb
  rw [(system a r).pair_eq]
  simpa only [sq] using! hc

end Ordered.ThermalTrace
end
