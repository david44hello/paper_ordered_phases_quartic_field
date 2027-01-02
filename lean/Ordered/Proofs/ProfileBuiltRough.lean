-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRoughPath
public import Ordered.Proofs.ProfileBuiltRoughIncrement

/-! Moments (cr:rough), localized increments (cr:Xi) on the segment
between the Gaussian and the interacting path, and the moments of the drift.
The constants depend on c only. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.RoughPath
open Collars Thermal

variable {k : ℕ} {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}
  {κ β a v : Fin k → ℝ} {A₀ M A c : ℝ}

/-- The constants of the path estimates. The term of order zero also bounds the increments. -/
def roughConst (c : ℝ) (q : ℕ) : ℝ :=
  70*|c| + ((normalMoment q + pathConst q) + 2^q*(pathConst q + (1+momentConst q))) * (43*|c|)^q

theorem roughConst_ge (hc : 1 ≤ c) (q : ℕ) :
    70*c ≤ roughConst c q ∧ (normalMoment q + pathConst q) * (43*c)^q ≤ roughConst c q ∧
      (2^q*(pathConst q + (1+momentConst q))) * (43*c)^q ≤ roughConst c q := by
  have h₀ : |c| = c := abs_of_nonneg (by linarith)
  have h₁ := normalMoment_nonneg q
  have h₂ := pathConst_nonneg q
  have h₃ := (momentConst_pos q).le
  have h₄ : 0 ≤ (normalMoment q + pathConst q) * (43*c)^q := by positivity
  have h₅ : 0 ≤ (2^q*(pathConst q + (1+momentConst q))) * (43*c)^q := by positivity
  rw [roughConst,h₀,add_mul]
  refine ⟨?_,?_,?_⟩ <;> linarith

section Increments
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The localized increment functional. -/
def jump (G : Collars.Grid (Fin k)) (T : ℝ → Fin k → Fin k → ℝ) (v : Fin k → ℝ) (P : Measure Ω)
    (M s : ℝ) (x : Ω → Fin k → ℝ) : ℝ :=
  M⁻¹ * ∑ i, ∑ j, G.w i * G.w j * v i * T s i j * ∫ z, (x z i - x z j)^2 ∂P

theorem jump_eq {x : Ω → Fin k → ℝ} (hx : ∀ i, MemLp (fun z => x z i) 2 P) (M s : ℝ) :
    jump G T v P M s x = M⁻¹ * ∑ i, ∑ j, G.w i * G.w j * v i * T s i j *
      ((∫ z, x z i*x z i ∂P) + (∫ z, x z j*x z j ∂P) - 2*∫ z, x z i*x z j ∂P) := by
  unfold jump
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have h (i j) : Integrable (fun z => x z i*x z j) P := (hx i).integrable_mul (hx j)
  have e₁ := integral_add (h i i) (h j j)
  have e₂ := integral_sub ((h i i).add (h j j)) ((h i j).const_mul 2)
  have e₃ : (∫ z, (x z i-x z j)^2 ∂P) =
      ∫ z, ((fun z => x z i*x z i) + fun z => x z j*x z j) z - 2*(x z i*x z j) ∂P :=
    integral_congr_ae (ae_of_all _ fun z => by simp only [Pi.add_apply]; ring)
  rw [e₃,e₂,integral_const_mul]
  exact congrArg (· - _) e₁

theorem jump_segment (hs : Setting G L T κ β a v A₀ M A c) {x y : Ω → Fin k → ℝ}
    (hx : ∀ i, MemLp (fun z => x z i) 2 P) (hy : ∀ i, MemLp (fun z => y z i) 2 P)
    {s u : ℝ} (h0 : 0 ≤ s) (hu : u ∈ Icc (0:ℝ) 1) :
    jump G T v P M s (fun z i => y z i + u*(x z i-y z i)) ≤
      (1-u)*jump G T v P M s y + u*jump G T v P M s x := by
  have he : (1-u)*jump G T v P M s y + u*jump G T v P M s x =
      M⁻¹ * ∑ i, ∑ j, G.w i * G.w j * v i * T s i j *
        ((1-u)*(∫ z, (y z i-y z j)^2 ∂P) + u*∫ z, (x z i-x z j)^2 ∂P) := by
    unfold jump
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    (inv_nonneg.mpr hs.weight.mass_pos.le)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (mul_nonneg (hs.heat.hω i).le
    (hs.heat.hω j).le) (hs.weight.positive i).1.le) (hs.heat.nonneg s h0 i j))
  have i₁ := (((hy i).sub (hy j)).integrable_sq).const_mul (1-u)
  have i₂ := (((hx i).sub (hx j)).integrable_sq).const_mul u
  rw [← integral_const_mul,← integral_const_mul]
  refine le_trans ?_ (integral_add i₁ i₂).le
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (i₁.add i₂)
    (ae_of_all _ fun z => ?_)
  simp only [Pi.sub_apply]
  nlinarith [mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
    (sq_nonneg ((x z i-x z j)-(y z i-y z j)))]

end Increments

section Main
variable (hs : Setting G L T κ β a v A₀ M A c) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  (F : Flow G hs.heat κ β Ω P)
include hs

theorem path_jump {t s : ℝ} (ht : 1 ≤ t) (h0 : 0 < s) :
    jump G T v P M s (F.X t) ≤ 70*c * Real.exp (s/8) * √t * min 1 √(s*t) := by
  obtain ⟨hX,hV⟩ := path_tame hs F ht
  rw [jump_eq fun i => (hX i).memLp]
  exact increments hs.heat hs.heat_le (constant_ge hs) hs.weight ht h0
    (V := fun i j => ∫ z, F.X t z i*F.X t z j ∂P) (error_le hs)
    (fun i j => integral_congr_ae (ae_of_all _ fun z => mul_comm _ _))
    (fun i => integral_nonneg fun z => mul_self_nonneg _) hV

theorem gaussian_jump {t s : ℝ} (ht : 1 ≤ t) (h0 : 0 < s) :
    jump G T v P M s (F.Y t) ≤ 70*c * Real.exp (s/8) * √t * min 1 √(s*t) := by
  have hc := constant_ge hs
  rw [jump_eq fun i => (gaussian_path hs F ht i).memLp]
  refine increments hs.heat hs.heat_le hc hs.weight ht h0
    (V := fun i j => ∫ z, F.Y t z i*F.Y t z j ∂P) (E := fun _ _ => 0)
    (fun i j => by rw [abs_zero]; linarith)
    (fun i j => integral_congr_ae (ae_of_all _ fun z => mul_comm _ _))
    (fun i => integral_nonneg fun z => mul_self_nonneg _) fun i j => ?_
  rw [(normal hs F ht).2.2 i j,hs.free]
  simp [kComp]

theorem main {t : ℝ} (ht : 1 ≤ t) :
    (∀ u ∈ Icc (0:ℝ) 1, Rough G T v P M t (roughConst c)
        (fun x i => F.Y t x i + u*(F.X t x i - F.Y t x i))) ∧
      ∀ (q : ℕ) i, Integrable (fun x => |∑ j, G.w j * square G T t i j * F.g t x j|^q) P ∧
        (∫ x, |∑ j, G.w j * square G T t i j * F.g t x j|^q ∂P) ≤
          roughConst c q * t^(-3*(q:ℝ)/4) := by
  have hc := constant_ge hs
  obtain ⟨hb,h4,_,hq₁,hq₂⟩ := quarter ht
  have hb0 : 0 < t^(1/4:ℝ) := zero_lt_one.trans_le hb
  have hX := (path_tame hs F ht).1
  have hY := gaussian_path hs F ht
  constructor
  · intro u hu
    have hS (i) := (hY i).segment (hX i) hu
    refine ⟨fun i => (hS i).1,fun q i => ⟨((hS i).2 q).1,((hS i).2 q).2.trans ?_⟩,fun s h0 => ?_⟩
    · rw [hq₁,mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (roughConst_ge hc q).2.1 (by positivity)
    · refine (jump_segment hs (fun i => (hX i).memLp) (fun i => (hY i).memLp) h0.le hu).trans ?_
      have h₁ := mul_le_mul_of_nonneg_left (gaussian_jump hs F ht h0) (sub_nonneg.mpr hu.2)
      have h₂ := mul_le_mul_of_nonneg_left (path_jump hs F ht h0) hu.1
      have h₃ : 0 ≤ Real.exp (s/8) * √t * min 1 √(s*t) := by positivity
      have h₄ := mul_le_mul_of_nonneg_right (roughConst_ge hc 0).1 h₃
      linarith
  · intro q i
    have h := (drift_tame hs F ht i).2 q
    refine ⟨h.1,h.2.trans ?_⟩
    rw [hq₂,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (roughConst_ge hc q).2.2 (by positivity)

end Main

end Ordered.Profile.Built.RoughPath
end
