-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesSites

/-!
# Independence of the finite cutoff increments
Disjoint supports
of mode coefficients make the characteristic function factor exactly,
including when the longitude cutoffs have saturated the finite grid.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Finset Thermal MeasureTheory ProbabilityTheory

namespace Modes

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    {w : I → ℝ} {L : I → I → ℝ} {d : K → ℝ} (A : Modes w L d)

theorem add_test (a b : K → ℝ) (x : I → ℝ) :
    A.test (a+b) x = A.test a x + A.test b x := by
  simp only [test,Pi.add_apply,add_mul,sum_add_distrib]

theorem sub_test (a b : K → ℝ) (x : I → ℝ) :
    A.test (a-b) x = A.test a x - A.test b x := by
  simp only [test,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem scale_test (c : ℝ) (a : K → ℝ) (x : I → ℝ) :
    A.test (c • a) x = c * A.test a x := by
  simp only [test,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

theorem char_test (a : K → ℝ) :
    charFun ((freeLaw w L).map (A.test a)) 1 =
      Complex.exp (-(((∑ k, a k ^ 2 / d k : ℝ) : ℂ)) / 2) := by
  obtain ⟨q,hq,hl⟩ := A.test_law a
  rw [hl.map_eq, charFun_gaussianReal, ← hq]
  simp [neg_div]

theorem char_split {a b : K → ℝ} (hs : ∀ k, a k = 0 ∨ b k = 0) :
    charFun ((freeLaw w L).map (A.test (a+b))) 1 =
      charFun ((freeLaw w L).map (A.test a)) 1 * charFun ((freeLaw w L).map (A.test b)) 1 := by
  have he : ∑ k, (a+b) k ^ 2 / d k = ∑ k, a k ^ 2 / d k + ∑ k, b k ^ 2 / d k := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rcases hs k with h | h <;> simp [h]
  rw [A.char_test,A.char_test,A.char_test,← Complex.exp_add,he,Complex.ofReal_add]
  congr 1
  ring

theorem independent {a b c : K → ℝ} (hs : ∀ k, a k = 0 ∨ (b k = 0 ∧ c k = 0)) :
    IndepFun (A.test a) (fun z => (A.test b z,A.test c z)) (freeLaw w L) := by
  let _ := probability A.norm_pos
  have h1 := (A.test_cont a).measurable
  have h2 := (A.test_cont b).measurable.prodMk (A.test_cont c).measurable
  apply (indepFun_iff_charFunDual_prod h1.aemeasurable h2.aemeasurable).mpr
  intro F
  let f := F.comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))
  let g := F.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  let a' := f 1 • a
  let b' := g (1,0) • b + g (0,1) • c
  have he (k : K) : a' k = 0 ∨ b' k = 0 := by
    rcases hs k with h | ⟨h,h'⟩
    · left; simp [a',h]
    · right; simp [b',h,h']
  have hx (x : ℝ) : f x = f 1 * x := by
    have h := map_smul f x (1:ℝ)
    simpa [smul_eq_mul,mul_comm] using h
  have hy (x y : ℝ) : g (x,y) = g (1,0)*x + g (0,1)*y := by
    rw [show (x,y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) by ext <;> simp,
      map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  have ex : f ∘ A.test a = A.test a' := by
    funext z
    unfold a'
    rw [Function.comp_apply,hx,A.scale_test]
  have ey : g ∘ (fun z => (A.test b z,A.test c z)) = A.test b' := by
    funext z
    unfold b'
    rw [Function.comp_apply,hy,A.add_test,A.scale_test,A.scale_test]
  have ez : F ∘ (fun z => (A.test a z,A.test b z,A.test c z)) = A.test (a'+b') := by
    funext z
    rw [A.add_test,← ex,← ey]
    simp only [Function.comp_apply,f,g]
    exact (F.comp_inl_add_comp_inr ..).symm
  change _ = charFunDual _ f * charFunDual _ g
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    charFunDual_eq_charFun_map_one,Measure.map_map F.measurable (h1.prodMk h2),
    Measure.map_map f.measurable h1,Measure.map_map g.measurable h2,ex,ey,ez]
  exact A.char_split he

end Modes

namespace Model

variable {n N : ℕ} {R b : ℝ} (P : Model n R b) (g : Grid b R) [NeZero N]

theorem increment {l r : ℕ} (hl : l ≤ r) (s : ℝ) :
    (P.sites g N s r).IncrementIndependent (P.sites g N s l) := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  let A := P.modes g N
  intro t u
  let x := location g N (label g N t)
  let y := location g N (label g N u)
  let a := P.masked g r x
  let b' := P.masked g l x
  let c := P.masked g l y
  have h (k) : (a-b') k = 0 ∨ b' k = 0 ∧ c k = 0 := by
    by_cases he : k.1.1.valMinAbs ∈ low l
    · have he' : k.1.1.valMinAbs ∈ low r := mem_low.mpr ((mem_low.mp he).trans (by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 16) hl))
      left
      simp only [a,b',Pi.sub_apply,masked,ite_eq_left he,ite_eq_left he',sub_self]
    · right
      simp only [b',c,masked,ite_eq_right he,and_self]
  have hh := A.independent h
  have he : A.test (a-b') = (fun z => A.test a z - A.test b' z) :=
    funext fun z => A.sub_test a b' z
  rw [he] at hh
  exact hh

end Model

end Ordered.RingModes
