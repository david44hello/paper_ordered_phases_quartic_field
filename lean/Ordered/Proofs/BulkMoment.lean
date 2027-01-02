-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkFour
public import Ordered.Proofs.BulkLimit

/-! A polynomial one-site tail estimate from the diagonal alone.
This suffices because there are only O(h⁻³) cut sites at fixed geometry.
All constants here disappear before increasing R. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk
open LatticeGibbs.Quartic

namespace Four

/-- After grouping the copies in two pairs, bound all mixed terms by
products of a sixth and a second power from different copies. -/
lemma mixed_bound {A B P Q : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hp' : P ≤ A^2) (hq' : Q ≤ B^2) :
    (A+B)^2 * (8*P + 8*Q + 4*A*B) ≤
      16*(A^2*P + B^2*Q) + 24*(A^3*B + A*B^3) := by
  have h : (A+B)^2 ≤ 2*(A^2+B^2) := by nlinarith [sq_nonneg (A-B)]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 8*P + 8*Q + 4*A*B)).trans ?_
  linear_combination 16 * B^2 * hp' + 16 * A^2 * hq' + 16 * A * B * sq_nonneg (A-B)

lemma pair_bound (a b : ℝ) :
    (a^2+b^2)^2 * (a^2*b^2) ≤ 2*(a^6*b^2 + a^2*b^6) ∧
    (a^2+b^2)^3 ≤ 4*(a^6+b^6) := by
  constructor
  · linear_combination a^2 * b^2 * sq_nonneg (a^2-b^2)
  · linear_combination 3 * (a^2+b^2) * sq_nonneg (a^2-b^2)

def mixed (a b c d : ℝ) :=
  32 * ((a^6*b^2 + a^2*b^6) + (c^6*d^2 + c^2*d^6)) +
  96 * ((a^6+b^6)*(c^2+d^2) + (a^2+b^2)*(c^6+d^6)) - a^8

lemma mark_bound (x : Row) :
    16 * mass (reflect x)^2 * mark (reflect x) ≤ mixed (x 0) (x 1) (x 2) (x 3) := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let A := a^2 + b^2
  let B := c^2 + d^2
  let P := a^2*b^2
  let Q := c^2*d^2
  have hp : P ≤ A^2 := by unfold P A; nlinarith [sq_nonneg (a*b)]
  have hq : Q ≤ B^2 := by unfold Q B; nlinarith [sq_nonneg (c*d)]
  have hmark : 16 * mark (reflect x) ≤ -(A+B)^2 + (8*P + 8*Q + 4*A*B) := by
    simp only [A,B,P,Q,a,b,c,d,mark,reflect,LinearMap.coe_mk,AddHom.coe_mk]
    linear_combination 4 * sq_nonneg (x 0*x 1 - x 2*x 3)
  have hm : mass (reflect x) = A+B := by rw [mass_reflect]; unfold mass A B a b c d; ring
  have ha : a^8 ≤ (A+B)^4 := by
    rw [show 8 = 2*4 by rfl, pow_mul]
    refine pow_le_pow_left₀ (sq_nonneg a) ?_ 4
    unfold A B
    linarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  rw [hm,mul_comm 16,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hmark (sq_nonneg _)).trans ?_
  have ht := mixed_bound (by unfold A; positivity) (by unfold B; positivity)
    (by unfold P; positivity) (by unfold Q; positivity) hp hq
  have hv : A^2*P ≤ 2*(a^6*b^2 + a^2*b^6) := (pair_bound a b).1
  have hw : B^2*Q ≤ 2*(c^6*d^2 + c^2*d^6) := (pair_bound c d).1
  have hu : A^3*B ≤ 4*(a^6+b^6)*B :=
    mul_le_mul_of_nonneg_right (pair_bound a b).2 (by unfold B; positivity)
  have hz : A*B^3 ≤ A*(4*(c^6+d^6)) :=
    mul_le_mul_of_nonneg_left (pair_bound c d).2 (by unfold A; positivity)
  change _ ≤ 32 * ((a^6*b^2 + a^2*b^6) + (c^6*d^2 + c^2*d^6)) +
    96 * ((a^6+b^6)*B + A*(c^6+d^6)) - a^8
  linear_combination ht + ha + 16 * hv + 16 * hw + 24 * hu + 24 * hz

section Product

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {f g : Ω → ℝ} {a b : ℝ}

def Value (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) := Integrable f μ ∧ (∫ x, f x ∂μ) = a

lemma Value.add (h : Value μ f a) (k : Value μ g b) :
    Value μ (fun x => f x + g x) (a+b) := by
  exact ⟨h.1.add k.1,by rw [integral_add h.1 k.1,h.2,k.2]⟩

lemma Value.sub (h : Value μ f a) (k : Value μ g b) :
    Value μ (fun x => f x - g x) (a-b) := by
  exact ⟨h.1.sub k.1,by rw [integral_sub h.1 k.1,h.2,k.2]⟩

lemma Value.scale (h : Value μ f a) (c : ℝ) :
    Value μ (fun x => c * f x) (c*a) :=
  ⟨h.1.const_mul c,by rw [integral_const_mul,h.2]⟩

variable [IsProbabilityMeasure μ]

lemma Value.left (h : Value μ f a) : Value (μ.prod μ) (fun x => f x.1) a :=
  ⟨h.1.comp_fst μ,by rw [integral_fun_fst,probReal_univ,one_smul,h.2]⟩

lemma Value.right (h : Value μ f a) : Value (μ.prod μ) (fun x => f x.2) a :=
  ⟨h.1.comp_snd μ,by rw [integral_fun_snd,probReal_univ,one_smul,h.2]⟩

lemma Value.tensor (h : Value μ f a) (k : Value μ g b) :
    Value (μ.prod μ) (fun x => f x.1 * g x.2) (a*b) :=
  ⟨h.1.mul_prod k.1,by rw [integral_prod_mul,h.2,k.2]⟩

lemma mixed_value {x : Ω → ℝ} {d : ℝ}
    (h₂ : Value μ (fun ω => x ω ^ 2) a)
    (h₆ : Value μ (fun ω => x ω ^ 6) b)
    (h₈ : Value μ (fun ω => x ω ^ 8) d) :
    Value ((μ.prod μ).prod (μ.prod μ))
      (fun z => mixed (x z.1.1) (x z.1.2) (x z.2.1) (x z.2.2)) (896*a*b-d) := by
  have h := (h₆.tensor h₂).add (h₂.tensor h₆)
  have u := h₆.left.add h₆.right
  have v := h₂.left.add h₂.right
  have he := (((h.left.add h.right).scale 32).add
    (((u.tensor v).add (v.tensor u)).scale 96)).sub h₈.left.left
  exact ⟨he.1,he.2.trans (by ring)⟩

lemma absorb {x : Ω → ℝ} {d : ℝ}
    (h₂ : Value μ (fun ω => x ω ^ 2) a)
    (h₆ : Value μ (fun ω => x ω ^ 6) b)
    (h₈ : Value μ (fun ω => x ω ^ 8) d) (h : 0 ≤ 896*a*b-d) :
    d ≤ (1792*a)^4 := by
  have ha : 0 ≤ a := h₂.2 ▸ integral_nonneg (fun ω => sq_nonneg (x ω))
  have he (ω) : (1792*a) * x ω ^ 6 ≤ x ω ^ 8 + (1792*a)^4 := by
    rcases le_total (1792*a) (x ω ^ 2) with hu|hu
    · exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ x ω ^ 6)).trans
        (by nlinarith [show x ω ^ 2 * x ω ^ 6 = x ω ^ 8 by ring,pow_nonneg ha 4])
    · have hk := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 3)
        (by positivity : 0 ≤ 1792*a)
      rw [← pow_mul] at hk
      exact hk.trans (by nlinarith [show 0 ≤ x ω ^ 8 by positivity])
  have hh := integral_mono (h₆.1.const_mul (1792*a)) (h₈.1.add (integrable_const _)) he
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add h₈.1 (integrable_const _),integral_const,
    probReal_univ,one_smul,h₆.2,h₈.2] at hh
  linarith only [h,hh]

end Product

/-- A one-site eighth moment estimate independent of the size and
geometry of the ferromagnet and of the onsite quadratic coefficients. -/
theorem eighth {I : Type} [Fintype I] (J : I → I → ℝ) (r l : I → ℝ)
    (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i) (i : I) :
    let μ := gibbsMeasure J 0 r l
    (∫ φ, (φ i)^8 ∂μ) ≤ (1792 * ∫ φ, (φ i)^2 ∂μ)^4 := by
  let μ := gibbsMeasure J 0 r l
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure J 0 r l hl
  have hv (k : ℕ) : Value μ (fun φ => (φ i)^k) (∫ φ, (φ i)^k ∂μ) := by
    refine ⟨?_,rfl⟩
    simpa using integrable_coordProd J 0 r l hl (Finset.range k) (fun _ => i)
  have he := mixed_value (μ := μ) (x := fun φ : I → ℝ => φ i) (hv 2) (hv 6) (hv 8)
  refine absorb (μ := μ) (x := fun φ : I → ℝ => φ i) (hv 2) (hv 6) (hv 8) ?_
  refine le_trans ?_ he.2.le
  exact integral_lower J r l hj hl i
    (F := fun z => mixed (z.1.1 i) (z.1.2 i) (z.2.1 i) (z.2.2 i)) he.1
    (fun z => mark_bound (row z i))

end Four

variable {n : ℕ} {R C : ℝ} {p : Parameters} {D : Finset Site}

/-- The diagonal of the actual interacting law, restricted to the window
and pin layer. The constant may depend on the fixed geometry. -/
def Graph.Diagonal (g : Graph p n D) (C : ℝ) : Prop :=
  ∀ i, g.localSite i → (∫ φ, (φ i)^2 ∂g.law.toMeasure) ≤ C / mesh n

def Graph.Ferromagnetic (g : Graph p n D) : Prop :=
  g.h = 0 ∧ ∀ i j, 0 ≤ g.J i j

theorem Graph.eighth_of_diagonal (g : Graph p n D) (hf : g.Ferromagnetic)
    (hd : g.Diagonal C) : g.Eighth ((1792*C)^4) := by
  intro i hi
  have he : g.law.toMeasure = gibbsMeasure g.J 0 g.r g.l := by
    change gibbsMeasure g.J g.h g.r g.l = _
    rw [hf.1]
  have hx := Four.eighth g.J g.r g.l hf.2 g.pos i
  dsimp only at hx
  rw [← he] at hx
  refine hx.trans ((pow_le_pow_left₀ (mul_nonneg (by norm_num)
    (integral_nonneg fun _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_left (hd i hi) (by norm_num : (0:ℝ) ≤ 1792)) 4).trans_eq ?_)
  rw [← mul_div_assoc,div_pow]

/-- Uniformity is along this sequence only. All nonlinear estimates in the
cut removal have now been reduced to a diagonal estimate. -/
def Sequence.Diagonal (a : Sequence p R) : Prop :=
  ∃ C, ∀ᶠ j in atTop, (a.graph j).Ferromagnetic ∧ (a.graph j).Diagonal C

theorem Sequence.moments_of_diagonal (a : Sequence p R) (hd : a.Diagonal) : a.Moments := by
  obtain ⟨C,h⟩ := hd
  exact ⟨(1792*C)^4,by positivity,h.mono fun j hj =>
    (a.graph j).eighth_of_diagonal hj.1 hj.2⟩


end Ordered.Bulk
end
