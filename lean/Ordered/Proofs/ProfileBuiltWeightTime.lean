-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! The localization weight as a smooth function on the time circle. Both strips are zeros of the sine with half the period. The powers are slow for the second difference, and the sum over the circle has a numerical bound. -/
@[expose] public section
noncomputable section
open Real Set
namespace Ordered.Profile.Built.WeightTime

def norm1 (x : ℝ) := √(1+x^2)

theorem norm1_sq (x : ℝ) : norm1 x^2 = 1+x^2 := sq_sqrt (by positivity)
theorem norm1_one (x : ℝ) : 1 ≤ norm1 x := by
  rw [norm1,Real.one_le_sqrt]
  linarith [sq_nonneg x]
theorem norm1_abs (x : ℝ) : |x| ≤ norm1 x := by
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (by linarith)
theorem norm1_upper (x : ℝ) : norm1 x ≤ 1+|x| := by
  rw [norm1,sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg x,sq_abs x]

/-- First order expansion, with a remainder between 0 and u²/2. -/
theorem norm1_taylor (x u : ℝ) :
    0 ≤ norm1 (x+u) - norm1 x - x/norm1 x*u ∧ norm1 (x+u) - norm1 x - x/norm1 x*u ≤ u^2/2 := by
  have h₁ := norm1_sq (x+u)
  have h₂ := norm1_sq x
  have h₃ := norm1_one (x+u)
  have h₄ := norm1_one x
  set A := norm1 (x+u)
  set B := norm1 x
  have hB : 0 < B := by linarith
  have he : A - B - x/B*u = (A*B - (1+x*(x+u)))/B := by
    field_simp
    linarith
  have hu : A*B ≤ 1+x*(x+u)+u^2/2 := by nlinarith [sq_nonneg (A-B)]
  have hl : 1+x*(x+u) ≤ A*B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,h₁,h₂]
    nlinarith [sq_nonneg u]
  rw [he]
  refine ⟨div_nonneg (by linarith) hB.le,?_⟩
  rw [div_le_iff₀ hB]
  nlinarith [sq_nonneg u]

theorem norm1_lip (x y : ℝ) : |norm1 x - norm1 y| ≤ |x-y| := by
  have h₁ := norm1_sq x
  have h₂ := norm1_sq y
  have h₃ := norm1_one x
  have h₄ := norm1_one y
  have h₅ := norm1_abs x
  have h₆ := norm1_abs y
  have hs : 0 < norm1 x + norm1 y := by linarith
  have he : (norm1 x - norm1 y)*(norm1 x + norm1 y) = (x-y)*(x+y) := by linarith
  have ha := congrArg abs he
  rw [abs_mul,abs_mul,abs_of_pos hs] at ha
  have hx : |x+y| ≤ norm1 x + norm1 y := (abs_add_le _ _).trans (add_le_add h₅ h₆)
  exact le_of_mul_le_mul_right (ha.le.trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _))) hs

variable (a κ : ℝ)

/-- A smooth distance to the zeros of the sine. -/
def dist (t : ℝ) := norm1 (a * sin (t/a))
def weight (t : ℝ) := exp (-(κ*dist a t))

variable {a κ}

theorem dist_lip (ha : 0 < a) (s t : ℝ) : |dist a s - dist a t| ≤ |s-t| := by
  refine (norm1_lip _ _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos ha]
  have h : |sin (s/a) - sin (t/a)| ≤ |s/a-t/a| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (s/a) (t/a)
  refine (mul_le_mul_of_nonneg_left h ha.le).trans_eq ?_
  rw [← sub_div,abs_div,abs_of_pos ha]
  field_simp

theorem dist_second (ha : 1 ≤ a) (t ε : ℝ) :
    |dist a (t+ε) + dist a (t-ε) - 2*dist a t| ≤ 2*ε^2 := by
  have ha' : 0 < a := by linarith
  let s := a*sin (t/a)
  let u := a*sin ((t+ε)/a) - s
  let v := a*sin ((t-ε)/a) - s
  have hu : |u| ≤ |ε| := by
    unfold u s
    rw [← mul_sub,abs_mul,abs_of_pos ha']
    have h : |sin ((t+ε)/a) - sin (t/a)| ≤ |(t+ε)/a-t/a| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul ((t+ε)/a) (t/a)
    refine (mul_le_mul_of_nonneg_left h ha'.le).trans_eq ?_
    rw [← sub_div,abs_div,abs_of_pos ha',add_sub_cancel_left]
    field_simp
  have hv : |v| ≤ |ε| := by
    unfold v s
    rw [← mul_sub,abs_mul,abs_of_pos ha']
    have h : |sin ((t-ε)/a) - sin (t/a)| ≤ |(t-ε)/a-t/a| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul ((t-ε)/a) (t/a)
    refine (mul_le_mul_of_nonneg_left h ha'.le).trans_eq ?_
    rw [← sub_div,abs_div,abs_of_pos ha',sub_sub_cancel_left,abs_neg]
    field_simp
  have hsum : u+v = -(2*s*(1-cos (ε/a))) := by
    unfold u v s
    rw [add_div,sub_div,sin_add,sin_sub]
    ring
  have hs : |s| ≤ a := by
    unfold s
    rw [abs_mul,abs_of_pos ha']
    exact mul_le_of_le_one_right ha'.le (abs_sin_le_one _)
  have hc₁ : 0 ≤ 1-cos (ε/a) := by linarith [cos_le_one (ε/a)]
  have hc₂ : 1-cos (ε/a) ≤ (ε/a)^2/2 := by linarith [one_sub_sq_div_two_le_cos (x := ε/a)]
  have huv : |u+v| ≤ ε^2 := by
    rw [hsum,abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg hc₁]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hc₂ hc₁ (by positivity)).trans ?_
    have : 2*a*((ε/a)^2/2) = ε^2/a := by field_simp
    rw [this]
    exact div_le_self (sq_nonneg _) ha
  obtain ⟨h₁,h₂⟩ := norm1_taylor s u
  obtain ⟨h₃,h₄⟩ := norm1_taylor s v
  have hu2 : u^2 ≤ ε^2 := sq_le_sq.mpr hu
  have hv2 : v^2 ≤ ε^2 := sq_le_sq.mpr hv
  have hq : |s/norm1 s*(u+v)| ≤ ε^2 := by
    have hn := norm1_one s
    rw [abs_mul,abs_div,abs_of_pos (by linarith : 0 < norm1 s)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans huv
    exact (div_le_one (by linarith)).mpr (norm1_abs s)
  have e₁ : dist a (t+ε) = norm1 (s+u) := by unfold dist u; congr 1; ring
  have e₂ : dist a (t-ε) = norm1 (s+v) := by unfold dist v; congr 1; ring
  have e₃ : dist a t = norm1 s := rfl
  rw [e₁,e₂,e₃]
  obtain ⟨h₅,h₆⟩ := abs_le.mp hq
  have hr : s/norm1 s*(u+v) = s/norm1 s*u + s/norm1 s*v := by ring
  rw [abs_le]
  constructor <;> linarith

/-- Any power c with |c| ≤ 1/20 is slow. -/
theorem slow (ha : 1 ≤ a) {c ε : ℝ} (hc : |c| ≤ 1/20) (h₀ : 0 < ε) (h₁ : ε ≤ 1) (t : ℝ) :
    |(2*exp (c*dist a t) - exp (c*dist a (t+ε)) - exp (c*dist a (t-ε)))/ε^2| ≤
      exp (c*dist a t)/8 := by
  have ha' : 0 < a := by linarith
  have hd := dist_second ha t ε
  have hp := dist_lip ha' (t+ε) t
  have hm := dist_lip ha' (t-ε) t
  rw [add_sub_cancel_left,abs_of_pos h₀] at hp
  rw [sub_sub_cancel_left,abs_neg,abs_of_pos h₀] at hm
  let x := c*(dist a (t+ε) - dist a t)
  let y := c*(dist a (t-ε) - dist a t)
  have hx : |x| ≤ ε/20 := by
    unfold x
    rw [abs_mul]
    refine (mul_le_mul hc hp (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hy : |y| ≤ ε/20 := by
    unfold y
    rw [abs_mul]
    refine (mul_le_mul hc hm (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hxy : |x+y| ≤ ε^2/10 := by
    have : x+y = c*(dist a (t+ε) + dist a (t-ε) - 2*dist a t) := by unfold x y; ring
    rw [this,abs_mul]
    refine (mul_le_mul hc hd (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have ex := Real.abs_exp_sub_one_sub_id_le (x := x) (by linarith)
  have ey := Real.abs_exp_sub_one_sub_id_le (x := y) (by linarith)
  have hx2 : x^2 ≤ (ε/20)^2 := sq_le_sq.mpr (hx.trans_eq (abs_of_pos (by positivity)).symm)
  have hy2 : y^2 ≤ (ε/20)^2 := sq_le_sq.mpr (hy.trans_eq (abs_of_pos (by positivity)).symm)
  have e₁ : exp (c*dist a (t+ε)) = exp (c*dist a t)*exp x := by
    rw [← exp_add]; congr 1; unfold x; ring
  have e₂ : exp (c*dist a (t-ε)) = exp (c*dist a t)*exp y := by
    rw [← exp_add]; congr 1; unfold y; ring
  have hE := exp_pos (c*dist a t)
  have he : 2*exp (c*dist a t) - exp (c*dist a (t+ε)) - exp (c*dist a (t-ε)) =
      -(exp (c*dist a t)*((exp x-1-x)+(exp y-1-y)+(x+y))) := by rw [e₁,e₂]; ring
  rw [he,abs_div,abs_neg,abs_mul,abs_of_pos hE,abs_of_pos (by positivity : 0 < ε^2),
    div_le_iff₀ (by positivity)]
  have hb : |(exp x-1-x)+(exp y-1-y)+(x+y)| ≤ ε^2/8 := by
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (exp x-1-x) (exp y-1-y)
    nlinarith
  refine (mul_le_mul_of_nonneg_left hb hE.le).trans_eq (by ring)

theorem dist_periodic (ha : 0 < a) : Function.Periodic (dist a) (2*π*a) := by
  intro t
  unfold dist
  rw [add_div,mul_div_assoc,div_self ha.ne',mul_one,sin_add_two_pi]

theorem dist_near (ha : 0 < a) {t b : ℝ} (k : ℕ) (ht : |t-k*(π*a)| ≤ b) : dist a t ≤ 1+b := by
  have h := dist_lip ha t (k*(π*a))
  have hz : dist a (k*(π*a)) = 1 := by
    unfold dist norm1
    rw [show k*(π*a)/a = k*π by field_simp,sin_nat_mul_pi]
    simp
  rw [hz] at h
  linarith [le_abs_self (dist a t-1)]

/-- The sum over a circle with 2m points of spacing ε. -/
theorem sum_bound (hκ : 0 < κ) {m : ℕ} (hm : 0 < m) {ε : ℝ} (h₀ : 0 < ε) (h₁ : κ*ε ≤ 1)
    (hp : (m:ℝ)*ε = π*a) :
    ∑ j ∈ Finset.range (2*m), ε*weight a κ (j*ε) ≤ 4*π/κ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ha : 0 < a := by
    have : 0 < π*a := hp ▸ mul_pos hm' h₀
    exact pos_of_mul_pos_right this pi_pos.le
  let x := κ*(2/π)*ε
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x ≤ 1 := by
    have : 2/π ≤ 1 := (div_le_one pi_pos).mpr (by linarith [pi_gt_three])
    unfold x
    calc _ = (2/π)*(κ*ε) := by ring
      _ ≤ 1 := mul_le_one₀ this (by positivity) h₁
  let q := exp (-x)
  have hq : 0 < q := exp_pos _
  have hq1 : q < 1 := exp_lt_one_iff.mpr (by linarith)
  -- one half period
  have hlow (j : ℕ) (hj : 2*j ≤ m) : 2/π*(j*ε) ≤ a*sin (j*ε/a) := by
    have e : (j*ε/a) = π*(j/m) := by
      rw [div_eq_iff ha.ne']
      field_simp
      linear_combination (j:ℝ)*hp
    have hj' : (j:ℝ)/m ≤ 1/2 := by
      rw [div_le_iff₀ hm']
      have : (2:ℝ)*j ≤ m := by exact_mod_cast hj
      linarith
    have h := mul_le_sin (x := j*ε/a) (by positivity) (by rw [e]; nlinarith [pi_pos])
    calc _ = a*(2/π*(j*ε/a)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h ha.le
  have hterm (j : ℕ) (hj : 2/π*(j*ε) ≤ |a*sin (j*ε/a)|) : weight a κ (j*ε) ≤ q^j := by
    unfold weight q x
    rw [← exp_natCast_mul]
    refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (hj.trans (norm1_abs _)) hκ.le
    change κ*_ ≤ κ*dist a (j*ε) at this
    linarith
  have hhalf (j : ℕ) (hj : j ≤ m) : weight a κ (j*ε) ≤ q^j + q^(m-j) := by
    rcases le_total (2*j) m with h | h
    · exact (hterm j ((hlow j h).trans (le_abs_self _))).trans
        (le_add_of_nonneg_right (by positivity))
    · have he : weight a κ (j*ε) = weight a κ ((m-j:ℕ)*ε) := by
        unfold weight dist
        rw [Nat.cast_sub hj,sub_mul,hp,sub_div,mul_div_assoc π a a,div_self ha.ne',mul_one,sin_pi_sub]
      rw [he]
      refine (hterm (m-j) ((hlow (m-j) (by omega)).trans (le_abs_self _))).trans
        (le_add_of_nonneg_left (by positivity))
  have hshift (j : ℕ) : weight a κ ((m+j:ℕ)*ε) = weight a κ (j*ε) := by
    unfold weight dist norm1
    rw [Nat.cast_add,add_mul,hp,add_div,mul_div_assoc π a a,div_self ha.ne',mul_one,add_comm π,
      sin_add_pi,mul_neg,neg_sq]
  have hgeom : ∑ j ∈ Finset.range (m+1), q^j ≤ (1-q)⁻¹ := by
    have h := (summable_geometric_of_lt_one hq.le hq1).sum_le_tsum (Finset.range (m+1))
      (fun j _ => by positivity)
    rwa [tsum_geometric_of_lt_one hq.le hq1] at h
  have hS : ∑ j ∈ Finset.range m, weight a κ (j*ε) ≤ 2*(1-q)⁻¹ := by
    refine (Finset.sum_le_sum fun j hj => hhalf j (Finset.mem_range.mp hj).le).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ m))
      (fun j _ _ => by positivity)).trans ?_
    rw [Finset.sum_add_distrib,two_mul]
    refine add_le_add hgeom (le_trans (le_of_eq ?_) hgeom)
    have := Finset.sum_range_reflect (fun j => q^j) (m+1)
    simpa using this
  have hinv : ε*(1-q)⁻¹ ≤ π/κ := by
    have h1 : x/2 ≤ 1-q := by
      have h := Real.add_one_le_exp x
      have h' : q*exp x = 1 := by unfold q; rw [← exp_add]; simp
      nlinarith
    have h2 : ε*(1-q)⁻¹ ≤ ε*(x/2)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) h₀.le
    refine h2.trans_eq ?_
    unfold x
    field_simp
  rw [two_mul,Finset.sum_range_add]
  simp only [hshift]
  rw [← Finset.mul_sum,← mul_add]
  have := mul_le_mul_of_nonneg_left (add_le_add hS hS) h₀.le
  refine this.trans ?_
  calc _ = 4*(ε*(1-q)⁻¹) := by ring
    _ ≤ 4*(π/κ) := by linarith
    _ = _ := by ring

end Ordered.Profile.Built.WeightTime
end
