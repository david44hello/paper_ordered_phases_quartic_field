-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.FieldTheory.IsRealClosed.Real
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop

/-! Greedy singular vectors of a compact operator on a real Hilbert space.
Each vector maximizes the image norm on the complement of the earlier ones. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace Ordered.RingLoop.SVD

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A compact operator attains its norm, at an eigenvector of B* B. -/
theorem attained [Nontrivial E] {B : E →L[ℝ] F} (hB : IsCompactOperator B) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ w, ⟪B u,B w⟫_ℝ = ‖B‖ ^ 2 * ⟪u,w⟫_ℝ := by
  by_cases h0 : B = 0
  · obtain ⟨u,hu⟩ := exists_norm_eq E (zero_le_one' ℝ)
    exact ⟨u,hu,fun w => by simp [h0]⟩
  let T : E →L[ℝ] E := B.adjoint ∘L B
  have hc : IsCompactOperator T := hB.clm_comp B.adjoint
  have hs : IsSelfAdjoint T := (ContinuousLinearMap.isPositive_adjoint_comp_self B).isSelfAdjoint
  have hn : ‖T‖ = ‖B‖ ^ 2 := by rw [sq]; exact B.norm_adjoint_comp_self
  have hT : T ≠ 0 := by
    rw [← norm_ne_zero_iff,hn]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have hr : spectralRadius ℝ T = ‖T‖ₑ := T.spectralRadius_eq_eNorm hs
  have hne : (spectrum ℝ T).Nonempty := by
    by_contra! h
    have hz : ‖T‖ₑ = 0 := by
      rw [← hr,spectralRadius_eq_of_unital,h]
      simp
    exact hT (norm_eq_zero.mp (by rw [← toReal_eNorm,hz,ENNReal.toReal_zero]))
  obtain ⟨m,hm,he⟩ := exists_eNorm_spectrum_eq_spectralRadius_of_nonempty hne
  have hm' : |m| = ‖B‖ ^ 2 := by
    have := congrArg ENNReal.toReal (he.trans hr)
    simpa [hn] using this
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hm'
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h0) hm'.symm
  obtain ⟨v,hv⟩ := ((hc.hasEigenvalue_iff_mem_spectrum hm0).mpr hm).exists_hasEigenvector
  have hv' : T v = m • v := hv.apply_eq_smul
  have hi (w : E) : ⟪B v,B w⟫_ℝ = m * ⟪v,w⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,← real_inner_smul_left,← hv']
    rfl
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  have hpos : 0 ≤ m := by
    have h := hi v
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    by_contra! hneg
    nlinarith [sq_nonneg ‖B v‖,pow_pos hp 2]
  rw [abs_of_nonneg hpos] at hm'
  refine ⟨‖v‖⁻¹ • v,by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hp.ne'],fun w => ?_⟩
  rw [map_smul,real_inner_smul_left,real_inner_smul_left,hi,hm']
  ring

omit [CompleteSpace E] in
theorem mem_perp {s : Finset E} {w : E} (h : ∀ x ∈ s, ⟪x,w⟫_ℝ = 0) :
    w ∈ (Submodule.span ℝ (s : Set E))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
  | smul c x _ hx => rw [real_inner_smul_left,hx,mul_zero]

theorem next (hE : ¬ FiniteDimensional ℝ E) {B : E →L[ℝ] F} (hB : IsCompactOperator B)
    (s : Finset E) : ∃ u : E, ‖u‖ = 1 ∧ (∀ x ∈ s, ⟪x,u⟫_ℝ = 0) ∧
      ∀ w, (∀ x ∈ s, ⟪x,w⟫_ℝ = 0) →
        ⟪B u,B w⟫_ℝ = ‖B u‖ ^ 2 * ⟪u,w⟫_ℝ ∧ ‖B w‖ ≤ ‖B u‖ * ‖w‖ := by
  let M := Submodule.span ℝ (s : Set E)
  have hM : FiniteDimensional ℝ M := FiniteDimensional.span_finset ℝ s
  have hnt : Nontrivial Mᗮ := by
    rw [Submodule.nontrivial_iff_ne_bot]
    intro h
    rw [Submodule.orthogonal_eq_bot_iff] at h
    apply hE
    rw [h] at hM
    exact Module.finite_def.mpr ((Submodule.fg_top _).mp hM.1)
  let C : Mᗮ →L[ℝ] F := B ∘L Mᗮ.subtypeL
  obtain ⟨u,hu,he⟩ := attained (B := C) (hB.comp_clm Mᗮ.subtypeL)
  have hC : ‖B u‖ = ‖C‖ := by
    have h := he u
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  refine ⟨u,hu,fun x hx => (Submodule.mem_orthogonal _ _).mp u.2 x
    (Submodule.subset_span hx),fun w hw => ?_⟩
  let y : Mᗮ := ⟨w,mem_perp hw⟩
  rw [hC]
  exact ⟨he y,C.le_opNorm y⟩

/-- Orthonormal vectors, each optimal on the complement of its predecessors. -/
structure Greedy (B : E →L[ℝ] F) where
  v : ℕ → E
  orth : Orthonormal ℝ v
  step : ∀ n w, (∀ i < n, ⟪v i,w⟫_ℝ = 0) →
    ⟪B (v n),B w⟫_ℝ = ‖B (v n)‖ ^ 2 * ⟪v n,w⟫_ℝ ∧ ‖B w‖ ≤ ‖B (v n)‖ * ‖w‖

theorem greedy (hE : ¬ FiniteDimensional ℝ E) {B : E →L[ℝ] F} (hB : IsCompactOperator B) :
    Nonempty (Greedy B) := by
  classical
  choose f hf hp hs using next hE hB
  let S : ℕ → Finset E := fun n => Nat.rec ∅ (fun _ s => insert (f s) s) n
  have hS (n : ℕ) : S (n+1) = insert (f (S n)) (S n) := rfl
  have hm (n : ℕ) : ∀ x, x ∈ S n ↔ ∃ i < n, f (S i) = x := by
    induction n with
    | zero => intro x; simp [S]
    | succ n ih =>
      intro x
      rw [hS,Finset.mem_insert,ih]
      constructor
      · rintro (rfl|⟨i,hi,rfl⟩)
        · exact ⟨n,n.lt_succ_self,rfl⟩
        · exact ⟨i,hi.trans n.lt_succ_self,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
        · exact Or.inr ⟨i,h,rfl⟩
        · exact Or.inl rfl
  have hl {i j : ℕ} (h : i < j) : ⟪f (S i),f (S j)⟫_ℝ = 0 :=
    hp (S j) _ ((hm j _).mpr ⟨i,h,rfl⟩)
  refine ⟨⟨fun n => f (S n),⟨fun n => hf _,fun i j hij => ?_⟩,fun n w hw => hs (S n) w ?_⟩⟩
  · rcases lt_or_gt_of_ne hij with h|h
    · exact hl h
    · exact (real_inner_comm _ _).trans (hl h)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (hm n x).mp hx
    exact hw i hi

namespace Greedy
variable {B : E →L[ℝ] F} (D : Greedy B)

omit [CompleteSpace E] [CompleteSpace F] in
theorem antitone : Antitone fun n => ‖B (D.v n)‖ := by
  intro n m h
  have he := (D.step n (D.v m) fun i hi => D.orth.2 (hi.trans_le h).ne).2
  rwa [D.orth.1,mul_one] at he

def rest (u : E) (n : ℕ) := u - ∑ i ∈ Finset.range n, ⟪D.v i,u⟫_ℝ • D.v i

omit [CompleteSpace E] [CompleteSpace F] in
theorem rest_inner (u : E) (n i : ℕ) :
    ⟪D.v i,D.rest u n⟫_ℝ = if i < n then 0 else ⟪D.v i,u⟫_ℝ := by
  simp only [rest,inner_sub_right,inner_sum,real_inner_smul_right,
    orthonormal_iff_ite.mp D.orth,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_range]
  split_ifs <;> simp

omit [CompleteSpace E] [CompleteSpace F] in
theorem rest_succ (u : E) (n : ℕ) : D.rest u (n+1) = D.rest u n - ⟪D.v n,u⟫_ℝ • D.v n := by
  rw [rest,rest,Finset.sum_range_succ,sub_add_eq_sub_sub]

omit [CompleteSpace E] [CompleteSpace F] in
theorem rest_norm (u : E) (n : ℕ) : ‖D.rest u n‖ ≤ ‖u‖ := by
  induction n with
  | zero => simp [rest]
  | succ n ih =>
    refine le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_) ih
    rw [rest_succ,norm_sub_sq_real,real_inner_smul_right,real_inner_comm (D.v n),
      D.rest_inner,ite_eq_right (lt_irrefl n),norm_smul,D.orth.1,Real.norm_eq_abs,mul_one,sq_abs]
    nlinarith [sq_nonneg ⟪D.v n,u⟫_ℝ]

omit [CompleteSpace E] [CompleteSpace F] in
theorem rest_image (u : E) (n : ℕ) : ‖B (D.rest u n)‖ ^ 2 =
    ‖B u‖ ^ 2 - ∑ i ∈ Finset.range n, ‖B (D.v i)‖ ^ 2 * ⟪D.v i,u⟫_ℝ ^ 2 := by
  induction n with
  | zero => simp [rest]
  | succ n ih =>
    have h := (D.step n (D.rest u n) fun i hi => by rw [D.rest_inner,ite_eq_left hi]).1
    rw [D.rest_inner,ite_eq_right (lt_irrefl n)] at h
    rw [rest_succ,map_sub,map_smul,norm_sub_sq_real,real_inner_smul_right,
      real_inner_comm (B (D.v n)),h,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,ih,
      Finset.sum_range_succ]
    ring

omit [CompleteSpace E] [CompleteSpace F] in
/-- The quadratic expansion, also when B has a kernel. -/
theorem expansion (ht : Tendsto (fun n => ‖B (D.v n)‖) atTop (𝓝 0)) (u : E) :
    HasSum (fun i => ‖B (D.v i)‖ ^ 2 * ⟪D.v i,u⟫_ℝ ^ 2) (‖B u‖ ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i => by positivity]
  have hz : Tendsto (fun n => ‖B (D.rest u n)‖ ^ 2) atTop (𝓝 0) := by
    have hb : Tendsto (fun n => (‖B (D.v n)‖ * ‖u‖) ^ 2) atTop (𝓝 0) := by
      simpa using (ht.mul_const ‖u‖).pow 2
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) hb
    have h := (D.step n (D.rest u n) fun i hi => by rw [D.rest_inner,ite_eq_left hi]).2
    exact pow_le_pow_left₀ (norm_nonneg _)
      (h.trans (mul_le_mul_of_nonneg_left (D.rest_norm u n) (norm_nonneg _))) 2
  have h := (tendsto_const_nhds (x := ‖B u‖ ^ 2)).sub hz
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [D.rest_image]
  ring

end Greedy
end Ordered.RingLoop.SVD
end
