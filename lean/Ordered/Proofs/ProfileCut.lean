-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileCharts

/-!
# Cut partition functions and conditional buffers

Sections 18 to 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Profile

open Filter Topology MeasureTheory Set

open Ordered.Collars Ordered.Curvature Ordered.Pressure

namespace Law

variable (D : Law)

def bare (x : Fin D.n → ℝ) := Real.exp (-localAction D.G.w D.rows D.k D.b x)
def logVac := localVacuumSum D.G.w D.rows D.k

/-- Subtracted Boltzmann weight, including the local scalars. -/
def boltz (x : Fin D.n → ℝ) := Real.exp D.logVac * D.bare x

theorem exp_eq :
    Real.exp D.localLog = Real.exp D.logVac * (∫ x, D.bare x ∂D.G.μ) := by
  rw [D.local_eq,localSubtractedLogIntegral,Real.exp_add,Real.exp_log D.local_positive,mul_comm]
  rfl

theorem boltz_eq (x : Fin D.n → ℝ) :
    D.boltz x = Real.exp (∑ i, D.G.w i * Cartesian.site D i (x i)) := by
  simp only [boltz,bare,logVac,← Real.exp_add,localVacuumSum,localAction,
    Cartesian.site,mul_sub,Finset.sum_sub_distrib]
  rw [sub_eq_add_neg]

end Law

variable {R lam mu w x : ℝ}

/-- Only the core appears in the numerator divided by the denominator
on the charted graph. No restriction on the exterior field is used. -/
theorem chart_insertion (C : Cartesian R lam mu) (U : Mask R w) (hx : x ∈ Icc (1:ℝ) 5)
    (z : Fin C.n → ℝ) :
    (C.law U hx true).boltz z = (C.law U hx false).boltz z *
      Real.exp (∑ i ∈ C.core U, C.G.w i *
        (Cartesian.site (C.law U hx true) i (z i) - Cartesian.site (C.law U hx false) i (z i))) := by
  erw [(C.law U hx true).boltz_eq z,(C.law U hx false).boltz_eq z,← Real.exp_add]
  congr 1
  apply sub_eq_iff_eq_add'.mp
  change (∑ i : Fin C.n, C.G.w i * Cartesian.site (C.law U hx true) i (z i)) -
    (∑ i : Fin C.n, C.G.w i * Cartesian.site (C.law U hx false) i (z i)) = _
  rw [← Finset.sum_sub_distrib]
  simp only [mul_sub]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
  rw [C.bare U hx hi,sub_self]

def eighth (B D : ℝ) := 1792^4 * (D+B)^4

theorem eighth_nonneg (B D : ℝ) : 0 ≤ eighth B D := by unfold eighth; positivity

/-- Distribution of the spins on the cut set under an actual tilted
law. The test-set formula is a marginal identity. The diagonal bounds
can depend on R but are uniform along refinement at fixed R. The eighth
moment has the constant of Bulk.Four.eighth, proved for every ferromagnet. -/
structure Spins (L : Law) (ε V B D : ℝ) where
  n : ℕ
  eval : (Fin L.n → ℝ) → Fin n → ℝ
  ν : Measure (Fin n → ℝ)
  prob : IsProbabilityMeasure ν
  law : ∀ s, MeasurableSet s → ν.real s =
    (∫ x in eval ⁻¹' s, L.bare x ∂L.G.μ) / ∫ x, L.bare x ∂L.G.μ
  count : (n:ℝ)*ε^3 ≤ V
  diag : Fin n → ℝ
  free : ∀ i, diag i ≤ D/ε
  pair : ∀ i, |(∫ x, x i^2 ∂ν) - diag i| ≤ B
  wick : ∀ i, Integrable (fun x => |x i|^8) ν ∧
    (∫ x, |x i|^8 ∂ν) ≤ 1792^4*(∫ x, x i^2 ∂ν)^4

variable {L : Law} {ε V B D : ℝ}

structure Small (ε V B D : ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ 1
  nonneg : 0 ≤ B
  small : 0 < 1 - V*eighth B D*ε

namespace Spins

variable (P : Spins L ε V B D)

def cut (h : Small ε V B D) : Cut ε V (eighth B D) := by
  have he := h.pos
  refine ⟨P.n,P.ν,P.prob,P.count,fun i => ⟨(P.wick i).1,
    (P.wick i).2.trans ((le_div_iff₀ (pow_pos he 4)).mpr ?_)⟩⟩
  have hp : 0 ≤ ∫ x, x i ^ 2 ∂P.ν := integral_nonneg fun _ => sq_nonneg _
  have hu : (∫ x, x i ^ 2 ∂P.ν) * ε ≤ D+B := by
    have h' := (abs_le.mp (P.pair i)).2
    linarith [mul_le_mul_of_nonneg_right h' he.le,(le_div_iff₀ he).mp (P.free i),
      mul_le_of_le_one_right h.nonneg h.le]
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hp he.le) hu _) (by norm_num)

def partition :=
  ∫ z in {z | ∀ i, |P.eval z i| ≤ ε⁻¹}, L.boltz z ∂L.G.μ

theorem mass_pos (h : Small ε V B D) : 0 < (P.cut h).mass :=
  h.small.trans_le ((P.cut h).bounds h.pos (eighth_nonneg _ _)).1

theorem partition_eq (h : Small ε V B D) :
    P.partition = Real.exp L.localLog * (P.cut h).mass := by
  have hm : MeasurableSet {x : Fin P.n → ℝ | ∀ i, |x i| ≤ ε⁻¹} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  change _ = Real.exp L.localLog * P.ν.real {x | ∀ i, |x i| ≤ ε⁻¹}
  have hZ : 0 < (∫ x, L.bare x ∂L.G.μ) := L.local_positive
  rw [P.law _ hm, L.exp_eq, mul_assoc, mul_div_cancel₀ _ hZ.ne']
  unfold partition Law.boltz
  rw [integral_const_mul]
  rfl

end Spins

/-- Ratio of two actual cut integrals. Both cuts are removed in Gluing.bound. -/
structure Pair (A : Bool → Law) (ε V B D : ℝ) where
  obs : ∀ v, Spins (A v) ε V B D

namespace Pair

variable {A : Bool → Law} (P : Pair A ε V B D)

def ratio (h : Small ε V B D) : Ratio ε V (eighth B D) :=
  ⟨(P.obs false).cut h,(P.obs true).cut h⟩

def value := (P.obs true).partition / (P.obs false).partition

theorem exp_logCut (h : Small ε V B D) :
    Real.exp ((P.ratio h).logCut ((A true).localLog - (A false).localLog)) = P.value := by
  unfold Ratio.logCut ratio value
  dsimp only
  rw [Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_log ((P.obs true).mass_pos h),
    Real.exp_log ((P.obs false).mass_pos h), (P.obs true).partition_eq h,
    (P.obs false).partition_eq h]
  ring

end Pair

/-- Cover each second layer with a finite collection of boxes. The
single pin estimate here is the local input of [G], with cost κ per box. -/
structure Layer (Ω : Type) (value κ : ℝ) where
  boxes : ℕ
  n : ℕ
  τ : Measure (Fin n → ℝ)
  pinned : Ω → Measure (Fin n → ℝ)
  insertion : (Fin n → ℝ) → ℝ
  nonneg : ∀ y, 0 ≤ insertion y
  finite : Integrable insertion τ
  torus : (∫ y, insertion y ∂τ) = value
  localBound : ∀ ω s, MeasurableSet s →
    pinned ω s ≤ ENNReal.ofReal (Real.exp (κ * boxes)) * τ s

def Layer.buffer {Ω : Type} {u κ f : ℝ} (P : Layer Ω u κ) (h : Real.exp f = u) :
    Buffer Ω f (κ * P.boxes) where
  n := P.n
  torus := P.τ
  pinned := P.pinned
  insert := P.insertion
  nonneg := P.nonneg
  finite := P.finite
  identity := P.torus.trans h.symm
  marginal ω := Measure.le_iff.mpr (P.localBound ω)

/-- The outer pin law may be correlated. Conditional independence is
used only for the joint partition ratio under the cut. -/
structure Separation (A X Y : Bool → Law) (ε V B D R κ N : ℝ) where
  chart : Pair A ε V B D
  left : Pair X ε V B D
  right : Pair Y ε V B D
  Ω : Type
  measurable : MeasurableSpace Ω
  ν : Measure Ω
  prob : IsProbabilityMeasure ν
  first : Layer Ω left.value κ
  second : Layer Ω right.value κ
  cover : (first.boxes:ℝ) + second.boxes ≤ N*R^2
  conditional : (∫ ω, (∫ y, first.insertion y ∂first.pinned ω) *
    (∫ y, second.insertion y ∂second.pinned ω) ∂ν) = chart.value

def Separation.glue {A X Y : Bool → Law} {κ N c : ℝ}
    (P : Separation A X Y ε V B D R κ N) (hs : Small ε V B D)
    (hk : 0 ≤ κ) (hc : κ*N ≤ c) :
    Gluing ε V (eighth B D) (c*R^2)
      ((A true).localLog - (A false).localLog)
      ((X true).localLog - (X false).localLog)
      ((Y true).localLog - (Y false).localLog) where
  chart := P.chart.ratio hs
  first := P.left.ratio hs
  second := P.right.ratio hs
  Ω := P.Ω
  measurable := P.measurable
  pins := P.ν
  law := P.prob
  a := κ * P.first.boxes
  b := κ * P.second.boxes
  cover := by
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left P.cover hk).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (sq_nonneg R))
  left := P.first.buffer (P.left.exp_logCut hs)
  right := P.second.buffer (P.right.exp_logCut hs)
  conditional := P.conditional.trans (P.chart.exp_logCut hs).symm

end Ordered.Profile
