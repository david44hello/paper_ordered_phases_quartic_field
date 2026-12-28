-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalWindings
public import Ordered.Proofs.ThermalVarying

/-! Section 11, passage from the two line prescriptions to the periodic
high-mass reference. The image estimate applies before any mesh limit. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.Thermal.Varying
open Ordered.FiniteParts Winding

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    {H : ProductHeatData I} {A B K k₀ c D J : ℝ}
    {p : ℝ → (Fin N × I) → (Fin N × I) → ℝ} {L : (Fin N × I) → (Fin N × I) → ℝ}
    {M : QuarticGibbsModel (Fin N × I)} {k : ℝ → ℝ} {d : ℤ → I → ℝ}

def varianceLine (H : ProductHeatData I) (i : I) := H.lineGreen 1 i i 0
def localMass (H : ProductHeatData I) (k : ℝ → ℝ) (d : ℤ → I → ℝ) (x : Fin N × I) :=
  massR0 H.ε (varianceLine H) (H.cubicRow 1) k d x.1.val x.2
def weightedMass (H : ProductHeatData I) (k : ℝ → ℝ) (d : ℤ → I → ℝ) (x : Fin N × I) :=
  massR1 H.ε (varianceLine H) (H.cubicRow 1) k d x.1.val x.2

structure Periodic (H : ProductHeatData I) (M : QuarticGibbsModel (Fin N × I))
    (L : (Fin N × I) → (Fin N × I) → ℝ) (p : ℝ → (Fin N × I) → (Fin N × I) → ℝ)
    (k : ℝ → ℝ) (A B K : ℝ) : Prop where
  long : 1 ≤ (N:ℝ) * H.ε
  fold : Fold H N B
  heat : MarkovHeatSemigroup M.ω L p A
  sums : ∀ x y : Fin N × I, ∀ u > 0,
    HasSum (fun j : ℤ => H.pProd u x.2 y.2 (delta x.1 y.1 + j*N)) (p u x y)
  volume : ∀ x, M.ω x = H.ε * H.w x.2
  gamma : ∀ x, M.γ x = varianceLine H x.2
  coupling : ∀ x, M.k x = k (x.1.val*H.ε)
  lower : ∀ t, 0 ≤ k t
  upper : ∀ t, k t ≤ K
  period : Function.Periodic k (N*H.ε)

namespace Periodic
variable (P : Periodic H M L p k A B K)

omit [NeZero N] in
include P in
theorem sum_images (x y : Fin N × I) :
    HasSum (image H x y) (freeResolvent p 1 x y) :=
  green P.heat x y (P.sums x y)

omit [NeZero N] in
include P in
theorem center (x : Fin N × I) :
    |freeResolvent p 1 x x - M.γ x| ≤ Fold.allowance B H.C_sp := by
  rw [P.gamma]
  exact Winding.diagonal P.fold P.long _ (P.sum_images x x)

include P in
theorem cube_compare (x : Fin N × I) :
    |(∑ y, M.ω y * M.k y * (freeResolvent p 1 x y)^3) -
      (∑ y, M.ω y * M.k y * ∑' j, image H x y j ^ 3)| ≤
      K * (3 * Fold.allowance B H.C_sp) * (7*A) := by
  have hδ : 0 ≤ Fold.allowance B H.C_sp := (abs_nonneg _).trans (P.center x)
  have hk (y) : M.k y ≤ K := (P.coupling y).trans_le (P.upper _)
  apply weighted_difference (fun i => (M.hω_pos i).le) (fun i => (M.hk_pos i).le)
    hk ((M.hk_pos x).le.trans (hk x)) hδ (freeResolvent p 1 x) _ _ _ (row_bound P.heat x)
  intro y
  rw [← (P.sum_images x y).tsum_eq]
  exact Winding.cube P.fold P.long x y (P.sum_images x y).summable

include P in
theorem prescribed (d : ℤ → I → ℝ) (x : Fin N × I) :
    weightedMass H k d x = 1 +
      correction M.k x (M.γ x) (∑ y, M.ω y * M.k y * ∑' j, image H x y j ^ 3) +
      d x.1.val x.2 := by
  have h := weighted H P.lower P.upper P.period x (fun y => (P.sum_images x y).summable)
  simp only [weightedMass,massR1,correction,P.gamma,P.coupling,P.volume]
  rw [← h]
  push_cast
  ring

include P in
theorem close (hd : ∀ t i, |d t i| ≤ D) (x : Fin N × I) :
    |weightedMass H k d x - bare M.ω M.k p 1 x| ≤
      D + coefficient K (7*A) * Fold.allowance B H.C_sp := by
  have h := correction_le (M.hk_pos x).le ((P.coupling x).trans_le (P.upper _))
    (P.center x) (P.cube_compare x)
  rw [P.prescribed]
  unfold bare refBareMass
  unfold correction at *
  rw [abs_le] at h ⊢
  have h' := abs_le.mp (hd x.1.val x.2)
  constructor <;> linarith

def displacement (K J : ℝ) (H : ProductHeatData I) :=
  96 * K * (4608 * Real.exp 1 * (H.C_tm * H.C_sp)^2) * J

def tolerance (A B K D J : ℝ) (H : ProductHeatData I) :=
  displacement K J H + (D + coefficient K (7*A) * Fold.allowance B H.C_sp)

include P in
theorem bounds (hd : ∀ t i, |d t i| ≤ D)
    (hJ : 0 ≤ J) (hl : ∀ t s, |k t - k s| ≤ J*|t-s|) (x : Fin N × I) :
    |localMass H k d x - bare M.ω M.k p 1 x| ≤ tolerance A B K D J H ∧
    |weightedMass H k d x - bare M.ω M.k p 1 x| ≤ tolerance A B K D J H := by
  have hK := (P.lower 0).trans (P.upper 0)
  have hj : 0 ≤ displacement K J H := by unfold displacement; positivity
  have hm := P.close hd x
  have h₁ : |weightedMass H k d x - localMass H k d x| ≤ displacement K J H :=
    pm_comparison_sup H.hε_pos hJ (by positivity) P.lower P.upper hl
      (fun i n => (H.cubicRow_nonneg_and_even zero_lt_one i n).1)
      (fun i => (H.cubicRow_moments_le le_rfl i).1)
      (fun i => (H.cubicRow_moments_le le_rfl i).2.1.1)
      (fun i => (H.cubicRow_moments_le le_rfl i).2.1.2) _ _
  rw [abs_sub_comm] at h₁
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add h₁ hm),hm.trans (le_add_of_nonneg_left hj)⟩

def cost (A B K k₀ c D J : ℝ) (H : ProductHeatData I) :=
  max 0 (diagCost A K k₀ c (tolerance A B K D J H) (Fold.allowance B H.C_sp))

include P in
theorem comparison {k' : ℝ → ℝ} (hd : ∀ t i, |d t i| ≤ D)
    (hJ : 0 ≤ J) (hl : ∀ t s, |k t - k s| ≤ J*|t-s|)
    (hk' : Function.Periodic k' (N*H.ε))
    (hm : Measurable k') (hv : BoundedVariationOn k' (Icc 0 (N*H.ε)))
    (hft : ∀ a b, a ≤ b → k b - k a = ∫ u in a..b, k' u)
    (S : Spin M L p A K k₀ c (tolerance A B K D J H) (Fold.allowance B H.C_sp)) :
    let V := (eVariationOn k' (Icc 0 (N*H.ε))).toReal
    let X := ∑ x, M.ω x * |weightedMass H k d x - localMass H k d x|
    let C := cost A B K k₀ c D J H
    let Z := |M.centeredPressure (weightedMass H k d) - M.centeredPressure (localMass H k d)|
    (∀ x : Fin N × I, |weightedMass H k d x - localMass H k d x| ≤ displacement K J H) ∧
    X ≤ 48*K*(1536*(H.C_tm*H.C_sp)^2) * (∑ i, H.w i) * V ∧
    Z ≤ (C / 2) * X ∧
    Z ≤ ((C / 2) * (48*K*(1536*(H.C_tm*H.C_sp)^2))) * (∑ i, H.w i) * V := by
  have hh := P.bounds hd hJ hl
  have h₀ := S.segment (fun i => (hh i).1) (fun i => (hh i).2)
  have h := pm_comparison_full H (M := N) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
    rfl hJ (show 0 ≤ cost A B K k₀ c D J H from le_max_left _ _)
    (γ := varianceLine H) (d := d) P.lower P.upper hl P.period hk' hm hv hft M P.volume
    (fun s hs x => (h₀ s hs x).trans (le_max_right _ _))
  exact ⟨fun x => h.1 x.1.val x.2,h.2⟩

end Periodic
end Ordered.Thermal.Varying
end
