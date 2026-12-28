-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalLong
public import Ordered.Proofs.ThermalGas
public import Ordered.Proofs.ThermalPrescription

/-! Finite varying-pressure comparison with the physical product
graph. Free constants and the high-mass family are constructed from
the heat data. The two published spin comparisons at the chosen
reference are kept separate from these constructions. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.Thermal.Varying
open Ordered.FiniteParts Ordered.PhysicalSpin

variable {I : Type} [Fintype I] [DecidableEq I]
    {M : QuarticGibbsModel I} {p : ℝ → I → I → ℝ} {L : I → I → ℝ}
    {A K k₀ D F : ℝ}

def Published (M : QuarticGibbsModel I) (L : I → I → ℝ) (p : ℝ → I → I → ℝ)
    (A K D : ℝ) : Prop :=
  DSS M.ω M.k (bare M.ω M.k p (mass A K (Skeleton.cost K) D)) L

def spin (hp : MarkovHeatSemigroup M.ω L p A) (he : M.E_kin = Kinetic.energy M.ω L)
    (h₀ : 0 < k₀) (hK : 0 ≤ K) (h₁ : ∀ i, k₀ ≤ M.k i) (h₂ : ∀ i, M.k i ≤ K)
    (hD : 0 ≤ D) (hγ : ∀ i, |freeResolvent p 1 i i - M.γ i| ≤ F)
    (data : Published M L p A K D) :
    Spin M L p A K k₀ (Skeleton.cost K) D F := by
  let c := Skeleton.cost K
  let v := mass A K c D
  let Γ := Skeleton.family M.ω L (freeResolvent p v) v M.k (fun _ => 0)
  have hv : 0 < v := zero_lt_one.trans_le (choose hp.hA₀.le hK hD).1
  obtain ⟨hi,ht,hs⟩ := Skeleton.inputs hp hv M.hk_pos h₂ hK (fun _ => 0) le_rfl
  refine SpinBounds.varying hp he h₀ h₁ h₂ (Skeleton.cost_nonneg hK) hγ Γ hi ht ?_ ?_
    (DSS.bounds data hp.hω hp.hL M.hk_pos h₂ _ _)
  · simpa only [mul_zero] using! hs
  · have ha : Γ 1 = Skeleton.pair M.ω L (bare M.ω M.k p v) M.k := by
      have hscale (f : I → ℝ) : Skeleton.scale f 1 = f := by
        ext i; simp [Skeleton.scale]
      simp only [Γ,Skeleton.family,Skeleton.path,hscale,bare]
    exact ha.trans (pair_skeleton hp.hω hp.hL M.hk_pos _)

variable {N : ℕ} [NeZero N] {B J : ℝ}
    {H : ProductHeatData I} {k : ℝ → ℝ} {d : ℤ → I → ℝ}
    {U : QuarticGibbsModel (Fin N × I)} {Q : (Fin N × I) → (Fin N × I) → ℝ}
    {q : ℝ → (Fin N × I) → (Fin N × I) → ℝ}

namespace Periodic

theorem pressure (P : Periodic H U Q q k A B K)
    (he : U.E_kin = Kinetic.energy U.ω Q)
    (h₀ : 0 < k₀) (h₁ : ∀ t, k₀ ≤ k t)
    (hD : 0 ≤ D) (hd : ∀ t i, |d t i| ≤ D)
    (hJ : 0 ≤ J) (hl : ∀ t s, |k t-k s| ≤ J*|t-s|)
    {k' : ℝ → ℝ} (hk' : Function.Periodic k' (N*H.ε))
    (hm : Measurable k') (hv : BoundedVariationOn k' (Icc 0 (N*H.ε)))
    (hft : ∀ a b, a ≤ b → k b - k a = ∫ u in a..b, k' u)
    (data : Published U Q q A K (tolerance A B K D J H)) :
    let V := (eVariationOn k' (Icc 0 (N*H.ε))).toReal
    let X := ∑ x, U.ω x * |weightedMass H k d x - localMass H k d x|
    let C := cost A B K k₀ (Skeleton.cost K) D J H
    let Z := |U.centeredPressure (weightedMass H k d) - U.centeredPressure (localMass H k d)|
    (∀ x : Fin N × I, |weightedMass H k d x - localMass H k d x| ≤ displacement K J H) ∧
    X ≤ 48*K*(1536*(H.C_tm*H.C_sp)^2) * (∑ i, H.w i) * V ∧
    Z ≤ (C / 2) * X ∧
    Z ≤ ((C / 2) * (48*K*(1536*(H.C_tm*H.C_sp)^2))) * (∑ i, H.w i) * V := by
  have hK := (P.lower 0).trans (P.upper 0)
  have ht : 0 ≤ tolerance A B K D J H := by
    have hA := P.heat.hA₀
    have hB := P.fold.pos
    have hC := H.hC_sp_pos
    unfold tolerance displacement coefficient Fold.allowance
    positivity
  exact P.comparison hd hJ hl hk' hm hv hft
    (spin P.heat he h₀ hK (fun i => (h₁ _).trans_eq (P.coupling i).symm)
      (fun i => (P.coupling i).trans_le (P.upper _)) ht P.center data)

end Periodic
end Ordered.Thermal.Varying
end
