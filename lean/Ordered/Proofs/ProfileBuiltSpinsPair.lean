-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSpinsFree
public import Ordered.Proofs.PhysicalSpinVarying

/-! The interacting pair of one graph with site couplings in a fixed interval.
Its law is the physical Gibbs gas at the periodic reference mass plus twice the
residual. The high-mass bootstrap and the positive-field comparison then bound
the full two-point function with a constant that contains no volume. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace Ordered.RingModes.SpinsFree
open Thermal Thermal.Varying PhysicalSpin

variable {k : ℕ} {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ}
    {T : ℝ → Fin k → Fin k → ℝ} {A : ℝ} (h : SpinsFree G L T A) {κ β : Fin k → ℝ}

/-- The total mass of the gas: the residual enters with the factor two. -/
def mass (G : Collars.Grid (Fin k)) (T : ℝ → Fin k → Fin k → ℝ) (κ β : Fin k → ℝ) (i : Fin k) :=
  bare G.w κ T 1 i + 2 * β i

def constant (G : Collars.Grid (Fin k)) (κ β : Fin k → ℝ) :=
  ∑ i, G.w i * (3*κ i*G.C i i^2 - (β i + 48*κ i*G.cube κ i)*G.C i i)

include h in
theorem density (hk : ∀ i, 0 < κ i) (x : Fin k → ℝ) :
    freeDensity G.w L x * G.weightFn κ β x =
      Real.exp (-constant G κ β) *
        (Kinetic.gas h.heat.hω h.heat.hL hk).weight (mass G T κ β) x := by
  change Real.exp (-freeEnergy G.w L x) * Real.exp (-G.action κ β x) = _ *
    Real.exp (-Kinetic.energy G.w L x -
      ∑ i, G.w i * (κ i * (x i)^4 + mass G T κ β i * (x i)^2/2))
  rw [← Real.exp_add,← Real.exp_add,Kinetic.quadratic h.heat.hL]
  congr 1
  unfold freeEnergy Collars.Grid.action Scale.single constant
  simp only [Finset.sum_div,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hc : (∑ z, G.w z * κ z * freeResolvent T 1 i z ^ 3) = G.cube κ i :=
    sum_congr rfl fun z _ => by rw [h.free]; ring
  have hm : mass G T κ β i = 1 - 12*κ i*G.C i i + 96*κ i*G.cube κ i + 2*β i := by
    unfold mass bare refBareMass
    rw [hc,h.free i i]
    ring
  rw [hm]
  simp only [Scale.wick,Bool.false_eq_true,ite_false,ite_true]
  ring

include h in
/-- The tilted two-point function is the pair of the physical gas. -/
theorem pair_eq (hk : ∀ i, 0 < κ i) (i j : Fin k) :
    (∫ x, G.weightFn κ β x * (x i * x j) ∂G.μ) / G.Z κ β =
      pair G.w κ (mass G T κ β) L i j := by
  obtain ⟨z,hz,hf⟩ := h.law
  let M := Kinetic.gas h.heat.hω h.heat.hL hk
  have hF (f : (Fin k → ℝ) → ℝ) : z * (∫ x, G.weightFn κ β x * f x ∂G.μ) =
      Real.exp (-constant G κ β) * ∫ x, f x * M.weight (mass G T κ β) x := by
    rw [hf,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← mul_assoc,h.density hk]
    ring
  have h₁ := hF (fun x => x i * x j)
  have h₂ : z * G.Z κ β = Real.exp (-constant G κ β) * M.partitionZ (mass G T κ β) := by
    simpa only [mul_one,one_mul] using! hF (fun _ => 1)
  rw [← mul_div_mul_left _ _ hz.ne',h₁,h₂,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  exact (PhysicalSpin.pair_eq (M := M) h.heat.hL rfl _ i j).symm

variable {k₀ K D : ℝ}

include h in
/-- The bound for the full two-point function. -/
theorem close (h₀ : 0 < k₀) (hlo : ∀ i, k₀ ≤ κ i) (hhi : ∀ i, κ i ≤ K)
    (hβ : ∀ i, |β i| ≤ D) (i j : Fin k) :
    |(∫ x, G.weightFn κ β x * (x i * x j) ∂G.μ) / G.Z κ β - G.C i j| ≤
      VaryingFamily.pairCost A K k₀ (Skeleton.cost K) (2*D) := by
  have hp := h.heat
  have hk (i) : 0 < κ i := h₀.trans_le (hlo i)
  have hK : 0 ≤ K := (hk i).le.trans (hhi i)
  have hD : 0 ≤ 2*D := mul_nonneg zero_le_two ((abs_nonneg _).trans (hβ i))
  let c := Skeleton.cost K
  let v := Varying.mass A K c (2*D)
  let Γ := Skeleton.family G.w L (freeResolvent T v) v κ (fun _ => 0)
  have hv := choose (c := c) hp.hA₀.le hK hD
  have hv' : 0 < v := zero_lt_one.trans_le hv.1
  obtain ⟨hi,ht,hs⟩ := Skeleton.inputs hp hv' hk hhi hK (fun _ => 0) (le_refl c)
  have ha : Γ 1 = pair G.w κ (refBareMass G.w (freeResolvent T v) v κ (fun _ => 0)) L := by
    have hscale (f : Fin k → ℝ) : Skeleton.scale f 1 = f := by
      ext i; simp [Skeleton.scale]
    have hb : Γ 1 = Skeleton.pair G.w L (refBareMass G.w (freeResolvent T v) v κ (fun _ => 0)) κ := by
      simp only [Γ,Skeleton.family,Skeleton.path,hscale]
    exact hb.trans (pair_skeleton hp.hω hp.hL hk _)
  have hl := location (c := c) (r := mass G T κ β) hp (fun i => (hk i).le) hhi (D := 2*D) fun i => by
    unfold mass
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hβ i) zero_le_two
  rw [h.pair_eq hk,h.free]
  exact (Flow.pair_reference hp h₀ hlo hhi (Skeleton.cost_nonneg hK) hv.2.1 hi ht
    (by simpa only [mul_zero] using! hs) hl ha i j).2

include h in
theorem spin_close (h₀ : 0 < k₀) (hlo : ∀ i, k₀ ≤ κ i) (hhi : ∀ i, κ i ≤ K)
    (hβ : ∀ i, |β i| ≤ D) (i : Fin k) :
    |G.spin κ β i - G.C i i| ≤ VaryingFamily.pairCost A K k₀ (Skeleton.cost K) (2*D) := by
  have he := h.close h₀ hlo hhi hβ i i
  simp only [← sq] at he
  exact he

end Ordered.RingModes.SpinsFree
end
