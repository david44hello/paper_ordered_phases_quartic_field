-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesTensor

/-!
# The common time-step normalization
Factor the temporal
determinants of the real spatial frequencies in the physical coordinates
used by Thermal.TimeAction.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Finset Thermal MeasureTheory

theorem basic_prod {m : ℕ} [NeZero m] (f : ℤ → ℝ) :
    ∏ k : ZMod m, f k.valMinAbs = ∏ k ∈ basic m, f k := by
  refine prod_bij (fun k _ => k.valMinAbs) (fun k _ => signed_mem k)
    (fun _ _ _ _ h => ZMod.injective_valMinAbs h) ?_ (fun _ _ => rfl)
  intro k hk
  rw [mem_basic] at hk
  refine ⟨(k : ZMod m), mem_univ _, (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩⟩
  constructor <;> linarith [hk.1,hk.2]

theorem time_product {N : ℕ} [NeZero N] {e : ℝ} (he : 0 < e) (ω : ℝ) :
    (∏ r : ZMod N, (sqrt (ω ^ 2 + Time.rate e r))⁻¹) =
      e^N * (sqrt (timeDet N e ω))⁻¹ := by
  let a := fun j : ℕ => (e*ω)^2 + 4 * sin (π*j/N)^2
  have ha (r : ZMod N) :
      (sqrt (ω^2 + Time.rate e r))⁻¹ = e * (sqrt (a r.val))⁻¹ := by
    have heq : ω^2 + Time.rate e r = a r.val / e^2 := by
      unfold a Time.rate
      field_simp
    rw [heq, sqrt_div (by unfold a; positivity), sqrt_sq he.le]
    simp [div_eq_mul_inv, mul_inv_rev, mul_comm]
  simp_rw [ha]
  rw [prod_mul_distrib,prod_const,card_univ,ZMod.card, Finset.prod_inv_distrib]
  have hs : timeDet N e ω = ∏ r : ZMod N, a r.val := by
    rw [← (ZMod.finEquiv N).toEquiv.prod_comp (fun r => a r.val)]
    refine (Fin.prod_univ_eq_prod_range a N).symm.trans ?_
    exact prod_congr rfl fun i _ => congrArg a (fin_val i).symm
  rw [hs,sqrt_prod _ (fun _ _ => by unfold a; positivity)]

namespace Model

variable {n : ℕ} {R b B : ℝ} (P : Model n R b) (g : Grid b R)

/-- This scalar is allowed to depend on the mesh but is independent of
the number of time steps in the integration. -/
def factor := volumeScale (fun i => g.e * (P.S g).weight i) * g.e^(g.m*n)

theorem factor_pos : 0 < P.factor g := by
  have hw := (P.space g (le_refl spatialConstant)).heat.hw
  exact mul_pos (volumeScale_pos fun i => mul_pos g.he (hw i)) (pow_pos g.he _)

theorem volume_steps (N : ℕ) [NeZero N] :
    volumeScale (prodWeight N g.e (P.S g).weight) =
      volumeScale (fun i => g.e * (P.S g).weight i)^N := by
  simp only [volumeScale,Fintype.prod_prod_type,prodWeight,prod_const,card_univ,ZMod.card]

theorem determinant [NeZero g.m] (N : ℕ) [NeZero N] :
    (∏ p : Index n g.m × ZMod N,
      (sqrt (P.freq g p.1 ^ 2 + Time.rate g.e p.2))⁻¹) =
      (g.e^(g.m*n))^N * freeGrid P.M.band g N := by
  rw [Fintype.prod_prod_type]
  simp only [time_product g.he, prod_mul_distrib, prod_const, card_univ]
  have hcard : Fintype.card (Index n g.m) = g.m*n := by
    rw [Fintype.card_prod, ZMod.card, level_count]
  rw [hcard, ← pow_mul, Nat.mul_comm N, pow_mul]
  congr 1
  rw [Fintype.prod_prod_type,freeGrid,← basic_prod]
  rfl

/-- The Gaussian integral in unscaled site coordinates. For the same
spatial and temporal spacing this holds with the very same factor at
both N and 2N. -/
theorem free_integral (hB : spatialConstant ≤ B) (N : ℕ) [NeZero N] :
    (∫ x, freeDensity (prodWeight N g.e (P.S g).weight)
      (prodLapMat N g.e (P.space g hB).lap) x) =
      P.factor g ^ N * freeGrid P.M.band g N := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  rw [(P.joint g hB N).free_integral, P.determinant g N, P.volume_steps g N, factor,
    mul_pow,mul_assoc]

end Model

end Ordered.RingModes
