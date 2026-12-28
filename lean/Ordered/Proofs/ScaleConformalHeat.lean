-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleReconstructMesh

/-! A positive bounded change of the volume and conductances preserves a uniform heat estimate. Use the original short-time bound to prove Nash first. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
namespace Conformal
variable {G : Mesh I} {f : I → ℝ} {k₀ : I → ℝ}

open Thermal
variable [DecidableEq I] {a : ℝ}

def costNash (a : ℝ) := ((25:ℝ)^3)^5 * (32*(2*a)^2)

lemma short (hp : MarkovHeatSemigroup G.w G.matrix G.kernel a)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (i j : I) :
    G.kernel (t^2) i j ≤ 2*a / t^3 := by
  have ht' := ht.1
  have ha := hp.hA₀
  have he : (t^2)^(-(3:ℝ)/2) = (t^3)⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul ht'.le]
    norm_num [show (2:ℝ)*(-(3:ℝ)/2) = -((3:ℕ):ℝ) by norm_num,Real.rpow_neg ht'.le]
  refine (hp.heat_bound _ (sq_pos_of_pos ht') i j).trans ?_
  rw [he]
  have h : t^3 ≤ 1 := pow_le_one₀ ht'.le ht.2
  field_simp
  nlinarith

theorem changed_heat (hv : G.Valid) (hp : MarkovHeatSemigroup G.w G.matrix G.kernel a)
    (hf : ∀ i, 1 ≤ f i ∧ f i ≤ 25) (hc : 8*√(costNash a) ≤ c) :
    MarkovHeatSemigroup (G.change f).w (G.change f).matrix (G.change f).kernel c := by
  have ha := hp.hA₀
  have hn := hv.nash_of_heat (by positivity : 0 ≤ 2*a) (fun _ ht => short hp ht)
  have he : (G.change f).Nash (costNash a) := by
    simpa only [one_pow,min_self,mul_one,div_one,costNash] using
      hv.nash_change zero_lt_one (by norm_num : (0:ℝ) ≤ 25) hf (by positivity) hn
  have h := (hv.change (fun i => zero_lt_one.trans_le (hf i).1)).markov
    (by unfold costNash; positivity : 0 < costNash a) he
  exact { h with
    hA₀ := h.hA₀.trans_le hc
    heat_bound := fun t ht i j => (h.heat_bound t ht i j).trans
      (mul_le_mul_of_nonneg_right hc (by positivity)) }

end Conformal

end Ordered.ScaleEvolution
end
