-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopCutoffPhysical

/-! Section 22. The three basic half vertices, the weighted Wick fourth
power, the Wick square with the unit cube row and the plain Wick square,
their linear combinations, and L² bookkeeping for common limits. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real ProbabilityTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity.Rings
open RingModes Longitude

section Limits
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem common_limit {U W : ℕ → Lp ℝ 2 μ} {H : Lp ℝ 2 μ} {u w : ℕ → Ω → ℝ}
    (hU : Tendsto U atTop (𝓝 H)) (hW : Tendsto W atTop (𝓝 H))
    (hu : ∀ l, ⇑(U l) =ᵐ[μ] u l) (hw : ∀ l, ⇑(W l) =ᵐ[μ] w l) :
    Tendsto (fun l => eLpNorm (fun s => u l s - w l s) 2 μ) atTop (𝓝 0) := by
  have h := (hU.sub hW).enorm
  rw [sub_self,enorm_zero] at h
  refine h.congr fun l => ?_
  rw [Lp.enorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (U l) (W l),hu l,hw l] with s h1 h2 h3
  rw [h1,Pi.sub_apply,h2,h3]

theorem reflected_limit {θ : Ω → Ω} (hθ : MeasurePreserving θ μ μ) {D : ℕ → Ω → ℝ}
    (hm : ∀ l, AEStronglyMeasurable (D l) μ)
    (h : Tendsto (fun l => eLpNorm (D l) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun l => eLpNorm (fun s => D l s + D l (θ s)) 2 μ) atTop (𝓝 0) := by
  have h2 : Tendsto (fun l => eLpNorm (D l) 2 μ + eLpNorm (D l) 2 μ) atTop (𝓝 0) := by
    simpa using h.add h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun l => zero_le) (fun l => ?_)
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  exact add_le_add le_rfl (eLpNorm_comp_measurePreserving (hm l) hθ).le

theorem limit_measure {D : ℕ → Ω → ℝ}
    (h : Tendsto (fun l => eLpNorm (D l) 2 μ) atTop (𝓝 0)) :
    TendstoInMeasure μ D atTop (fun _ => 0) :=
  tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (h.congr fun l => by
    congr 1
    funext s
    simp)

/-- One linear combination of three convergent sequences. -/
theorem combined_limit {U V W : ℕ → Lp ℝ 2 μ} {A B C : Lp ℝ 2 μ}
    (hU : Tendsto U atTop (𝓝 A)) (hV : Tendsto V atTop (𝓝 B)) (hW : Tendsto W atTop (𝓝 C))
    (α β γ : ℝ) : Tendsto (fun l => α • U l + β • V l + γ • W l) atTop
      (𝓝 (α • A + β • B + γ • C)) :=
  ((hU.const_smul α).add (hV.const_smul β)).add (hW.const_smul γ)

theorem combined_ae {U V W : Lp ℝ 2 μ} {u v w : Ω → ℝ} (hu : ⇑U =ᵐ[μ] u) (hv : ⇑V =ᵐ[μ] v)
    (hw : ⇑W =ᵐ[μ] w) (α β γ : ℝ) :
    ⇑(α • U + β • V + γ • W) =ᵐ[μ] fun s => α * u s + β * v s + γ * w s := by
  filter_upwards [Lp.coeFn_add (α • U + β • V) (γ • W),Lp.coeFn_add (α • U) (β • V),
    Lp.coeFn_smul α U,Lp.coeFn_smul β V,Lp.coeFn_smul γ W,hu,hv,hw] with s h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1,Pi.add_apply,h2,Pi.add_apply,h3,h4,h5]
  simp only [Pi.smul_apply,smul_eq_mul,h6,h7,h8]

theorem exponential_norm [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ}
    (hi : Integrable (fun s => exp (f s)) μ) (hb : (∫ s, exp (f s) ∂μ) ≤ C) :
    eLpNorm (fun s => exp (f s)) 1 μ ≤ ENNReal.ofReal C := by
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hb)
  exact integral_congr_ae (ae_of_all _ fun s => by
    dsimp only
    rw [Real.norm_of_nonneg (exp_pos _).le])
end Limits

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

def unitFourth (R : ℝ) (n : ℕ) : Vertex n :=
  ringVertex (Charts.Latitude.weight R) (fun _ => 0)
def unitCube : Vertex n := ringVertex (fun _ => 0)
  (fun i => Charts.Latitude.weight R i * P.Jc unitWeight i 0)
def unitSquare (R : ℝ) (n : ℕ) : Vertex n :=
  ringVertex (fun _ => 0) (Charts.Latitude.weight R)

def joined (α β γ : ℝ) : Vertex n := ringVertex (fun i => α * Charts.Latitude.weight R i)
  (fun i => β * (Charts.Latitude.weight R i * P.Jc unitWeight i 0) +
    γ * Charts.Latitude.weight R i)

theorem joined_sharp [NeZero n] (α β γ : ℝ) (l : ℕ) (s : OU.State) :
    sharp P (joined P α β γ) l s = α * sharp P (unitFourth R n) l s +
      β * sharp P (unitCube P) l s + γ * sharp P (unitSquare R n) l s := by
  unfold joined unitFourth unitCube unitSquare
  rw [ring_total,ring_total,ring_total,ring_total,Finset.mul_sum,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem fourth_split [NeZero n] (l : ℕ) (s : OU.State) :
    letI := rank_ne P.rings
    (∑ i, Charts.Latitude.weight R i * ∫ θ in (0:ℝ)..2*π,
      wick₄ (P.M.contVariance l (P.data.x i)) (field P l s i θ)) =
      sharp P (unitFourth R n) l s + sharp P (unitFourth R n) l (OU.reflect (Ring n) s) := by
  let _ := rank_ne P.rings
  unfold unitFourth
  rw [ring_total,ring_total,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [circle_split P (g := wick₄ (P.M.contVariance l (P.data.x i)))
    (by unfold wick₄; fun_prop) l s i]
  unfold arcFourth
  ring

theorem square_split [NeZero n] (c : Fin n → ℝ) (l : ℕ) (s : OU.State) :
    letI := rank_ne P.rings
    (∑ i, c i * ∫ θ in (0:ℝ)..2*π,
      wick₂ (P.M.contVariance l (P.data.x i)) (field P l s i θ)) =
      sharp P (ringVertex (fun _ => 0) c) l s +
        sharp P (ringVertex (fun _ => 0) c) l (OU.reflect (Ring n) s) := by
  let _ := rank_ne P.rings
  rw [ring_total,ring_total,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [circle_split P (g := wick₂ (P.M.contVariance l (P.data.x i)))
    (by unfold wick₂; fun_prop) l s i]
  unfold arcSecond
  ring

end Ordered.RingLoop
end
