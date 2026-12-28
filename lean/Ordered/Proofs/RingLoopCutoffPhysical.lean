-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWiener
public import Ordered.Proofs.RingLoopCutoffSmear
public import Ordered.Proofs.RingLoopCutoffClosure

/-! Section 22. The generators of the half algebra give the mollified field
at interior angles. The integrals over a half circle and the full circle
are related by the reflection of the slice. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real ProbabilityTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

theorem difference_law (q : Symbol) (x : Place n) (l m : ℕ) : ∃ v : ℝ≥0,
    HasLaw (fun s => filtered P q l s x - filtered P q m s x) (gaussianReal 0 v) OU.μ := by
  obtain ⟨v,hv⟩ := mixed_forms P 2 (fun _ => q) ![l,m] (fun _ => x) ![1,-1]
  have he : (fun s => ∑ i : Fin 2, (![1,-1] : Fin 2 → ℝ) i * filtered P q (![l,m] i) s x) =
      fun s => filtered P q l s x - filtered P q m s x := by
    funext s
    rw [Fin.sum_univ_two]
    change 1 * filtered P q l s x + -1 * filtered P q m s x = _
    ring
  exact ⟨v,he ▸ hv⟩

theorem single_law (q : Symbol) (x : Place n) (l : ℕ) : ∃ v : ℝ≥0,
    HasLaw (fun s => filtered P q l s x) (gaussianReal 0 v) OU.μ := by
  obtain ⟨v,hv⟩ := mixed_forms P 1 (fun _ => q) (fun _ => l) (fun _ => x) (fun _ => 1)
  have he : (fun s => ∑ _i : Fin 1, (1:ℝ) * filtered P q l s x) =
      fun s => filtered P q l s x := by
    funext s
    rw [Fin.sum_univ_one,one_mul]
  exact ⟨v,he ▸ hv⟩

theorem filtered_point (q : Symbol) (x : Place n) (l : ℕ) :
    Measurable (fun s => filtered P q l s x) := by
  unfold filtered
  exact Finset.measurable_fun_sum _ fun c _ => (noise_meas P c).const_mul _

theorem rescaled_limit {q : Symbol} {x : Place n} {w : ℝ} (hw : 0 < w) {ξ : OU.State → ℝ}
    (h : Tendsto (fun l => ∫ s, (ξ s - w * filtered P q l s x)^2 ∂OU.μ) atTop (𝓝 0)) :
    Tendsto (fun l => ∫ s, (filtered P q l s x - w⁻¹ * ξ s)^2 ∂OU.μ) atTop (𝓝 0) := by
  have h' := h.const_mul ((w⁻¹)^2)
  rw [mul_zero] at h'
  refine h'.congr fun l => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have hi : w⁻¹ * w = 1 := inv_mul_cancel₀ hw.ne'
  dsimp only
  linear_combination (w⁻¹ * w * filtered P q l s x^2 + filtered P q l s x^2 -
    2 * w⁻¹ * ξ s * filtered P q l s x) * hi

/-- An L² limit of the smeared cutoff field, after division by the weight. -/
theorem smear_approach {q : Symbol} {x : Place n} {w : ℝ} (hw : 0 < w) {ξ : OU.State → ℝ}
    (hm : Measurable ξ) (hL : MemLp ξ eight OU.μ)
    (h : Tendsto (fun l => ∫ s, (ξ s - w * filtered P q l s x)^2 ∂OU.μ) atTop (𝓝 0)) :
    Approach OU.μ (fun l s => filtered P q l s x) (fun s => w⁻¹ * ξ s) where
  meas := filtered_point P q x
  limit := MemLp.const_mul (f := ξ) hL w⁻¹
  measurable := hm.const_mul w⁻¹
  gauss := difference_law P q x
  single := single_law P q x
  tendsto := rescaled_limit P hw h

theorem physical_dense {T : Transform P} (hT : Physical P T) :
    letI := rank_ne P.rings
    Dense P T.S.X := by
  let _ := rank_ne P.rings
  intro ρ τ hρ hτ
  obtain ⟨φ,hφ,hc⟩ := exists_mollifier hρ hτ
  refine ⟨mollifier φ,hc,fun i θ hθ => ?_⟩
  have hw : 0 < √(Charts.Latitude.weight R i) :=
    sqrt_pos.mpr (Charts.Latitude.weight_pos P.pos i)
  have hp : MeridianApprox.Poly T.S.X (T.S.X (shifted hφ hθ,(site n).symm i)) := .var _
  refine ⟨_,(MeridianApprox.Poly.const (√(Charts.Latitude.weight R i))⁻¹).mul hp,?_⟩
  refine smear_approach P hw (hp.measurable T.S.gaussian.meas)
    ((hp.good T.S.gaussian).mem eight eight_finite) ?_
  have h := hT (shifted hφ hθ) ((site n).symm i)
  simp only [Equiv.apply_symm_apply,shifted_integral P hφ hθ] at h
  exact h

/-! ### Angular integrals -/

theorem field_continuous (l : ℕ) (s : OU.State) (i : Fin n) : Continuous (field P l s i) := by
  have h := filtered_continuous P Symbol.one l s i
  simpa only [filtered_one] using h

def arcFourth (l : ℕ) (i : Fin n) (s : OU.State) : ℝ := ∫ θ in (0:ℝ)..π,
  wick₄ (P.M.contVariance l (P.data.x i)) (field P l s i θ)
def arcSecond (l : ℕ) (i : Fin n) (s : OU.State) : ℝ := ∫ θ in (0:ℝ)..π,
  wick₂ (P.M.contVariance l (P.data.x i)) (field P l s i θ)

theorem circle_split {g : ℝ → ℝ} (hg : Continuous g) (l : ℕ) (s : OU.State) (i : Fin n) :
    letI := rank_ne P.rings
    (∫ θ in (0:ℝ)..2*π, g (field P l s i θ)) = (∫ θ in (0:ℝ)..π, g (field P l s i θ)) +
      ∫ θ in (0:ℝ)..π, g (field P l (OU.reflect (Ring n) s) i θ) := by
  let _ := rank_ne P.rings
  have hc : Continuous (fun θ => g (field P l s i θ)) := hg.comp (field_continuous P l s i)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
    (hc.intervalIntegrable π (2*π))]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
    (fun θ => g (field P l s i θ)) (2*π)
  rw [sub_zero,show 2*π-π = π by ring] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [field_reflect,show 2*π-θ = -θ+2*π by ring,field_periodic P l s i]

theorem circle_rotate (g : ℝ → ℝ) (l : ℕ) (r : ℝ) (s : OU.State) (i : Fin n) :
    letI := rank_ne P.rings
    (∫ θ in (0:ℝ)..2*π, g (field P l (OU.rotate (Ring n) r s) i θ)) =
      ∫ θ in (0:ℝ)..2*π, g (field P l s i θ) := by
  let _ := rank_ne P.rings
  simp only [field_rotate]
  rw [intervalIntegral.integral_comp_sub_right (fun θ => g (field P l s i θ)) r]
  have hp : Function.Periodic (fun θ => g (field P l s i θ)) (2*π) := fun θ => by
    dsimp only
    rw [field_periodic P l s i]
  have h := hp.intervalIntegral_add_eq (0-r) 0
  rwa [show 0-r+2*π = 2*π-r by ring,zero_add] at h

/-! ### Vertices with ring dependent coefficients -/

def ringVertex (a c : Fin n → ℝ) : Vertex n where
  L x := n*π*a x.1
  d x := n*π*(2*c x.1)
  ml := (measurable_of_countable (fun i => n*π*a i)).comp measurable_fst
  md := (measurable_of_countable (fun i => n*π*(2*c i))).comp measurable_fst

theorem ring_bounded (a c : Fin n → ℝ) : ∃ A, (ringVertex a c).Bounded A := by
  obtain ⟨A,hA⟩ := (Set.finite_range (fun i => |n*π*a i|)).bddAbove
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i => |n*π*(2*c i)|)).bddAbove
  exact ⟨max A C,fun x => ⟨le_max_of_le_left (hA (Set.mem_range_self x.1)),
    le_max_of_le_right (hC (Set.mem_range_self x.1))⟩⟩

theorem ring_positive [NeZero n] {a : Fin n → ℝ} (c : Fin n → ℝ) (h : ∀ i, 0 < a i) :
    ∃ α A, (ringVertex a c).Positive α A := by
  obtain ⟨A,hA⟩ := ring_bounded a c
  obtain ⟨j,hj⟩ := Finite.exists_min a
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact ⟨n*π*a j,A,mul_pos (by positivity) (h j),fun x =>
    ⟨mul_le_mul_of_nonneg_left (hj x.1) (by positivity),(le_abs_self _).trans (hA x).1⟩,
    fun x => (hA x).2⟩

theorem ring_total [NeZero n] (a c : Fin n → ℝ) (l : ℕ) (s : OU.State) :
    sharp P (ringVertex a c) l s =
      ∑ i, (a i * arcFourth P l i s + c i * arcSecond P l i s) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he (i : Fin n) (θ : ℝ) : value₀ P Symbol.one l (ringVertex a c) s (i,θ) =
      (n*π) * (a i * wick₄ (P.M.contVariance l (P.data.x i)) (field P l s i θ) +
        c i * wick₂ (P.M.contVariance l (P.data.x i)) (field P l s i θ)) := by
    unfold value₀
    rw [filtered_one,Symbol.one_one,variance_one]
    unfold Longitude.site quadratic ringVertex
    ring
  have hf (i : Fin n) := field_continuous P l s i
  have h4 (i : Fin n) : Continuous (fun θ =>
      wick₄ (P.M.contVariance l (P.data.x i)) (field P l s i θ)) := by
    have := hf i
    unfold wick₄
    fun_prop
  have h2 (i : Fin n) : Continuous (fun θ =>
      wick₂ (P.M.contVariance l (P.data.x i)) (field P l s i θ)) := by
    have := hf i
    unfold wick₂
    fun_prop
  have hs : Sectional (value₀ P Symbol.one l (ringVertex a c) s) :=
    Sectional.of_continuous fun i => by
      simp only [he]
      exact (((h4 i).const_mul _).add ((h2 i).const_mul _)).const_mul _
  rw [show sharp P (ringVertex a c) l s =
    ∫ x, value₀ P Symbol.one l (ringVertex a c) s x ∂places n from rfl,hs.integral]
  simp only [he,intervalIntegral.integral_const_mul]
  rw [← Finset.mul_sum,← mul_assoc,inv_mul_cancel₀ (mul_ne_zero hn pi_pos.ne'),one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_add (((h4 i).const_mul _).intervalIntegrable _ _)
    (((h2 i).const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rfl

end Ordered.RingLoop
end
