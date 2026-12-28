-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairInput
public import Ordered.Proofs.TruePairResolvent
public import Ordered.Proofs.TruePairSignal

/-! Construction and differentiation of the mass resolvent directly from
the bonds and volumes. Negative parameters are clipped to zero. This is
only to give a total continuous function. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Model

variable {I : Type} [Fintype I] (g : Model I)

def mass (s : ℝ) (i : I) := (1 + max s 0)*g.w i

lemma mass_pos (s : ℝ) (i : I) : 0 < g.mass s i :=
  mul_pos (by linarith [le_max_right s 0]) (g.volume i)

def precision (s : ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun f i := (g.mass s i + ∑ j, g.J i j) * f i - ∑ j, g.J i j * f j
  map_add' f k := by funext i; simp [mul_add,Finset.sum_add_distrib]; ring
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,Finset.mul_sum]
    rw [mul_left_comm _ c]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem inverse_exists (s : ℝ) : ∃ K, Pair.Resolvent g.J (g.mass s) K := by
  have hmax {f : I → ℝ} (h : g.precision s f = 0) (i : I) : f i ≤ 0 := by
    obtain ⟨u,_,hu⟩ := Finset.univ.exists_max_image f ⟨i,Finset.mem_univ _⟩
    have he : (g.mass s u + ∑ j, g.J u j) * f u - (∑ j, g.J u j * f j) = 0 :=
      congrFun h u
    have hle : (∑ j, g.J u j * f j) ≤ (∑ j, g.J u j) * f u := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j h' => mul_le_mul_of_nonneg_left (hu j h') (g.bonds u j)
    refine (hu i (Finset.mem_univ _)).trans ?_
    apply le_of_mul_le_mul_left _ (g.mass_pos s u)
    linarith only [he,hle]
  have hinj : Function.Injective (g.precision s) := by
    intro f k he
    funext i
    exact le_antisymm (sub_nonpos.mp (hmax (show g.precision s (f-k) = 0 by
      rw [map_sub,he,sub_self]) i)) (sub_nonpos.mp
        (hmax (show g.precision s (k-f) = 0 by rw [map_sub,he,sub_self]) i))
  have hs := LinearMap.injective_iff_surjective.mp hinj
  choose Y hY using fun i => hs (fun k => Pair.delta k i)
  exact ⟨fun k i => Y i k,fun k i => congrFun (hY i) k⟩

def kernel (s : ℝ) := (g.inverse_exists s).choose

lemma solves (s : ℝ) : Pair.Resolvent g.J (g.mass s) (g.kernel s) :=
  (g.inverse_exists s).choose_spec

theorem difference (s t : ℝ) (i j : I) :
    g.kernel t j i - g.kernel s i j = (max s 0 - max t 0) *
      ∑ k, g.w k * g.kernel t k i * g.kernel s k j := by
  have he : (∑ k, (g.kernel t k i * Pair.delta k j - Pair.delta k i * g.kernel s k j)) =
      g.kernel t j i - g.kernel s i j := by simp [Pair.delta,Finset.sum_sub_distrib,mul_ite,ite_mul]
  have ha (k : I) : g.kernel t k i * Pair.delta k j - Pair.delta k i * g.kernel s k j =
      (max s 0 - max t 0) * (g.w k * g.kernel t k i * g.kernel s k j) +
      ((∑ u, g.J k u * g.kernel t u i) * g.kernel s k j -
        g.kernel t k i * ∑ u, g.J k u * g.kernel s u j) := by
    rw [← g.solves s k j,← g.solves t k i,mass,mass]
    ring
  have hsym : (∑ k, (∑ u, g.J k u * g.kernel t u i) * g.kernel s k j) =
      ∑ k, g.kernel t k i * ∑ u, g.J k u * g.kernel s u j := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => ?_
    rw [g.sym u k]; ring
  rw [← he]
  simp only [ha,Finset.sum_add_distrib,Finset.sum_sub_distrib,hsym,sub_self,add_zero,Finset.mul_sum]

theorem symm (s : ℝ) (i j : I) : g.kernel s i j = g.kernel s j i := by
  simpa [sub_eq_zero] using g.difference s s j i

theorem kernel_bounds (s : ℝ) (i j : I) : 0 ≤ g.kernel s i j ∧ g.kernel s i j ≤ g.C i j :=
  resolvent_order (g := g) (v := 1+max s 0) (by linarith [le_max_right s 0]) (g.solves s) i j

theorem kernel_cont (i j : I) : Continuous (fun s => g.kernel s i j) := by
  rw [continuous_iff_continuousAt]
  intro s
  let A := ∑ k, g.w k * g.C k i * g.C k j
  have he (t : ℝ) : |g.kernel t i j - g.kernel s i j| ≤ |max s 0 - max t 0| * A := by
    rw [g.symm t i j,g.difference,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
    obtain ⟨h₁,h₂⟩ := g.kernel_bounds t k i
    obtain ⟨h₃,h₄⟩ := g.kernel_bounds s k j
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (g.volume k).le h₁) h₃)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₂ (g.volume k).le) h₄ h₃
      (mul_nonneg (g.volume k).le (g.free_nonneg k i))
  have h : Tendsto (fun t => |max s 0 - max t 0| * A) (𝓝 s) (𝓝 0) := by
    have h' : Continuous (fun t => |max s 0 - max t 0| * A) := by fun_prop
    simpa using h'.tendsto s
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun t => by rw [Real.dist_eq]; exact he t) h)

theorem kernel_deriv (s : ℝ) (hs : 1 ≤ s) (i j : I) :
    HasDerivAt (fun u => g.kernel u i j) (-comp g.w (g.kernel s) (g.kernel s) i j) s := by
  have hc : Continuous (fun t => -comp g.w (g.kernel t) (g.kernel s) i j) :=
    (continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (g.kernel_cont i k)).mul continuous_const).neg
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hc.continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (by linarith : 0 < s))] with t ht ht'
  change 0 < t at ht'
  have hn : t - s ≠ 0 := sub_ne_zero.mpr ht
  rw [slope_def_field,g.symm t i j,g.difference,max_eq_left (by linarith : 0 ≤ s),
    max_eq_left ht'.le,eq_div_iff hn]
  have he : (∑ k, g.w k * g.kernel t k i * g.kernel s k j) =
      comp g.w (g.kernel t) (g.kernel s) i j :=
    Finset.sum_congr rfl fun k _ => by rw [g.symm t k i]
  rw [he]
  ring

/-- Canonical resolvent path on the true graph. -/
def path : Block.Path g where
  C := g.kernel
  meas i j := (g.kernel_cont i j).measurable
  solves s hs := by
    have he := g.solves s
    unfold mass at he
    rwa [max_eq_left (by linarith : 0 ≤ s)] at he
  sym s _ := g.symm s
  deriv := g.kernel_deriv

end Model
end Ordered.TruePair
end
