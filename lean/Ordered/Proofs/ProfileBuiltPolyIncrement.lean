-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltPolyRows

/-! Weighted operator bounds for the propagator and its square, and the increments (cr:inc) of a field after the squared propagator. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Poly
open Collars Curvature Pressure QuarticField Annular Thermal

variable {k : ℕ} {w : Fin k → ℝ} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {A₀ t : ℝ}

/-- The squared propagator. -/
def sq (w : Fin k → ℝ) (T : ℝ → Fin k → Fin k → ℝ) (t : ℝ) (i j : Fin k) :=
  ∑ l, w l * freeResolvent T t i l * freeResolvent T t l j

theorem act_sq (f : Fin k → ℝ) (i : Fin k) : Weighted.act w (sq w T t) f i =
    Weighted.act w (freeResolvent T t) (Weighted.act w (freeResolvent T t) f) i := by
  unfold Weighted.act sq
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sq_nonneg' (h : MarkovHeatSemigroup w L T A₀) (i j : Fin k) : 0 ≤ sq w T t i j :=
  Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (h.hω l).le (freeResolvent_nonneg h _ _))
    (freeResolvent_nonneg h _ _)

theorem sq_symm (h : MarkovHeatSemigroup w L T A₀) (i j : Fin k) : sq w T t j i = sq w T t i j :=
  Finset.sum_congr rfl fun l _ => by
    rw [freeResolvent_symm h t j l,freeResolvent_symm h t l i]; ring

theorem act_mono {K : Fin k → Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (hK : ∀ i j, 0 ≤ K i j)
    {f g : Fin k → ℝ} (hf : ∀ i, f i ≤ g i) (i : Fin k) : Weighted.act w K f i ≤ Weighted.act w K g i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf j) (mul_nonneg (hw j) (hK i j))

theorem act_smul (K : Fin k → Fin k → ℝ) (c : ℝ) (f : Fin k → ℝ) (i : Fin k) :
    Weighted.act w K (fun j => c*f j) i = c*Weighted.act w K f i := by
  unfold Weighted.act
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sq_row (h : MarkovHeatSemigroup w L T A₀) (ht : 1 ≤ t) {f : Fin k → ℝ}
    (hf : Slow L f) (i : Fin k) : Weighted.act w (sq w T t) f i ≤ 4*(t⁻¹)^2 * f i := by
  have h₀ : 0 ≤ t⁻¹ := inv_nonneg.mpr (by linarith)
  rw [act_sq]
  refine (act_mono (fun i => (h.hω i).le) (fun i j => freeResolvent_nonneg h i j)
    (fun j => first_row h ht hf j) i).trans ?_
  rw [act_smul]
  refine (mul_le_mul_of_nonneg_left (first_row h ht hf i) (by positivity)).trans_eq (by ring)

/-- A nonnegative symmetric kernel with slow row sums is bounded in the weighted norm. -/
theorem energy_le (hw : ∀ i, 0 ≤ w i) {K : Fin k → Fin k → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K j i = K i j) {v : Fin k → ℝ} (hv : ∀ i, 0 ≤ v i) {R : ℝ} (hR : 0 ≤ R)
    (h₁ : ∀ i, Weighted.act w K (fun _ => 1) i ≤ R) (h₂ : ∀ i, Weighted.act w K v i ≤ R * v i)
    (f : Fin k → ℝ) : Weighted.energy w v (Weighted.act w K f) ≤ R^2 * Weighted.energy w v f := by
  refine (Weighted.schur hw hv hK hR (fun i => ?_) (fun j => ?_) f).trans_eq
    (by rw [pow_two])
  · simpa [Weighted.act,Weighted.mass] using h₁ i
  · refine (h₂ j).trans' (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => by rw [hs i j]; ring

theorem slow_one (h : MarkovHeatSemigroup w L T A₀) : Slow L (fun _ => 1) := fun i => by
  rw [h.hL.apply_const]
  norm_num

variable {v : Fin k → ℝ}

theorem energy_free (h : MarkovHeatSemigroup w L T A₀) (ht : 1 ≤ t) (hv : Slow L v) (f : Fin k → ℝ) :
    Weighted.energy w v (Weighted.act w (freeResolvent T t) f) ≤ (2*t⁻¹)^2 * Weighted.energy w v f :=
  energy_le (fun i => (h.hω i).le) (fun i j => freeResolvent_nonneg h i j)
    (fun i j => freeResolvent_symm h t j i) (fun i => (hv i).1)
    (mul_nonneg two_pos.le (inv_nonneg.mpr (by linarith)))
    (fun i => by simpa using first_row h ht (slow_one h) i) (first_row h ht hv) f

theorem energy_sq (h : MarkovHeatSemigroup w L T A₀) (ht : 1 ≤ t) (hv : Slow L v) (f : Fin k → ℝ) :
    Weighted.energy w v (Weighted.act w (sq w T t) f) ≤ (4*(t⁻¹)^2)^2 * Weighted.energy w v f :=
  energy_le (fun i => (h.hω i).le) (sq_nonneg' h) (sq_symm h) (fun i => (hv i).1) (by positivity)
    (fun i => by simpa using sq_row h ht (slow_one h) i) (sq_row h ht hv) f

theorem energy_heat (h : MarkovHeatSemigroup w L T A₀) (hv : Slow L v) {s : ℝ} (hs : 0 ≤ s)
    (f : Fin k → ℝ) : Weighted.energy w v (Weighted.act w (T s) f) ≤
      Real.exp (s/4) * Weighted.energy w v f := by
  refine (energy_le (R := Real.exp (s/8)) (fun i => (h.hω i).le) (h.nonneg s hs)
    (fun i j => h.symm s hs j i) (fun i => (hv i).1) (Real.exp_pos _).le
    (fun i => by simpa using growth h (slow_one h) i hs) (fun i => growth h hv i hs) f).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  ring_nf

theorem energy_sub (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (f g : Fin k → ℝ) :
    Weighted.energy w v (fun i => f i - g i) ≤
      2*(Weighted.energy w v f + Weighted.energy w v g) := by
  unfold Weighted.energy
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_nonneg (mul_nonneg (hw i) (hv i)) (sq_nonneg (f i + g i))
  nlinarith

theorem energy_smul (c : ℝ) (f : Fin k → ℝ) :
    Weighted.energy w v (fun i => c * f i) = c^2 * Weighted.energy w v f := by
  unfold Weighted.energy
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem laplace_free (h : MarkovHeatSemigroup w L T A₀) (ht : 0 < t) (f : Fin k → ℝ) (i : Fin k) :
    matAct L (Weighted.act w (freeResolvent T t) f) i =
      f i - t*Weighted.act w (freeResolvent T t) f i := by
  have hh : ∑ j, w j * f j * (matAct L (fun u => freeResolvent T t u j) i +
      t*freeResolvent T t i j) = f i := by
    simp_rw [freeResolvent_eq h ht]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]; field_simp [(h.hω i).ne']
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj),mul_zero]
    · simp
  rw [eq_sub_iff_add_eq]
  refine Eq.trans ?_ hh
  unfold matAct Weighted.act
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem energy_laplace (h : MarkovHeatSemigroup w L T A₀) (ht : 1 ≤ t) (hv : Slow L v)
    (f : Fin k → ℝ) : Weighted.energy w v (matAct L (Weighted.act w (sq w T t) f)) ≤
      40*(t⁻¹)^2 * Weighted.energy w v f := by
  have ht₀ : 0 < t := by linarith
  have he : matAct L (Weighted.act w (sq w T t) f) = fun i =>
      Weighted.act w (freeResolvent T t) f i - t*Weighted.act w (sq w T t) f i := by
    funext i
    have : Weighted.act w (sq w T t) f =
        Weighted.act w (freeResolvent T t) (Weighted.act w (freeResolvent T t) f) :=
      funext fun i => act_sq f i
    rw [this,laplace_free h ht₀]
  rw [he]
  refine (energy_sub (fun i => (h.hω i).le) (fun i => (hv i).1) _ _).trans ?_
  rw [energy_smul]
  have h₁ := energy_free h ht hv f
  have h₂ := mul_le_mul_of_nonneg_left (energy_sq h ht hv f) (sq_nonneg t)
  have h₃ : t^2*((4*(t⁻¹)^2)^2 * Weighted.energy w v f) = 16*(t⁻¹)^2*Weighted.energy w v f := by
    field_simp; ring
  rw [h₃] at h₂
  linarith

/-- A mean value step in the direction of the difference itself. -/
theorem energy_step (h : MarkovHeatSemigroup w L T A₀) (hv : Slow L v) {s : ℝ} (hs : 0 < s)
    (g : Fin k → ℝ) : Weighted.energy w v (fun i => g i - Weighted.act w (T s) g i) ≤
      s^2*Real.exp (s/4) * Weighted.energy w v (matAct L g) := by
  let z : Fin k → ℝ := fun i => g i - Weighted.act w (T s) g i
  have hw := fun i => (h.hω i).le
  have hv' := fun i => (hv i).1
  let φ : ℝ → ℝ := fun u => Weighted.inner w v z (Weighted.act w (T u) g)
  have hc : ContinuousOn φ (Icc 0 s) := by
    have := fun i => act_continuous h g i
    have hc' : Continuous φ := by
      unfold φ Weighted.inner
      fun_prop
    exact hc'.continuousOn
  have hd : ∀ u ∈ Ioo 0 s, HasDerivAt φ
      (-Weighted.inner w v z (Weighted.act w (T u) (matAct L g))) u := by
    intro u hu
    refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      ((act_deriv h g i hu.1).const_mul (z i)).const_mul (w i * v i)).congr_deriv ?_
    unfold Weighted.inner
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope φ _ hs hc hd
  have hz : Weighted.energy w v z = φ 0 - φ s := by
    unfold φ Weighted.energy Weighted.inner
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [act_zero h]
    ring
  rw [sub_zero,eq_div_iff hs.ne'] at he
  have hz' : Weighted.energy w v z =
      s*Weighted.inner w v z (Weighted.act w (T u) (matAct L g)) := by linarith
  have hp := Weighted.pairing hw hv' z (Weighted.act w (T u) (matAct L g))
  have he₁ := energy_heat h hv hu.1.le (matAct L g)
  have hL := Weighted.energy_nonneg hw hv' (matAct L g)
  have he₂ : Real.exp (u/4) ≤ Real.exp (s/4) := Real.exp_le_exp.mpr (by linarith [hu.2])
  have hE := he₁.trans (mul_le_mul_of_nonneg_right he₂ hL)
  have h₀ := Weighted.energy_nonneg hw hv' z
  change Weighted.energy w v z ≤ _
  rcases h₀.eq_or_lt with h₀ | h₀
  · rw [← h₀]; positivity
  · refine le_of_mul_le_mul_left ?_ h₀
    calc Weighted.energy w v z * Weighted.energy w v z
        = s^2*Weighted.inner w v z (Weighted.act w (T u) (matAct L g))^2 := by
          rw [← pow_two,hz',mul_pow]
      _ ≤ s^2*(Weighted.energy w v z * (Real.exp (s/4) * Weighted.energy w v (matAct L g))) :=
          mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hE h₀.le)) (sq_nonneg s)
      _ = _ := by ring

/-- (cr:inc), for one realization of the input. -/
theorem increment_sq (h : MarkovHeatSemigroup w L T A₀) (ht : 1 ≤ t) (hv : Slow L v) {s : ℝ}
    (hs : 0 < s) (f : Fin k → ℝ) :
    Weighted.increment w v (T s) (Weighted.act w (sq w T t) f) ≤
      144*Real.exp (s/8)*min 1 (Real.sqrt (s*t))*(t⁻¹)^4 * Weighted.energy w v f := by
  have ht₀ : 0 < t := by linarith
  have hw := fun i => (h.hω i).le
  have hv' := fun i => (hv i).1
  let g := Weighted.act w (sq w T t) f
  let E := Weighted.energy w v f
  let m := min 1 (s*t)
  have hE : 0 ≤ E := Weighted.energy_nonneg hw hv' f
  have hst : 0 < s*t := mul_pos hs ht₀
  have hm : 0 ≤ m := le_min zero_le_one hst.le
  have hm' : m ≤ min 1 (Real.sqrt (s*t)) := by
    refine le_min (min_le_left _ _) (Real.le_sqrt_of_sq_le ?_)
    have h₁ : m ≤ 1 := min_le_left _ _
    have h₂ : m ≤ s*t := min_le_right _ _
    nlinarith
  have hg : Weighted.energy w v g ≤ 16*(t⁻¹)^4*E := (energy_sq h ht hv f).trans_eq (by ring)
  have h8 := Real.exp_pos (s/8)
  have h81 : 1 ≤ Real.exp (s/8) := Real.one_le_exp (by linarith)
  have h4 : Real.exp (s/4) = Real.exp (s/8)^2 := by rw [← Real.exp_natCast_mul]; ring_nf
  have hd : Weighted.energy w v (fun i => g i - Weighted.act w (T s) g i) ≤
      (3*Real.exp (s/8)*m)^2*(16*(t⁻¹)^4*E) := by
    rcases le_total 1 (s*t) with hc | hc
    · have : m = 1 := min_eq_left hc
      rw [this,mul_one]
      refine (energy_sub hw hv' _ _).trans ?_
      have a := energy_heat h hv hs.le g
      have b := mul_le_mul_of_nonneg_left hg (Real.exp_pos (s/4)).le
      rw [h4] at a b
      have : 0 ≤ 16*(t⁻¹)^4*E := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (n := 2) h81)) this]
    · have : m = s*t := min_eq_right hc
      rw [this]
      refine (energy_step h hv hs g).trans ?_
      refine (mul_le_mul_of_nonneg_left (energy_laplace h ht hv f) (by positivity)).trans ?_
      rw [h4]
      have e : (3*Real.exp (s/8)*(s*t))^2*(16*(t⁻¹)^4*E) =
          144*(s^2*Real.exp (s/8)^2*(t⁻¹)^2*E) := by field_simp; ring
      rw [e]
      have : 0 ≤ s^2*Real.exp (s/8)^2*(t⁻¹)^2*E := by positivity
      change s^2*Real.exp (s/8)^2*(40*(t⁻¹)^2*E) ≤ _
      linarith
  have hr : ∀ i, Weighted.act w (T s) v i - v i ≤ (3*Real.exp (s/8)*m) * v i := by
    intro i
    refine (sub_le_sub_right (growth h hv i hs.le) _).trans ?_
    rw [← sub_one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hv' i)
    rcases le_total 1 (s*t) with hc | hc
    · have : m = 1 := min_eq_left hc
      rw [this]; linarith
    · have : m = s*t := min_eq_right hc
      rw [this]
      have h₁ := Real.add_one_le_exp (-(s/8))
      have h₂ : Real.exp (s/8)*Real.exp (-(s/8)) = 1 := by rw [← Real.exp_add]; simp
      have h₃ := mul_le_mul_of_nonneg_left h₁ h8.le
      have h₄ : s ≤ s*t := le_mul_of_one_le_right hs.le ht
      nlinarith [mul_le_mul_of_nonneg_left h₄ h8.le]
  have hh := Weighted.increment_bound hw hv' (fun i j => h.symm s hs.le j i)
    (fun i => h.markov s hs.le i) (by positivity) g hg hd hr
  refine hh.trans ?_
  have := mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 144*Real.exp (s/8)*((t⁻¹)^4*E))
  change _ ≤ 144*Real.exp (s/8)*min 1 (Real.sqrt (s*t))*(t⁻¹)^4*E
  linarith

end Ordered.Profile.Built.Poly
end
