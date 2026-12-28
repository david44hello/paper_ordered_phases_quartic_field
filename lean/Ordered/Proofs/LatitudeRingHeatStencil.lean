-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesSpatial
public import Ordered.Proofs.LatitudeRingHeatAxis
public import Ordered.Proofs.LatitudeRingHeatTight

/-! Exact stencils of the three parts of the graph Laplacian on sampled products. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace Ordered.Charts.RingHeat
open Latitude

theorem change_lap {ι : Type*} [Fintype ι] (G : Mesh ι) {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i)
    (u : ι → ℝ) (i : ι) :
    (G.change fun j => ρ j^2).lap u i =
      (G.lap (fun j => ρ j * u j) i - u i * G.lap ρ i) / ρ i^5 := by
  have h := G.conjugate (f := fun j => ρ j^2) (fun j => sq_pos_of_pos (hρ j)) u i
  have hs : (fun j => √(ρ j^2)) = ρ := funext fun j => sqrt_sq (hρ j).le
  have hl : Mesh.liftField (fun j => ρ j^2) u = fun j => ρ j * u j :=
    funext fun j => by rw [Mesh.liftField, sqrt_sq (hρ j).le]
  rw [Mesh.pot, hs, hl, sqrt_sq (hρ i).le] at h
  have := (hρ i).ne'
  rw [eq_sub_of_add_eq h]
  field_simp
  ring

section Cyclic
variable {N : ℕ} [NeZero N] {T : ℝ} {u : ℝ → ℝ}

theorem cyclic_next (hp : Function.Periodic u T) (t : ZMod N) :
    u ((t+1).val * (T/N)) = u (t.val * (T/N) + T/N) := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  by_cases ht : t.val + 1 < N
  · rw [Nat.mod_eq_of_lt ht]; push_cast; ring_nf
  · have he : t.val + 1 = N := by have := ZMod.val_lt t; omega
    have h1 : (t.val : ℝ) = N - 1 := by
      have : ((t.val + 1 : ℕ) : ℝ) = N := congrArg Nat.cast he
      push_cast at this
      linarith
    rw [he, Nat.mod_self, Nat.cast_zero, zero_mul, h1,
      show ((N:ℝ)-1) * (T/N) + T/N = 0 + T by field_simp; ring, hp]

theorem cyclic_prev (hp : Function.Periodic u T) (t : ZMod N) :
    u ((t-1).val * (T/N)) = u (t.val * (T/N) - T/N) := by
  have hp' : Function.Periodic (fun x => u (x - T/N)) T := fun x => by
    change u (x + T - T/N) = u (x - T/N)
    rw [show x + T - T/N = x - T/N + T by ring, hp]
  have h := cyclic_next hp' (t-1)
  rw [sub_add_cancel, add_sub_cancel_right] at h
  exact h.symm

end Cyclic

/-- The curvature factor of the centered cells. -/
def shape (n : ℕ) := cos (halfAngle n) * (halfAngle n / sin (halfAngle n))

theorem shape_limit : Tendsto shape atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => halfAngle n) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat π).div_const 2
    simpa [halfAngle] using this
  have h1 : Tendsto (fun n : ℕ => halfAngle n / sin (halfAngle n)) atTop (𝓝 1) := by
    have hs : Tendsto (fun x : ℝ => sin x / x) (𝓝[≠] 0) (𝓝 1) := by
      have := (hasDerivAt_sin 0).tendsto_slope_zero
      simpa [div_eq_inv_mul] using this
    have h2 : Tendsto (fun n : ℕ => halfAngle n) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h0, ?_⟩
      filter_upwards [eventually_ge_atTop 2] with n hn
      exact (half_bounds hn).1.ne'
    have h3 := (hs.comp h2).inv₀ one_ne_zero
    simpa [Function.comp_def, inv_div] using h3
  have h2 := ((continuous_cos.tendsto 0).comp h0).mul h1
  rw [cos_zero, one_mul] at h2
  exact h2

variable {R : ℝ} {n m : ℕ} [NeZero m]

omit [NeZero m] in
/-- The meridian part on a sampled function of the polar angle. -/
theorem meridian_lap (hR : 0 < R) (hn : 2 ≤ n) (h : ℝ → ℝ) (i : Fin n) :
    (RingModes.merMesh R n).lap (fun j => h (midAngle j)) i =
      (shape n * ((2*h (midAngle i) - h (midAngle i + π/n) - h (midAngle i - π/n))/(π/n)^2) -
        cos (midAngle i) / sin (midAngle i) *
          ((h (midAngle i + π/n) - h (midAngle i - π/n))/(2*(π/n)))) / R^2 := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have mid (j : Fin n) : midAngle j = (j.val + 1/2) * (π/n) := by
    unfold midAngle angle; push_cast; ring
  have s1 : ∑ j, meridian R i j * (h (midAngle i) - h (midAngle j)) =
      rim R n (i.val+1) / width R n * (h (midAngle i) - h (midAngle i + π/n)) := by
    by_cases hi : i.val + 1 < n
    · rw [Finset.sum_eq_single ⟨i.val+1,hi⟩]
      · rw [show midAngle (⟨i.val+1,hi⟩ : Fin n) = midAngle i + π/n by
          rw [mid, mid]; push_cast; ring]
        simp [meridian, rim]
      · intro j _ hj
        have : i.val + 1 ≠ j.val := fun e => hj (Fin.ext e.symm)
        simp [meridian, this]
      · simp
    · have he : i.val + 1 = n := by have := i.2; omega
      rw [he, rim_pole R hn, zero_div, zero_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : i.val + 1 ≠ j.val := by have := j.2; omega
      simp [meridian, this]
  have s2 : ∑ j, meridian R j i * (h (midAngle i) - h (midAngle j)) =
      rim R n i.val / width R n * (h (midAngle i) - h (midAngle i - π/n)) := by
    by_cases hi : 0 < i.val
    · let k : Fin n := ⟨i.val-1, by have := i.2; omega⟩
      have hk : k.val + 1 = i.val := by change i.val - 1 + 1 = i.val; omega
      rw [Finset.sum_eq_single k]
      · rw [show midAngle k = midAngle i - π/n by
          rw [mid, mid, ← hk]; push_cast; ring]
        simp [meridian, rim, hk]
      · intro j _ hj
        have : j.val + 1 ≠ i.val := fun e => hj (Fin.ext (by omega))
        simp [meridian, this]
      · simp
    · have he : i.val = 0 := by omega
      rw [he, rim_zero, zero_div, zero_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [meridian, he]
  have hw := width_pos hR hn
  have hh := (half_bounds hn).1
  have hsh : 0 < sin (halfAngle n) :=
    sin_pos_of_pos_of_lt_pi hh (by linarith [(half_bounds hn).2, pi_pos])
  have hsm : 0 < sin (midAngle i) := by
    have := radius_pos hR hn i
    change 0 < R * sin (midAngle i) at this
    exact pos_of_mul_pos_right this hR.le
  have e1 : rim R n (i.val+1) = R * (sin (midAngle i) * cos (halfAngle n) +
      cos (midAngle i) * sin (halfAngle n)) := by
    rw [rim, (midpoint i).2, sin_add]
  have e2 : rim R n i.val = R * (sin (midAngle i) * cos (halfAngle n) -
      cos (midAngle i) * sin (halfAngle n)) := by
    rw [rim, (midpoint i).1, sin_sub]
  have e3 : width R n = 2 * R * halfAngle n := by unfold width halfAngle; ring
  have e4 : π/n = 2 * halfAngle n := by unfold halfAngle; ring
  change (∑ j, (meridian R i j + meridian R j i) * (h (midAngle i) - h (midAngle j))) /
    weight R i = _
  simp only [add_mul, Finset.sum_add_distrib]
  rw [s1, s2, weight_eq, e1, e2, e3, chord, e4, shape]
  change _ / (2 * R * sin (halfAngle n) * (R * sin (midAngle i))) = _
  field_simp
  ring

/-- Zonal factors. -/
def zonal (k a : ℕ) (x : ℝ) := sin x^k * cos x^a
def zonal1 (k a : ℕ) (x : ℝ) := k * zonal (k-1) (a+1) x - a * zonal (k+1) (a-1) x
def zonal2 (k a : ℕ) (x : ℝ) := k * zonal1 (k-1) (a+1) x - a * zonal1 (k+1) (a-1) x

theorem zonal_deriv (k a : ℕ) (x : ℝ) : HasDerivAt (zonal k a) (zonal1 k a x) x := by
  refine (((hasDerivAt_sin x).pow k).mul ((hasDerivAt_cos x).pow a)).congr_deriv ?_
  unfold zonal1 zonal
  simp only [Pi.pow_apply]
  ring

theorem zonal_deriv2 (k a : ℕ) (x : ℝ) : HasDerivAt (zonal1 k a) (zonal2 k a x) x :=
  ((zonal_deriv _ _ x).const_mul _).sub ((zonal_deriv _ _ x).const_mul _)

theorem zonal_cont (k a : ℕ) : Continuous (zonal k a) := by unfold zonal; fun_prop
theorem zonal2_cont (k a : ℕ) : Continuous (zonal2 k a) := by
  unfold zonal2 zonal1 zonal; fun_prop

theorem zonal_periodic (k a : ℕ) : Function.Periodic (zonal k a) (2*π) := fun x => by
  simp [zonal]

theorem zonal_le (k a : ℕ) (x : ℝ) : |zonal k a x| ≤ 1 := by
  rw [zonal, abs_mul, abs_pow, abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one x)) (by positivity)
    (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one x))

def degree (k a : ℕ) : ℝ := (a+k)*(a+k+1)

/-- The angular equation. The second term lowers the degree by two. -/
theorem zonal_equation (k a : ℕ) {x : ℝ} (hs : sin x ≠ 0) :
    -zonal2 k a x - cos x/sin x * zonal1 k a x + k^2/sin x^2 * zonal k a x =
      degree k a * zonal k a x - a*(a-1) * zonal k (a-2) x := by
  have hc := sin_sq_add_cos_sq x
  have key : sin x^2 * zonal2 k a x + sin x * cos x * zonal1 k a x - k^2 * zonal k a x +
      sin x^2 * (degree k a * zonal k a x - a*(a-1) * zonal k (a-2) x) = 0 := by
    unfold zonal2 zonal1 zonal degree
    generalize sin x = S at *
    generalize cos x = C at *
    rcases a with _ | _ | a
    · rcases k with _ | _ | k
      · norm_num
      · norm_num
        linear_combination S * hc
      · simp only [Nat.add_sub_cancel, show k+1+1-1 = k+1 from rfl]
        push_cast
        linear_combination (S^(k+2) * (k+2)^2) * hc
    · rcases k with _ | _ | k
      · norm_num
        ring
      · norm_num
        linear_combination (S * C) * hc
      · simp only [Nat.add_sub_cancel, show k+1+1-1 = k+1 from rfl]
        push_cast
        linear_combination (S^(k+2) * C * (k+2)^2) * hc
    · rcases k with _ | _ | k
      · simp only [show a+1+1-1 = a+1 from rfl, show a+1-1 = a from rfl, show a+1+1-2 = a from rfl]
        push_cast
        linear_combination (C^a * ((a+2)*(a+1)*S^2)) * hc
      · simp only [show a+1+1-1 = a+1 from rfl, show a+1-1 = a from rfl, show a+1+1-2 = a from rfl]
        push_cast
        linear_combination (S * C^a * (C^2 + (a+2)*(a+1)*S^2)) * hc
      · simp only [show a+1+1-1 = a+1 from rfl, show a+1-1 = a from rfl, show a+1+1-2 = a from rfl,
          show k+1+1-1 = k+1 from rfl]
        push_cast
        linear_combination (S^(k+2) * C^a * ((k+2)^2*C^2 + (a+2)*(a+1)*S^2)) * hc
  field_simp
  linear_combination -key

end Ordered.Charts.RingHeat
end
