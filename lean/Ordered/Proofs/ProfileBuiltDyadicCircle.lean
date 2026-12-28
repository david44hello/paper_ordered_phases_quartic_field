-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlatRowsLine
public import Ordered.Proofs.ThermalOmitted
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.RingTheory.SimpleRing.Principal

/-! The heat kernel of a circle of fixed length. Its Fourier sum gives the quadratic bound at small distance, and periodization gives the limit of small mesh. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate
namespace Ordered.Profile.Built.Dyadic
open TimeWalk

variable {N : ℕ} [NeZero N] {ε s : ℝ}

/-- One character of the discrete circle. -/
def wave (k m : ZMod N) : ℂ := ZMod.stdAddChar (k*m)

def speed (ε : ℝ) (k : ZMod N) : ℝ := (2 - 2*(wave k 1).re)/ε^2

theorem wave_norm (k m : ZMod N) : ‖wave k m‖ = 1 := by
  unfold wave
  exact AddChar.norm_apply _ _

theorem wave_step (k m : ZMod N) :
    (wave k (m+1)).re + (wave k (m-1)).re = 2*(wave k m).re*(wave k 1).re := by
  have h₁ : wave k (m+1) = wave k m * wave k 1 := by
    unfold wave; rw [mul_add,AddChar.map_add_eq_mul]
  have h₂ : wave k (m-1) = wave k m * conj (wave k 1) := by
    unfold wave
    rw [sub_eq_add_neg,mul_add,AddChar.map_add_eq_mul,mul_neg,AddChar.map_neg_eq_conj]
  rw [h₁,h₂]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem speed_nonneg (ε : ℝ) (k : ZMod N) : 0 ≤ speed ε k := by
  have h := (Complex.re_le_norm (wave k 1)).trans_eq (wave_norm k 1)
  exact div_nonneg (by linarith) (sq_nonneg _)

theorem fourier (hN : 2 ≤ N) (he : 0 < ε) (s : ℝ) (m : ZMod N) :
    heat ε s 0 m = ((N:ℝ)*ε)⁻¹ * ∑ k : ZMod N, (wave k m).re * exp (-(s*speed ε k)) := by
  let u (s : ℝ) (m : ZMod N) := ((N:ℝ)*ε)⁻¹ * ∑ k : ZMod N, (wave k m).re * exp (-(s*speed ε k))
  have hu : Evolves ε u := by
    intro r i
    have hd (k : ZMod N) : HasDerivAt (fun a => (wave k i).re * exp (-(a*speed ε k)))
        ((wave k i).re * (exp (-(r*speed ε k)) * -speed ε k)) r := by
      have h := (((hasDerivAt_id' r).mul_const (speed ε k)).neg.exp).const_mul (wave k i).re
      simpa using! h
    have h := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hd k).const_mul ((N:ℝ)*ε)⁻¹
    refine h.congr_deriv ?_
    rw [generator_apply]
    dsimp only [u]
    rw [show ∀ c a b d : ℝ, (c*a + c*b - 2*(c*d))/ε^2 = c*((a+b-2*d)/ε^2) by intros; ring]
    congr 1
    rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_mul,wave_step]
    unfold speed
    ring
  have h0 (i : ZMod N) : u 0 i = heat ε 0 i 0 := by
    have hs := AddChar.sum_mulShift i (ZMod.isPrimitive_stdAddChar N)
    have hr := congrArg Complex.re hs
    rw [Complex.re_sum] at hr
    simp only [u,zero_mul,neg_zero,exp_zero,mul_one,wave,hr,heat_zero,ZMod.card]
    have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    by_cases hi : i = 0
    · simp [hi]; field_simp
    · simp [hi]
  rw [heat_symm hN he,← hu.unique (heat_evolves ε 0) hN he h0 s m]

/-- The kernel is largest on the diagonal and quadratic near it. -/
theorem circle_gap (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 < s) (m : ℤ) :
    0 ≤ heat (N := N) ε s 0 0 - heat ε s 0 (m : ZMod N) ∧
      heat (N := N) ε s 0 0 - heat ε s 0 (m : ZMod N) ≤ ((m:ℝ)*ε)^2/s * heat (N := N) ε (s/2) 0 0 := by
  have hn : 0 < (N:ℝ)*ε := mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) he
  have h0 (k : ZMod N) : (wave k 0).re = 1 := by simp [wave]
  have hw (z : ℂ) (hz : ‖z‖ = 1) : 1 - z.re = ‖1-z‖^2/2 := by
    have h1 := Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at h1
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im]
    linarith
  have hp (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) : ‖1-z^n‖ ≤ n*‖1-z‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : 1 - z^(n+1) = (1-z^n) + z^n*(1-z) := by ring
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_pow,hz,one_pow,one_mul]
      push_cast
      linarith
  have hc (k : ZMod N) : 1 - (wave k (m : ZMod N)).re ≤ (m:ℝ)^2 * (1-(wave k 1).re) := by
    have hq : ‖1 - wave k (m : ZMod N)‖ = ‖1 - wave k 1^m.natAbs‖ := by
      have ha : wave k ((m.natAbs:ℤ) : ZMod N) = wave k 1^m.natAbs := by
        unfold wave
        rw [mul_one,← AddChar.map_nsmul_eq_pow]
        congr 1
        rw [nsmul_eq_mul,mul_comm,Int.cast_natCast]
      rcases Int.natAbs_eq m with h | h
      · rw [← ha,← h]
      · rw [← ha]
        have hb : wave k (m : ZMod N) = conj (wave k ((m.natAbs:ℤ) : ZMod N)) := by
          unfold wave
          rw [← AddChar.map_neg_eq_conj]
          congr 1
          conv_lhs => rw [h]
          push_cast; ring
        rw [hb,← Complex.norm_conj (1 - wave k ((m.natAbs:ℤ) : ZMod N))]
        simp
    rw [hw _ (wave_norm _ _),hw _ (wave_norm _ _),hq]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hp (wave k 1) (wave_norm _ _) m.natAbs) 2
    have h3 : ((m.natAbs:ℕ):ℝ)^2 = (m:ℝ)^2 := by
      rw [Nat.cast_natAbs]; push_cast; exact sq_abs _
    rw [mul_pow,h3] at h2
    linarith
  have hd : heat (N := N) ε s 0 0 - heat ε s 0 (m : ZMod N) = ((N:ℝ)*ε)⁻¹ *
      ∑ k : ZMod N, (1 - (wave k (m : ZMod N)).re) * exp (-(s*speed ε k)) := by
    rw [fourier hN he,fourier hN he,← mul_sub,← Finset.sum_sub_distrib]
    simp only [h0]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hd]
  constructor
  · refine mul_nonneg (inv_pos.mpr hn).le (Finset.sum_nonneg fun k _ => mul_nonneg ?_ (exp_pos _).le)
    have h := (Complex.re_le_norm (wave k (m : ZMod N))).trans_eq (wave_norm k _)
    linarith
  · rw [fourier hN he (s/2) 0,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hn).le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [h0,one_mul]
    have hr := speed_nonneg ε k
    have h1 : 1-(wave k 1).re = ε^2*speed ε k/2 := by unfold speed; field_simp
    have h2 : s*speed ε k/2 ≤ exp (s*speed ε k/2) := by linarith [add_one_le_exp (s*speed ε k/2)]
    have h3 : exp (-(s*speed ε k)) = exp (-(s/2*speed ε k))*exp (-(s*speed ε k/2)) := by
      rw [← exp_add]; congr 1; ring
    have h4 : s*speed ε k/2*exp (-(s*speed ε k/2)) ≤ 1 := by
      rw [exp_neg,← div_eq_mul_inv]
      exact (div_le_one (exp_pos _)).mpr h2
    calc
      _ ≤ ((m:ℝ)^2*(ε^2*speed ε k/2))*exp (-(s*speed ε k)) := by
        rw [← h1]; exact mul_le_mul_of_nonneg_right (hc k) (exp_pos _).le
      _ = ((m:ℝ)*ε)^2/s*exp (-(s/2*speed ε k))*(s*speed ε k/2*exp (-(s*speed ε k/2))) := by
        rw [h3]; field_simp
      _ ≤ ((m:ℝ)*ε)^2/s*exp (-(s/2*speed ε k))*1 := by gcongr
      _ = _ := mul_one _

/-- Decay of the line kernel, at any time. -/
theorem line_tail (he : 0 < ε) (hs : 0 < s) (m : ℤ) :
    LineWalk.heat ε s m * ((m:ℝ)*ε)^2 ≤ 48*(s+√s) := by
  let N := max 2 (max (2*m.natAbs+1) ⌈ε⁻¹⌉₊)
  have hN : 2 ≤ N := le_max_left _ _
  have h1 : 2*m.natAbs+1 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : ⌈ε⁻¹⌉₊ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have : NeZero N := ⟨by omega⟩
  have hp : 1 ≤ (N:ℝ)*ε := by
    have h := (Nat.le_ceil ε⁻¹).trans (Nat.cast_le (α := ℝ) |>.mpr h2)
    calc
      1 = ε⁻¹*ε := (inv_mul_cancel₀ he.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h he.le
  have hh := half_pos hs
  have hB (i j : ZMod N) : heat ε (s/2) i j ≤ 3*(1+(√(s/2))⁻¹) := diagonal hN he hp hh i j
  have hd := split_displacement hN he hh.le (by positivity) hB 0 (m : ZMod N)
  rw [add_halves] at hd
  have hc : circle ε (0 : ZMod N) (m : ZMod N)^2 = ((m:ℝ)*ε)^2 := by
    have hv : ((m : ZMod N) - 0).valMinAbs = m := by
      rw [sub_zero]
      exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by omega,by omega⟩
    unfold circle
    rw [hv,mul_pow,Nat.cast_natAbs,Int.cast_abs,sq_abs]
    ring
  rw [hc] at hd
  have hl : LineWalk.heat ε s m ≤ heat ε s 0 (m : ZMod N) := LineWalk.le_cyclic hN he hs.le m
  have hq := Real.sqrt_pos.mpr hs
  have h5 : s*(√(s/2))⁻¹ ≤ 2*√s := by
    rw [Real.sqrt_div hs.le,inv_div,mul_div_assoc']
    rw [div_le_iff₀ hq]
    have h6 := Real.mul_self_sqrt hs.le
    have h7 : √(2:ℝ) ≤ 2 := by rw [sqrt_le_iff]; norm_num
    nlinarith
  calc
    _ ≤ heat ε s 0 (m : ZMod N) * ((m:ℝ)*ε)^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    _ ≤ 8*(3*(1+(√(s/2))⁻¹))*(s/2) := hd
    _ = 12*s + 12*(s*(√(s/2))⁻¹) := by ring
    _ ≤ _ := by linarith

/-- The circle kernel in the limit of small mesh. -/
def theta (H s x : ℝ) : ℝ := ∑' j : ℤ, Flat.gauss s (x + j*H)

theorem circle_limit {H x : ℝ} (hH : 0 < H) (hx : |x| ≤ H) (hs : 0 < s) {N : ℕ → ℕ} [∀ i, NeZero (N i)]
    {ε : ℕ → ℝ} (he : ∀ i, 0 < ε i) (h0 : Tendsto ε atTop (𝓝 0)) (hN : ∀ i, (N i:ℝ)*ε i = H)
    {m : ℕ → ℤ} (hm : Tendsto (fun i => (m i:ℝ)*ε i) atTop (𝓝 x)) :
    Tendsto (fun i => heat (N := N i) (ε i) s 0 (m i : ZMod (N i))) atTop (𝓝 (theta H s x)) := by
  let F (i : ℕ) (j : ℤ) := LineWalk.heat (ε i) s (m i + j*N i)
  have hF (i) : ∑' j, F i j = heat (N := N i) (ε i) s 0 (m i : ZMod (N i)) :=
    (LineWalk.periodization (N i) (he i) hs.le (m i)).tsum_eq
  simp_rw [← hF]
  have hp (i : ℕ) (j : ℤ) : (((m i + j*N i : ℤ)):ℝ)*ε i = (m i:ℝ)*ε i + j*H := by
    rw [← hN i]; push_cast; ring
  let c := 48*(s+√s)
  have hc : 0 < c := by have := Real.sqrt_pos.mpr hs; positivity
  let b (j : ℤ) : ℝ := if j.natAbs ≤ 3 then (√s)⁻¹ else c*4/H^2*(1/(j:ℝ)^2)
  have hb : Summable b := by
    have h1 : Summable fun j : ℤ => c*4/H^2*(1/(j:ℝ)^2) :=
      (Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _
    refine (Set.Finite.summable_compl_iff (s := {j : ℤ | j.natAbs ≤ 3}) ?_).mp ?_
    · refine (Set.finite_Icc (-3:ℤ) 3).subset fun j hj => ?_
      change j.natAbs ≤ 3 at hj
      exact ⟨by omega,by omega⟩
    · refine (h1.subtype _).congr fun j => ?_
      exact (ite_eq_right j.property).symm
  refine tendsto_tsum_of_dominated_convergence hb (fun j => ?_) ?_
  · refine Flat.heat_limit hs (Eventually.of_forall he) h0 ?_
    simp only [hp]
    exact hm.add_const _
  · have h1 : ∀ᶠ i in atTop, |(m i:ℝ)*ε i| < 2*H :=
      hm.abs.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1] with i hi j
    have hn := LineWalk.nonneg (he i) hs.le (m i + j*N i)
    rw [Real.norm_of_nonneg hn]
    dsimp only [b]
    split_ifs with hj
    · exact Flat.heat_root (he i) hs _
    · have hj' : (4:ℝ) ≤ |(j:ℝ)| := by
        have h2 : 4 ≤ j.natAbs := by omega
        have h3 : ((4:ℕ):ℝ) ≤ (j.natAbs:ℝ) := Nat.cast_le.mpr h2
        rw [Nat.cast_natAbs,Int.cast_abs] at h3
        exact_mod_cast h3
      have ht := line_tail (he i) hs (m i + j*N i)
      rw [hp] at ht
      have h2 : |(j:ℝ)| * H/2 ≤ |(m i:ℝ)*ε i + j*H| := by
        have h3 := abs_sub_abs_le_abs_sub ((j:ℝ)*H) (-((m i:ℝ)*ε i))
        rw [abs_neg,abs_mul,abs_of_pos hH,sub_neg_eq_add,add_comm] at h3
        nlinarith
      have h4 : ((j:ℝ)*H)^2/4 ≤ ((m i:ℝ)*ε i + j*H)^2 := by
        have h5 := pow_le_pow_left₀ (by positivity) h2 2
        rw [sq_abs,div_pow,mul_pow,sq_abs] at h5
        rw [mul_pow]
        linarith
      have h6 : 0 < (j:ℝ)^2 := by
        rw [← sq_abs]; exact pow_pos (by linarith) 2
      have h7 : LineWalk.heat (ε i) s (m i + j*N i) * (((j:ℝ)*H)^2/4) ≤ c :=
        (mul_le_mul_of_nonneg_left h4 hn).trans ht
      calc
        _ ≤ c/(((j:ℝ)*H)^2/4) := (le_div_iff₀ (by
          rw [mul_pow]; exact div_pos (mul_pos h6 (pow_pos hH 2)) (by norm_num))).mpr h7
        _ = _ := by
          have h8 : (j:ℝ) ≠ 0 := fun h => by simp [h] at h6
          field_simp

end Ordered.Profile.Built.Dyadic
end
