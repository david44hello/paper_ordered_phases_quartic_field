-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltPolyTame

/-! The averaged moments: triangle inequality, scalars and the product with a tame field. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Poly
open Collars Curvature Pressure QuarticField Annular Thermal

variable {c : ℝ} {c' : ℕ → ℝ}

/-- The moment of order q, averaged with the localization weight. -/
def Avg (q : ℕ) (n : ℤ) (l : ℕ) (f : Field c c') : Prop :=
  (∀ I i, AEStronglyMeasurable (fun z => f I z i) I.P) ∧ ∃ d, 0 ≤ d ∧ ∀ I : Input c c',
    ∑ i, ENNReal.ofReal (I.G.w i * I.v i / I.M) * eLpNorm (fun z => f I z i) q I.P^q ≤
      ENNReal.ofReal (d * (I.τ^n * ell I.t^l))^q

namespace Input
variable (I : Input c c')

theorem scale_pos (n : ℤ) (l : ℕ) : 0 < I.τ^n * ell I.t^l :=
  mul_pos (zpow_pos I.τ_pos _) (pow_pos (zero_lt_one.trans_le I.one_le_ell) _)

theorem mean_nonneg (i : Fin I.k) : 0 ≤ I.G.w i * I.v i / I.M :=
  div_nonneg (mul_nonneg (I.G.weight i) (I.v_pos i).le) I.hs.weight.mass_pos.le

theorem mean : ∑ i, ENNReal.ofReal (I.G.w i * I.v i / I.M) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => I.mean_nonneg i,
    mean_one I.hs.weight.mass I.hs.weight.mass_pos,ENNReal.ofReal_one]

end Input

namespace Avg
variable {q : ℕ} {n n' : ℤ} {l l' : ℕ} {f g : Field c c'}

theorem congr (hf : Avg q n l f) (h : ∀ I z i, f I z i = g I z i) : Avg q n l g := by
  have : f = g := funext fun I => funext fun z => funext fun i => h I z i
  rwa [← this]

theorem of_tame (hf : Tame n 0 l f) (q : ℕ) : Avg q n l f := by
  obtain ⟨d,hd,h⟩ := hf.2 q
  refine ⟨hf.1,d,hd,fun I => ?_⟩
  calc
    _ ≤ ∑ i, ENNReal.ofReal (I.G.w i * I.v i / I.M) *
        ENNReal.ofReal (d * (I.τ^n * ell I.t^l))^q := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_right (pow_le_pow_left ?_ q) _
      simpa [Input.size] using h I i
    _ = _ := by rw [← Finset.sum_mul,I.mean,one_mul]

theorem weaken (hf : Avg q n l f) (hn : n ≤ n') (hl : l ≤ l') : Avg q n' l' f := by
  obtain ⟨d,hd,h⟩ := hf.2
  refine ⟨hf.1,d,hd,fun I => (h I).trans (pow_le_pow_left (ENNReal.ofReal_le_ofReal ?_) q)⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul (zpow_le_zpow_right₀ I.one_le_τ hn)
    (pow_le_pow_right₀ I.one_le_ell hl) (pow_nonneg (zero_le_one.trans I.one_le_ell) _)
    (zpow_nonneg I.τ_pos.le _)) hd

theorem add_pow (a b : ℝ≥0∞) (q : ℕ) : (a+b)^q ≤ 2^q*(a^q+b^q) := by
  have h : a+b ≤ 2*max a b := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (pow_le_pow_left h q).trans ?_
  rw [mul_pow]
  refine mul_le_mul_right ?_ _
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

theorem add (hq : 1 ≤ q) (hf : Avg q n l f) (hg : Avg q n l g) :
    Avg q n l (fun I z i => f I z i + g I z i) := by
  obtain ⟨d,hd,h⟩ := hf.2
  obtain ⟨e,he,h'⟩ := hg.2
  refine ⟨fun I i => (hf.1 I i).add (hg.1 I i),2*(d+e),by positivity,fun I => ?_⟩
  have hp := (I.scale_pos n l).le
  calc
    _ ≤ ∑ i, ENNReal.ofReal (I.G.w i * I.v i / I.M) * (2^q*(eLpNorm (fun z => f I z i) q I.P^q +
        eLpNorm (fun z => g I z i) q I.P^q)) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_right ?_ _
      exact (pow_le_pow_left (eLpNorm_add_le (by exact_mod_cast hq)) q).trans (add_pow _ _ q)
    _ = 2^q*(∑ i, ENNReal.ofReal (I.G.w i * I.v i / I.M) * eLpNorm (fun z => f I z i) q I.P^q +
        ∑ i, ENNReal.ofReal (I.G.w i * I.v i / I.M) * eLpNorm (fun z => g I z i) q I.P^q) := by
      rw [← Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 2^q*(ENNReal.ofReal (d * (I.τ^n * ell I.t^l))^q + ENNReal.ofReal (e * (I.τ^n * ell I.t^l))^q) :=
      mul_le_mul_right (add_le_add (h I) (h' I)) _
    _ ≤ 2^q*(ENNReal.ofReal (d * (I.τ^n * ell I.t^l)) + ENNReal.ofReal (e * (I.τ^n * ell I.t^l)))^q :=
      mul_le_mul_right (pow_add_pow_le bot_le bot_le (by omega)) _
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg hd hp) (mul_nonneg he hp),← mul_pow]
      congr 1
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul two_pos.le]
      congr 1
      ring

theorem smul (r : ℝ) (hf : Avg q n l f) : Avg q n l (fun I z i => r * f I z i) := by
  obtain ⟨d,hd,h⟩ := hf.2
  refine ⟨fun I i => (hf.1 I i).const_mul r,|r| * d,by positivity,fun I => ?_⟩
  have e : ∀ i, eLpNorm (fun z => r * f I z i) q I.P = ENNReal.ofReal |r| * eLpNorm (fun z => f I z i) q I.P :=
    fun i => by
      rw [← Real.eNorm_eq_ofReal_abs,← eLpNorm_const_smul]
      rfl
  simp_rw [e,mul_pow]
  calc
    _ = ENNReal.ofReal |r|^q * ∑ i, ENNReal.ofReal (I.G.w i * I.v i / I.M) *
        eLpNorm (fun z => f I z i) q I.P^q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := (mul_le_mul_right (h I) _).trans_eq (by
      rw [← mul_pow,← ENNReal.ofReal_mul (abs_nonneg r)]
      congr 2
      ring)

theorem sub (hq : 1 ≤ q) (hf : Avg q n l f) (hg : Avg q n l g) :
    Avg q n l (fun I z i => f I z i - g I z i) :=
  (hf.add hq (hg.smul (-1))).congr fun _ _ _ => by ring

/-- Hölder with a factor bounded at each vertex. -/
theorem tame_mul (hf : Tame n 0 l f) (hg : Avg 4 n' l' g) :
    Avg 2 (n+n') (l+l') (fun I z i => f I z i * g I z i) := by
  obtain ⟨d,hd,h⟩ := hf.2 4
  obtain ⟨e,he,h'⟩ := hg.2
  refine ⟨fun I i => (hf.1 I i).mul (hg.1 I i),d*e,mul_nonneg hd he,fun I => ?_⟩
  have : ENNReal.HolderTriple ((4:ℕ):ℝ≥0∞) ((4:ℕ):ℝ≥0∞) ((2:ℕ):ℝ≥0∞) := ⟨by
    rw [show ((4:ℕ):ℝ≥0∞) = 2*2 by norm_num,ENNReal.mul_inv (Or.inl two_ne_zero)
      (Or.inl ENNReal.ofNat_ne_top),← add_mul,ENNReal.inv_two_add_inv_two,one_mul]
    norm_num⟩
  let ρ := fun i => ENNReal.ofReal (I.G.w i * I.v i / I.M)
  let y := fun i => eLpNorm (fun z => g I z i) (4:ℕ) I.P
  let D := ENNReal.ofReal (d * (I.τ^n * ell I.t^l))
  let E := ENNReal.ofReal (e * (I.τ^n' * ell I.t^l'))
  have hJ : (∑ i, ρ i * y i^2)^2 ≤ E^4 := by
    have := ENNReal.rpow_arith_mean_le_arith_mean_rpow Finset.univ ρ (fun i => y i^2) I.mean
      (p := (2:ℕ)) (by norm_num)
    simp only [ENNReal.rpow_natCast,← pow_mul] at this
    exact this.trans (h' I)
  have hJ' : ∑ i, ρ i * y i^2 ≤ E^2 := by
    by_contra hh
    push Not at hh
    have := ENNReal.pow_lt_pow_left two_ne_zero hh
    rw [← pow_mul] at this
    exact absurd hJ (not_le.mpr this)
  calc
    _ ≤ ∑ i, ρ i * (D * y i)^2 := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_right (pow_le_pow_left ?_ 2) _
      refine (eLpNorm_smul_le_mul_eLpNorm (p := ((4:ℕ):ℝ≥0∞)) (q := ((4:ℕ):ℝ≥0∞))
        (hf.1 I i) (hg.1 I i)).trans (mul_le_mul_left ?_ _)
      simpa [Input.size] using h I i
    _ = D^2 * ∑ i, ρ i * y i^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ D^2*E^2 := mul_le_mul_right hJ' _
    _ = _ := by
      rw [← mul_pow,← ENNReal.ofReal_mul (mul_nonneg hd (I.scale_pos n l).le)]
      congr 2
      rw [zpow_add₀ I.τ_pos.ne',pow_add]
      ring

end Avg

end Ordered.Profile.Built.Poly
end
