-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltPolyAvg

/-! The orders of the propagator rows, of the local polynomials and of the regular parts of the second polynomial and of its field derivative. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Poly
open Collars Curvature Pressure QuarticField Annular Thermal

variable {c : ℝ} {c' : ℕ → ℝ}

theorem norm_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} {q : ℕ} (hq : q ≠ 0)
    (hf : AEStronglyMeasurable f P) : eLpNorm f q P^q = ∫⁻ z, ENNReal.ofReal |f z|^q ∂P := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (q:NNReal)) (μ := P) (by exact_mod_cast hq) hf
  simpa only [ENNReal.coe_natCast,NNReal.coe_natCast,ENNReal.rpow_natCast,Real.eNorm_eq_ofReal_abs] using h

theorem norm_pow_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} {q : ℕ}
    (hq : q ≠ 0) (hf : AEStronglyMeasurable f P) (hi : Integrable (fun z => |f z|^q) P) :
    eLpNorm f q P^q = ENNReal.ofReal (∫ z, |f z|^q ∂P) := by
  rw [norm_pow hq hf,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => by positivity)]
  exact lintegral_congr fun z => (ENNReal.ofReal_pow (abs_nonneg _) _).symm

namespace Input
variable (I : Input c c')

/-- The scale graph at time t. -/
def S : Scale.Graph (Fin I.k) := scaled I.G I.T I.κ I.β I.heat.symm I.t

/-- The same graph with other coefficients. -/
def coef (lam b : Fin I.k → ℝ) : Scale.Graph (Fin I.k) := { I.S with lam := lam, b := b }

theorem coef_self : I.coef I.κ I.β = I.S := rfl
theorem coef_dot : I.coef I.a (fun _ => 0) = Polynomial.dotted I.S I.a := rfl

end Input

/-- The propagator. -/
def ker : Kern c c' := fun I => freeResolvent I.T I.t
def ker₂ : Kern c c' := fun I i j => freeResolvent I.T I.t i j^2
def ker₃ : Kern c c' := fun I i j => I.G.C i j^3 - freeResolvent I.T I.t i j^3
def kerH : Kern c c' := fun I => square I.G I.T I.t

theorem inv_t (I : Input c c') : (I.t)⁻¹ = I.τ^(-4:ℤ) := by
  rw [← I.τ_pow,zpow_neg]; norm_cast

theorem row_ker : Row (-4) 0 (ker (c := c) (c' := c')) :=
  ⟨fun I i j => freeResolvent_nonneg I.heat i j,2,two_pos.le,fun I i m hm => by
    refine (first_row I.heat I.ht (I.slow m (by omega)) i).trans_eq ?_
    rw [inv_t,pow_zero,mul_one]⟩

theorem row_ker₂ (hc : 0 ≤ c) : Row (-2) 0 (ker₂ (c := c) (c' := c')) :=
  ⟨fun I i j => sq_nonneg _,16*c,by positivity,fun I i m hm => by
    refine (second_row I.heat I.ht (I.slow m (by omega)) i).trans_eq ?_
    rw [I.τ_sqrt,zpow_neg,pow_zero,mul_one]
    norm_cast⟩

theorem row_kerH : Row (-8) 0 (kerH (c := c) (c' := c')) :=
  ⟨fun I i j => sq_nonneg' I.heat i j,4,by norm_num,fun I i m hm => by
    refine (sq_row I.heat I.ht (I.slow m (by omega)) i).trans_eq ?_
    rw [inv_t,pow_zero,mul_one,← zpow_natCast,← zpow_mul]
    norm_num⟩

theorem row_ker₃ : Row 0 1 (ker₃ (c := c) (c' := c')) :=
  ⟨fun I i j => by
      unfold ker₃
      rw [I.hs.free i j]
      have h := free_mono I.heat le_rfl I.ht i j
      exact sub_nonneg.mpr (pow_le_pow_left₀ h.1 h.2 3),
    672*c^2,by positivity,fun I i m hm => by
      refine le_trans (le_of_eq ?_) ((cube_row I.heat I.ht (I.slow m (by omega)) i).trans_eq ?_)
      · unfold Weighted.act ker₃
        exact Finset.sum_congr rfl fun j _ => by rw [I.hs.free i j]
      · rw [zpow_zero,pow_one,one_mul]⟩

/-- Coefficients with m powers of the weight. -/
structure Coef (m : ℕ) (lam b : Coeff c c') : Prop where
  lam : Tame 0 m 0 (fun I _ i => lam I i)
  b : Tame 0 m 0 (fun I _ i => b I i)

theorem coef_full (hc : 0 ≤ c) : Coef (c := c) (c' := c') 0 (fun I => I.κ) (fun I => I.β) where
  lam := Tame.const _ c hc fun I i => by
    have h := I.hs.quartic i
    have := inv_nonneg.mpr hc
    simpa [Input.size,abs_of_nonneg (this.trans h.1)] using h.2
  b := Tame.const _ c hc fun I i => by simpa [Input.size] using I.hs.bare i

theorem coef_dotted (hc : 0 ≤ c) : Coef (c := c) (c' := c') 1 (fun I => I.a) (fun _ _ => 0) where
  lam := Tame.const _ c hc fun I i => by simpa [Input.size] using I.hs.weight.change i
  b := Tame.const _ 0 le_rfl fun I i => by simp

theorem tame_x : Tame 1 0 0 (fun I : Input c c' => I.x) := by
  refine ⟨fun I i => I.hx.measurable i,fun q => ?_⟩
  rcases eq_or_ne q 0 with hq | hq
  · subst hq
    refine ⟨0,le_rfl,fun I i => ?_⟩
    rw [Nat.cast_zero,eLpNorm_exponent_zero (I.hx.measurable i)]
    exact bot_le
  · refine ⟨max 1 (c' q),by positivity,fun I i => ?_⟩
    refine (ENNReal.pow_le_pow_left_iff hq).mp ?_
    have h := I.hx.moments q i
    have hτ := I.τ_pos
    rw [norm_pow_integral hq (I.hx.measurable i) h.1,← ENNReal.ofReal_pow (by
      have := (I.size_pos 1 0 0 i).le
      positivity)]
    refine ENNReal.ofReal_le_ofReal (h.2.trans ?_)
    have e : I.t^((q:ℝ)/4) = I.τ^q := by
      have := I.τ_rpow (q:ℤ)
      push_cast at this
      rw [this,zpow_natCast]
    have e' : I.size 1 0 0 i = I.τ := by simp [Input.size]
    rw [e,e',mul_pow]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
      (le_self_pow₀ (le_max_left _ _) hq)) (by positivity)

theorem tame_D (hc : 0 ≤ c) : Tame 2 0 0 (fun (I : Input c c') _ i => I.S.D i) :=
  Tame.const _ (5*c) (by positivity) fun I i => by
    have h := freeResolvent_mass_diff I.heat le_rfl I.ht i i
    have e : I.S.D i = freeResolvent I.T 1 i i - freeResolvent I.T I.t i i := by
      change I.G.C i i - freeResolvent I.T I.t i i = _
      rw [I.hs.free i i]
    rw [e,abs_of_nonneg h.1]
    refine h.2.trans ?_
    have h₁ : 1 ≤ I.τ^2 := one_le_pow₀ I.one_le_τ
    have e' : I.size 2 0 0 i = I.τ^2 := by simp [Input.size]
    rw [I.τ_sqrt,e']
    nlinarith

section Local
variable (lam b : Coeff c c')

def D₁ : Field c c' := fun I z i => (I.coef (lam I) (b I)).deriv₁ i (I.x z i)
def D₂ : Field c c' := fun I z i => (I.coef (lam I) (b I)).deriv₂ i (I.x z i)
def D₃ : Field c c' := fun I z i => Polynomial.third (I.coef (lam I) (b I)) i (I.x z i)

variable {lam b} {m : ℕ}

theorem tame_D₁ (hc : 0 ≤ c) (h : Coef m lam b) : Tame 3 m 0 (D₁ lam b) := by
  have hx := tame_x (c := c) (c' := c')
  have h₁ := (h.lam.mul (((hx.mul hx).mul hx).sub (((tame_D hc).mul hx).smul 3))).smul 4
  have h₂ := ((h.b.mul hx).smul 2).weaken (n' := 0+(1+1+1)) (l' := 0+(0+0+0)) (by norm_num) (by norm_num)
  refine (h₁.add h₂).congr fun I z i => ?_
  change _ = 4*lam I i*(I.x z i^3 - 3*I.S.D i*I.x z i) + 2*b I i*I.x z i
  ring

theorem tame_D₂ (hc : 0 ≤ c) (h : Coef m lam b) : Tame 2 m 0 (D₂ lam b) := by
  have hx := tame_x (c := c) (c' := c')
  have h₁ := (h.lam.mul ((hx.mul hx).sub (tame_D hc))).smul 12
  have h₂ := (h.b.smul 2).weaken (n' := 0+(1+1)) (l' := 0+(0+0)) (by norm_num) (by norm_num)
  refine (h₁.add h₂).congr fun I z i => ?_
  change _ = 12*lam I i*(I.x z i^2 - I.S.D i) + 2*b I i
  ring

theorem tame_D₃ (h : Coef m lam b) : Tame 1 m 0 (D₃ lam b) := by
  refine ((h.lam.mul tame_x).smul 24).congr fun I z i => ?_
  change _ = 24*lam I i*I.x z i
  ring

end Local

section Regular
variable (lam b mu d : Coeff c c') (h : Field c c')

/-- The second polynomial without the cubic increment. -/
def reg : Field c c' := fun I z i =>
  96*(lam I i*I.x z i*Weighted.act I.G.w (ker₃ I) (mu I) i) -
    D₂ lam b I z i*Weighted.act I.G.w (ker I) (D₁ mu d I z) i -
    1/2*(D₃ lam b I z i*Weighted.act I.G.w (ker₂ I) (D₂ mu d I z) i)

/-- Its field derivative in the direction h. -/
def regH : Field c c' := fun I z i =>
  96*(lam I i*h I z i*Weighted.act I.G.w (ker₃ I) (mu I) i) -
    D₃ lam b I z i*h I z i*Weighted.act I.G.w (ker I) (D₁ mu d I z) i -
    D₂ lam b I z i*Weighted.act I.G.w (ker I) (fun j => D₂ mu d I z j*h I z j) i -
    12*(lam I i*h I z i*Weighted.act I.G.w (ker₂ I) (D₂ mu d I z) i) -
    1/2*(D₃ lam b I z i*Weighted.act I.G.w (ker₂ I) (fun j => D₃ mu d I z j*h I z j) i)

variable {lam b mu d h} {m m' m'' : ℕ}

theorem Tame.relabel {n n' : ℤ} {m m' l l' : ℕ} {f : Field c c'} (hf : Tame n m l f) (hn : n ≤ n')
    (hm : m = m') (hl : l ≤ l') : Tame n' m' l' f := by
  subst hm
  exact hf.weaken hn hl

theorem tame_reg (hc : 0 ≤ c) (h₁ : Coef m lam b) (h₂ : Coef m' mu d) (hm : m' ≤ 1) :
    Tame 1 (m+m') 1 (reg lam b mu d) := by
  have a := ((h₁.lam.mul tame_x).mul (Tame.kernel row_ker₃ h₂.lam hm)).smul 96
  have b := (tame_D₂ hc h₁).mul (Tame.kernel row_ker (tame_D₁ hc h₂) hm)
  have e := ((tame_D₃ h₁).mul (Tame.kernel (row_ker₂ hc) (tame_D₂ hc h₂) hm)).smul (1/2)
  exact ((a.relabel (m' := m+m') (by norm_num) (by ring) (by norm_num)).sub
    (b.relabel (by norm_num) (by ring) (by norm_num))).sub
      (e.relabel (by norm_num) (by ring) (by norm_num))

theorem tame_regH (hc : 0 ≤ c) (h₁ : Coef m lam b) (h₂ : Coef m' mu d) (hh : Tame (-5) m'' 0 h)
    (hm : m'+m'' ≤ 1) : Tame (-5) (m+m'+m'') 1 (regH lam b mu d h) := by
  have a := ((h₁.lam.mul hh).mul (Tame.kernel row_ker₃ h₂.lam (by omega))).smul 96
  have b := ((tame_D₃ h₁).mul hh).mul (Tame.kernel row_ker (tame_D₁ hc h₂) (by omega))
  have e := (tame_D₂ hc h₁).mul (Tame.kernel row_ker ((tame_D₂ hc h₂).mul hh) hm)
  have f := ((h₁.lam.mul hh).mul (Tame.kernel (row_ker₂ hc) (tame_D₂ hc h₂) (by omega))).smul 12
  have g := ((tame_D₃ h₁).mul (Tame.kernel (row_ker₂ hc) ((tame_D₃ h₂).mul hh) hm)).smul (1/2)
  exact ((((a.relabel (m' := m+m'+m'') (by norm_num) (by ring) (by norm_num)).sub
    (b.relabel (by norm_num) (by ring) (by norm_num))).sub
      (e.relabel (by norm_num) (by ring) (by norm_num))).sub
        (f.relabel (by norm_num) (by ring) (by norm_num))).sub
          (g.relabel (by norm_num) (by ring) (by norm_num))

end Regular

end Ordered.Profile.Built.Poly
end
