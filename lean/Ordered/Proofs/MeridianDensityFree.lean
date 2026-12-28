-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityFock
public import Ordered.Proofs.MeridianDensityRings

/-! Section 22. The untwisted and twisted free gaps on symmetric chaos. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

/-- A diagonal direct sum of contractions, including varying sector spaces. -/
def blocks {I : Type} {F : I → Type} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℂ (F i)] (T : ∀ i, F i →L[ℂ] F i)
    (h : ∀ i x, ‖T i x‖ ≤ ‖x‖) : lp F 2 →L[ℂ] lp F 2 :=
  let L : lp F 2 →ₗ[ℂ] lp F 2 :=
    { toFun := fun v => ⟨fun i => T i (v i), (lp.memℓp v).mono' (fun i => h i (v i))⟩
      map_add' := fun u v => lp.ext (funext fun i => map_add (T i) (u i) (v i))
      map_smul' := fun c u => lp.ext (funext fun i => map_smul (T i) c (u i)) }
  L.mkContinuous 1 (fun v => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (fun i => h i (v i)))

theorem blocks_apply {I : Type} {F : I → Type} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℂ (F i)] (T : ∀ i, F i →L[ℂ] F i)
    (h : ∀ i x, ‖T i x‖ ≤ ‖x‖) (v : lp F 2) (i : I) : blocks T h v i = T i (v i) := rfl

def charge {ι : Type} {m : ℕ} (w : Word ι m) := ∑ i, (w i).1

def sector (ι : Type) (n : ℤ) : Submodule ℂ (Fock ι) where
  carrier := {v | ∀ m (w : Word ι m), charge w ≠ n → (v m).val w = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {x y} hx hy m w h := by
    change (x m).val w + (y m).val w = 0
    rw [hx m w h,hy m w h,zero_add]
  smul_mem' c x hx m w h := by
    change c * (x m).val w = 0
    rw [hx m w h,mul_zero]

theorem vacuum_zero (ι : Type) : vacuum ι ∈ sector ι 0 := by
  intro m w hn
  cases m with
  | zero => exact (hn (by simp [charge])).elim
  | succ m =>
    rw [vacuum, lp.single_apply_ne _ _ _ (Nat.succ_ne_zero _)]
    rfl

structure Symbol (ι : Type) where
  value : Modes ι → ℂ
  bound : ∀ i, ‖value i‖ ≤ 1

namespace Symbol
variable {ι : Type} (D : Symbol ι) {m : ℕ}

def multiplier (w : Word ι m) : ℂ := ∏ i, D.value (w i)

theorem invariant (w : Word ι m) (σ : Equiv.Perm (Fin m)) :
    D.multiplier (w ∘ σ) = D.multiplier w :=
  Equiv.prod_comp σ (fun i => D.value (w i))

theorem norm_le (w : Word ι m) : ‖D.multiplier w‖ ≤ 1 := by
  rw [multiplier, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => D.bound _)

def tensor (m : ℕ) : Power ι m →L[ℂ] Power ι m :=
  blocks (F := fun _ : Word ι m => ℂ)
    (fun w => ContinuousLinearMap.mul ℂ ℂ (D.multiplier w)) (fun w x => by
      change ‖D.multiplier w * x‖ ≤ ‖x‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (D.norm_le _))

theorem tensor_apply (x : Power ι m) (w : Word ι m) :
    D.tensor m x w = D.multiplier w * x w := rfl

def symmetricPower (m : ℕ) : Chaos ι m →L[ℂ] Chaos ι m :=
  (D.tensor m).restrict (p := symmetric ι m) (q := symmetric ι m) (by
    intro x hx w σ
    rw [tensor_apply,tensor_apply,invariant,hx w σ])

theorem symmetricPower_bound (x : Chaos ι m) : ‖D.symmetricPower m x‖ ≤ ‖x‖ := by
  change ‖D.tensor m x.val‖ ≤ ‖x.val‖
  apply lp.norm_mono (by norm_num)
  intro w
  rw [tensor_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (D.norm_le _)

def second : Fock ι →L[ℂ] Fock ι :=
  blocks D.symmetricPower fun _ => D.symmetricPower_bound

theorem second_apply (v : Fock ι) (w : Word ι m) :
    (D.second v m).val w = D.multiplier w * (v m).val w := rfl

theorem contract (v : Fock ι) : ‖D.second v‖ ≤ ‖v‖ :=
  lp.norm_mono (by norm_num) fun i => D.symmetricPower_bound (v i)

theorem preserves (n : ℤ) (v : Fock ι) (h : v ∈ sector ι n) : D.second v ∈ sector ι n := by
  intro m w hw
  rw [D.second_apply, h m w hw, mul_zero]

theorem selfadjoint (hr : ∀ i, conj (D.value i) = D.value i) :
    D.second.adjoint = D.second := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro m
  change ⟪(x m).val,(D.second y m).val⟫_ℂ = ⟪(D.second x m).val,(y m).val⟫_ℂ
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro w
  simp only [RCLike.inner_apply',second_apply,map_mul,multiplier,map_prod,hr]
  ring

theorem ext {u v : Fock ι}
    (h : ∀ m (w : Word ι m), (u m).val w = (v m).val w) : u = v := by
  apply lp.ext
  funext m
  exact Subtype.ext (lp.ext (funext (h m)))

theorem mul {D₁ D₂ D₃ : Symbol ι} (h : ∀ i, D₃.value i = D₁.value i * D₂.value i) :
    D₃.second = D₁.second * D₂.second := by
  apply ContinuousLinearMap.ext
  intro v
  change D₃.second v = D₁.second (D₂.second v)
  apply ext
  intro m w
  simp only [second_apply,multiplier,h,Finset.prod_mul_distrib,mul_assoc]

end Symbol

def rotation (ι : Type) (θ : ℝ) : Symbol ι where
  value u := wave u.1 θ
  bound u := (wave_norm u.1 θ).le

theorem rotation_multiplier {ι : Type} (t : ℝ) {m : ℕ} (w : Word ι m) :
    (rotation ι t).multiplier w = Complex.exp (charge w * t * Complex.I) := by
  simp only [Symbol.multiplier,rotation,wave, ← Complex.exp_sum, charge]
  push_cast
  simp only [Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sector_eq (ι : Type) (n : ℤ) :
    sector ι n = Pressure.sector (fun t => (rotation ι t).second) n := by
  ext v
  constructor
  · intro hv θ
    apply Symbol.ext
    intro m w
    change ((rotation ι θ).second v m).val w =
      Complex.exp (n * θ * Complex.I) * (v m).val w
    rw [Symbol.second_apply,rotation_multiplier]
    by_cases he : charge w = n
    · rw [he]
    rw [hv m w he,mul_zero,mul_zero]
  · intro hv m w hne
    have hn : (charge w : ℂ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    let t := Real.pi / ((charge w : ℝ) - n)
    have h := congrArg (fun x : Fock ι => (x m).val w) (hv t)
    change ((rotation ι t).second v m).val w = Complex.exp (n*t*Complex.I) * (v m).val w at h
    rw [Symbol.second_apply,rotation_multiplier] at h
    by_contra h0
    have he := mul_right_cancel₀ h0 h
    have hπ : (charge w : ℂ) * t * Complex.I - n * t * Complex.I =
        Real.pi * Complex.I := by
      unfold t
      push_cast
      field_simp
    have he' := congrArg Complex.exp hπ
    rw [Complex.exp_sub, he, div_self (Complex.exp_ne_zero _), Complex.exp_pi_mul_I] at he'
    norm_num at he'

namespace Rings
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Rings E) {d e κ : ℝ}

def energy (κ : ℝ) (u : Modes (Index E)) := P.omega u.1 u.2 - κ * u.1 / P.radius

theorem energy_lower (hκ : |κ| ≤ 1) (u : Modes (Index E)) :
    1 - |κ| ≤ P.energy κ u := by
  have h : κ * (u.1 : ℝ) / P.radius ≤ |κ| * P.omega u.1 u.2 := by
    refine (div_le_div_of_nonneg_right (le_abs_self _) P.positive.le).trans ?_
    rw [abs_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (P.frequency _ _) (abs_nonneg _)
  unfold energy
  nlinarith [mul_nonneg (sub_nonneg.mpr hκ) (sub_nonneg.mpr (P.one_le u.1 u.2))]

theorem exp_bound (hd : 0 ≤ d) (hκ : |κ| ≤ 1) (u : Modes (Index E)) :
    Real.exp (-d * P.energy κ u) ≤ Real.exp (-d * (1 - |κ|)) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (P.energy_lower hκ u) (neg_nonpos.mpr hd))

def twisted (hd : 0 ≤ d) (hκ : |κ| ≤ 1) : Symbol (Index E) where
  value u := Real.exp (-d * P.energy κ u)
  bound u := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (P.exp_bound hd hκ u).trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sub_nonneg.mpr hκ)))

def free (hd : 0 ≤ d) := P.twisted hd (by simp : |(0:ℝ)| ≤ 1)

theorem free_value (hd : 0 ≤ d) (u : Modes (Index E)) :
    (P.free hd).value u = (Real.exp (-d * P.omega u.1 u.2) : ℂ) := by
  simp [free,twisted,energy]

theorem semigroup (hd : 0 ≤ d) (he : 0 ≤ e) (hκ : |κ| ≤ 1) :
    (P.twisted (add_nonneg hd he) hκ).second =
      (P.twisted hd hκ).second * (P.twisted he hκ).second := by
  apply Symbol.mul
  intro i
  simp only [twisted,neg_add,add_mul,Real.exp_add,Complex.ofReal_mul]

theorem twisted_adjoint (hd : 0 ≤ d) (hκ : |κ| ≤ 1) :
    (P.twisted hd hκ).second.adjoint = (P.twisted hd hκ).second :=
  (P.twisted hd hκ).selfadjoint fun _ => Complex.conj_ofReal _

theorem twist_word (hd : 0 ≤ d) (hκ : |κ| ≤ 1) {m : ℕ} (w : Word (Index E) m) :
    (P.twisted hd hκ).multiplier w =
      (Real.exp (κ * charge w * d / P.radius) : ℂ) * (P.free hd).multiplier w := by
  simp only [Symbol.multiplier,free_value,twisted,← Complex.ofReal_prod, ← Complex.ofReal_mul,
    ← Real.exp_sum, ← Real.exp_add,energy,charge]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
  congr 2
  funext i
  ring

theorem acts (hd : 0 ≤ d) (hκ : |κ| ≤ 1) (n : ℤ) :
    ActsByShift (sector (Index E) n) (κ * n * d / P.radius)
      (P.free hd).second (P.twisted hd hκ).second := by
  refine ⟨(P.free hd).preserves n,?_⟩
  intro v hv
  apply Symbol.ext
  intro m w
  change ((P.twisted hd hκ).second v m).val w =
    (Real.exp (κ * n * d / P.radius) : ℂ) * ((P.free hd).second v m).val w
  rw [Symbol.second_apply,Symbol.second_apply,twist_word,mul_assoc]
  by_cases hh : charge w = n
  · rw [hh]
  simp only [hv m w hh,mul_zero]

/-- The Gaussian free interval as a genuine Section 22 block. -/
def block (hd : 0 ≤ d) (hκ : |κ| ≤ 1) : ShiftBlock (sector (Index E)) P.radius κ where
  d := d
  base := (P.free hd).second
  twisted := (P.twisted hd hκ).second
  mode := P.acts hd hκ
  base_adj x hx := by
    rw [free, twisted_adjoint]
    exact (P.twisted hd _).preserves 0 x hx
  twisted_adj x hx := by
    rw [twisted_adjoint]
    exact (P.twisted hd _).preserves 0 x hx

end Rings

end Ordered.MeridianDensity
end
