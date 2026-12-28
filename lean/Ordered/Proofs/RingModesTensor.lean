-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesData
public import Ordered.Proofs.RingModesIntegral

/-!
# Real space-time eigenvectors of the Thermal precision matrix
The ZMod time
coordinate and the Fin longitude coordinate keep their native enumerations.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Real Finset Thermal Longitude

namespace Time

variable {N : ℕ} [NeZero N] {e : ℝ}

def rate (e : ℝ) (r : ZMod N) := 4 * sin (π * r.val / N) ^ 2 / e ^ 2
def v (e : ℝ) (r j : ZMod N) := cas r j / sqrt (N*e)

theorem orth (he : 0 < e) (r s : ZMod N) :
    ∑ j, e * v e r j * v e s j = if r = s then 1 else 0 := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  calc
    _ = (e / (N*e)) * ∑ j, cas r j * cas s j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [v,v]
      field_simp
      rw [sq_sqrt (by positivity : 0 ≤ e * (N:ℝ))]
      ring
    _ = _ := by rw [cas_orthogonal]; split <;> field_simp; ring

theorem full (he : 0 < e) (i j : ZMod N) :
    ∑ r, v e r i * v e r j = if i = j then e⁻¹ else 0 := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  calc
    _ = (∑ r, cas r i * cas r j) / (N*e) := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro r _
      rw [v,v,div_mul_div_comm,Real.mul_self_sqrt (by positivity)]
    _ = _ := by rw [cas_sum]; split <;> field_simp; ring

theorem phase_nat (r : ZMod N) :
    (phase r 1).re = 1 - 2 * sin (π * r.val / N)^2 := by
  have he : phase r 1 = Complex.exp
      (((2 * (π * r.val / N) : ℝ) : ℂ) * Complex.I) := by
    rw [phase,mul_one]
    calc
      _ = ZMod.stdAddChar (((r.val : ℤ) : ZMod N)) := by simp
      _ = _ := by rw [ZMod.stdAddChar_coe]; push_cast; congr 1; ring
  rw [he,Complex.exp_ofReal_mul_I_re,cos_two_mul_eq_one_sub]

theorem eigen (e : ℝ) (r i : ZMod N) :
    matAct (timeLapMat N e) (v e r) i = rate e r * v e r i := by
  rw [← CircleHeat.matrix N e, Mesh.matrix_action, CircleHeat.lap]
  simp only [v,cas,sub_eq_add_neg,phase_add,phase_neg,Complex.mul_re,Complex.mul_im,
    Complex.conj_re, Complex.conj_im,phase_nat,rate]
  ring

end Time

namespace Modes

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    {w : I → ℝ} {L : I → I → ℝ} {d : K → ℝ} (A : Modes w L d)
    {N : ℕ} [NeZero N] {e : ℝ}

theorem sep_mat (N : ℕ) [NeZero N] (e : ℝ) (L : I → I → ℝ)
    (a : ZMod N → ℝ) (b : I → ℝ) (t : ZMod N) (i : I) :
    matAct (prodLapMat N e L) (fun x => a x.1 * b x.2) (t,i) =
      a t * matAct L b i + matAct (timeLapMat N e) a t * b i := by
  unfold matAct
  rw [Fintype.sum_prod_type]
  simp only [prodLapMat, add_mul, ite_mul, zero_mul, sum_add_distrib,
    Finset.sum_ite_eq, mem_univ, ite_true]
  conv_lhs => lhs; rw [sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]
  congr 1 <;> refine sum_congr rfl fun _ _ => by ring

def tensor (N : ℕ) [NeZero N] (he : 0 < e) :
    Modes (prodWeight N e w) (prodLapMat N e L)
      (fun p : K × ZMod N => d p.1 + Time.rate e p.2) where
  v p x := Time.v e p.2 x.1 * A.v p.1 x.2
  hw x := mul_pos he (A.hw x.2)
  hd p := add_pos_of_pos_of_nonneg (A.hd _) (by unfold Time.rate; positivity)
  orth := by
    rintro ⟨k,r⟩ ⟨l,s⟩
    rw [Fintype.sum_prod_type]
    calc
      _ = (∑ t, e * Time.v e r t * Time.v e s t) * (∑ i, w i * A.v k i * A.v l i) := by
        rw [Finset.sum_mul]
        refine sum_congr rfl fun t _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [prodWeight]
        ring
      _ = _ := by
        rw [Time.orth he, A.orth]
        by_cases h : r = s <;> by_cases h' : k = l <;> simp [h,h']
  full := by
    rintro ⟨t,i⟩ ⟨u,j⟩
    rw [Fintype.sum_prod_type]
    calc
      _ = (∑ k, A.v k i * A.v k j) * (∑ r, Time.v e r t * Time.v e r u) := by
        rw [Finset.sum_mul]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun r _ => by ring
      _ = _ := by
        rw [Time.full he, A.full]
        by_cases h : t = u <;> by_cases h' : i = j <;> simp [h,h',prodWeight,mul_inv_rev]
  eig := by
    rintro ⟨k,r⟩ ⟨t,i⟩
    dsimp only
    rw [sep_mat N e L (Time.v e r) (A.v k), Time.eigen]
    linear_combination Time.v e r t * A.eig k i

end Modes

namespace Model

variable {n : ℕ} {b R B : ℝ} (P : Model n R b) (g : Grid b R) [NeZero g.m]

def spectrum (hB : spatialConstant ≤ B) : Modes (P.S g).weight (P.space g hB).lap
    (fun α : Index n g.m => P.freq g α ^ 2) where
  v := P.mode g
  hw := (P.space g hB).heat.hw
  hd α := sq_pos_of_pos (P.freq_pos g α)
  orth := P.mode_orthogonal g
  full := P.mode_complete g
  eig α i := by rw [P.mode_eigen g hB]; ring

def joint (hB : spatialConstant ≤ B) (N : ℕ) [NeZero N] :=
  (P.spectrum g hB).tensor N g.he

end Model

end Ordered.RingModes
