-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalTraceBridge
public import Ordered.Proofs.ThermalTraceSites
public import Mathlib.Topology.Separation.CompletelyRegular

/-! From the microscopic cyclic weight to the integrated endpoint law. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalTrace
open Thermal FiniteParts

variable {I : Type} [Fintype I] {m N : ℕ} [NeZero N]

namespace Action
variable (D : Action I)

def arc : (m : ℕ) → Slice I → Slice I → (Fin m → Slice I) → ℝ
  | 0, x, y, _ => D.kernel x y
  | m+1, x, y, u => D.kernel x (u 0) * arc m (u 0) y (fun j => u j.succ)

theorem arc_pos (m : ℕ) (x y : Slice I) (u : Fin m → Slice I) : 0 < D.arc m x y u := by
  induction m generalizing x with
  | zero => exact D.kernel_pos _ _
  | succ m ih => exact mul_pos (D.kernel_pos _ _) (ih _ _)

theorem kernel_comp {T : Type} [TopologicalSpace T] {x y : T → Slice I}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => D.kernel (x z) (y z)) := by
  simpa only [Function.comp_def] using D.kernel_cont.comp (hx.prodMk hy)

theorem arc_cont {T : Type} [TopologicalSpace T] {m : ℕ} {x y : T → Slice I}
    {u : T → Fin m → Slice I} (hx : Continuous x) (hy : Continuous y) (hu : Continuous u) :
    Continuous (fun z => D.arc m (x z) (y z) (u z)) := by
  induction m generalizing x with
  | zero =>
    simp only [arc]
    exact D.kernel_comp hx hy
  | succ m ih =>
    simp only [arc]
    have h : Continuous (fun z => u z 0) := (continuous_apply 0).comp hu
    exact (D.kernel_comp hx h).mul
      (ih (u := fun z j => u z j.succ) h (continuous_pi fun i => (continuous_apply _).comp hu))

theorem arc_meas (m : ℕ) (x y : Slice I) : Measurable (D.arc m x y) :=
  (D.arc_cont (x := fun _ => x) (y := fun _ => y) (u := id)
    continuous_const continuous_const continuous_id).measurable

theorem arc_seq (m : ℕ) (f : ℕ → Slice I) :
    D.arc m (f 0) (f (m+1)) (fun j => f (j.val+1)) =
      ∏ i ∈ Finset.range (m+1), D.kernel (f i) (f (i+1)) := by
  induction m generalizing f with
  | zero => simp [arc]
  | succ m ih =>
    rw [arc,Finset.prod_range_succ']
    exact (congrArg (D.kernel (f 0) (f 1) * ·) (ih (fun i => f (i+1)))).trans
      (mul_comm _ _)

theorem arc_integral (m : ℕ) (x y : Slice I) :
    (∫⁻ u, ENNReal.ofReal (D.arc m x y u)) = ENNReal.ofReal (D.B m x y) := by
  induction m generalizing x with
  | zero =>
    rw [Measure.volume_pi_eq_dirac,lintegral_dirac]
    rfl
  | succ m ih =>
    let F := fun p : Slice I × (Fin m → Slice I) =>
      ENNReal.ofReal (D.kernel x p.1 * D.arc m p.1 y p.2)
    have hf : Measurable F :=
      ((D.kernel_comp (x := fun _ => x) continuous_const continuous_fst).mul
        (D.arc_cont continuous_fst continuous_const continuous_snd)).measurable.ennreal_ofReal
    have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => Slice I) 0).lintegral_comp hf
    refine he.trans ?_
    change (∫⁻ p, F p ∂volume.prod volume) = _
    have hi : Integrable (fun z => D.kernel x z * D.B m z y) volume := D.B_comp_int 0 m x y
    rw [lintegral_prod F hf.aemeasurable]
    simp only [B]
    rw [ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun z => (mul_pos (D.kernel_pos _ _) (D.B_pos _ _ _)).le)]
    apply lintegral_congr
    intro z
    simp only [F, ENNReal.ofReal_mul (D.kernel_pos _ _).le]
    rw [lintegral_const_mul _ (D.arc_meas m z y).ennreal_ofReal,ih]

end Action

theorem product_range (f : ZMod N → ℝ) :
    (∏ t, f t) = ∏ k ∈ Finset.range N, f (k:ZMod N) := by
  let e : Fin N ≃ ZMod N := Equiv.ofBijective (fun k => (k.val : ZMod N)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p q h => Fin.ext ?_,by simp [ZMod.card]⟩
    simpa only [Nat.mod_eq_of_lt p.isLt,Nat.mod_eq_of_lt q.isLt] using
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp h)
  rw [← Equiv.prod_comp e f, ← Fin.prod_univ_eq_prod_range]
  rfl

theorem arc_split (D : Action I) (hN : N = (m+1)+(m+1)) (X : ZMod N × I → ℝ) :
    (∏ t, D.kernel (read X t) (read X (t+1))) =
      D.arc m (endpoints (m+1) X).1 (endpoints (m+1) X).2 (inside m 0 X) *
      D.arc m (endpoints (m+1) X).2 (endpoints (m+1) X).1 (inside m (m+1) X) := by
  let f := fun k : ℕ => read X (k:ZMod N)
  have h : f ((m+1)+(m+1)) = f 0 := by
    unfold f
    rw [← hN,ZMod.natCast_self,Nat.cast_zero]
  have h₁ := D.arc_seq m f
  have h₂ := D.arc_seq m (fun k => f (m+1+k))
  rw [Nat.add_zero,h] at h₂
  have e : inside m 0 X = fun j => f (j.val+1) := by funext j; unfold inside; rw [Nat.zero_add]; rfl
  rw [product_range,show Finset.range N = Finset.range (m+1+(m+1)) by rw [hN],
    Finset.prod_range_add,e]
  have hx : (endpoints (m+1) X).1 = f 0 := by simp [f,endpoints]; rfl
  rw [hx]
  change _ = D.arc m (f 0) (f (m+1)) (fun j => f (j.val+1)) * D.arc m (f (m+1)) (f 0)
    (fun j => f (m+1+(j.val+1)))
  rw [h₁,h₂]
  simp only [f,Nat.cast_add,Nat.cast_one,add_assoc]

end Ordered.ThermalTrace
end
