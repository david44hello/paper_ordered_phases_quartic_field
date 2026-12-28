-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalTrace
public import Ordered.Proofs.ThermalBoundary
public import Ordered.Proofs.ThermalTraceLaw

/-! Site reflection across the two boundary slices themselves.
The two paths have opposite orientations. Reversing the second one
gives a Gram form on functions of a single path and its endpoints. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Ordered.ThermalTrace

variable {I : Type} [Fintype I] {m : ℕ}

namespace Action
variable (D : Action I)

theorem last (m : ℕ) (x y : Slice I) (u : Fin (m+1) → Slice I) :
    D.arc (m+1) x y u = D.arc m x (u (Fin.last m)) (fun i => u i.castSucc) *
      D.kernel (u (Fin.last m)) y := by
  induction m generalizing x with
  | zero => simp [arc]
  | succ m ih =>
    rw [arc,ih,arc,mul_assoc]
    rfl

theorem reverse (m : ℕ) (x y : Slice I) (u : Fin m → Slice I) :
    D.arc m y x (fun i => u i.rev) = D.arc m x y u := by
  induction m generalizing x y with
  | zero => exact D.kernel_symm y x
  | succ m ih =>
    rw [arc,last,Fin.rev_zero,mul_comm,D.kernel_symm]
    have he : (fun i : Fin m => u i.succ.rev) =
        fun i => (fun k : Fin m => u k.castSucc) i.rev := by
      ext i
      rw [Fin.rev_succ]
    rw [he,ih x (u (Fin.last m)) (fun k => u k.castSucc)]

def back (u : Fin m → Slice I) : Fin m → Slice I := fun i => u i.rev

theorem reverse_volume :
    MeasurePreserving (back (m := m) (I := I)) volume volume := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin m => Slice I)
    (Fin.revPerm (n := m))).symm
  exact h

def weighted (m : ℕ) (p : Pair I) (F : Pair I → (Fin m → Slice I) → ℝ) :=
  ∫ u, D.arc m p.1 p.2 u * F p u

theorem inner_integral (m : ℕ) (p : Pair I) (F G : Pair I → (Fin m → Slice I) → ℝ)
    (hg : Measurable (Function.uncurry G)) :
    (∫ q : Interiors I m, D.joined m (p,q) * (F p q.1 * G p (back q.2))) =
      D.weighted m p F * D.weighted m p G := by
  let h (u : Fin m → Slice I) := D.arc m p.1 p.2 u * G p u
  have hh : Measurable h :=
    (D.arc_meas m p.1 p.2).mul (hg.comp measurable_prodMk_left)
  have hb : (∫ u, h (back u)) = D.weighted m p G := by
    rw [← integral_map reverse_volume.measurable.aemeasurable hh.aestronglyMeasurable,
      reverse_volume.map_eq]
    rfl
  rw [← hb, weighted, Measure.volume_eq_prod,
    ← integral_prod_mul (fun u => D.arc m p.1 p.2 u * F p u) (fun u => h (back u))]
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  have hr : D.arc m p.1 p.2 (back q.2) = D.arc m p.2 p.1 q.2 := D.reverse m p.2 p.1 q.2
  simp only [joined,h,hr]
  ring

abbrev Test (I : Type) (m : ℕ) := Pair I → (Fin m → Slice I) → ℝ

def integrand (F G : Test I m) (q : Pair I × Interiors I m) :=
  D.joined m q * (F q.1 q.2.1 * G q.1 (back q.2.2))

def form (F G : Test I m) := ∫ q, D.integrand F G q

theorem form_pos (F : Test I m) (hf : Measurable (Function.uncurry F)) :
    0 ≤ D.form F F := by
  unfold form
  by_cases hi : Integrable (D.integrand F F) volume
  · rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod _ hi]
    apply integral_nonneg
    intro p
    exact (mul_self_nonneg (D.weighted m p F)).trans_eq (D.inner_integral m p F F hf).symm
  · rw [integral_undef hi]

theorem integrand_meas {F G : Test I m} (hf : Measurable (Function.uncurry F))
    (hg : Measurable (Function.uncurry G)) : Measurable (D.integrand F G) :=
  (D.joined_meas _).mul
    ((hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hg.comp (measurable_fst.prodMk (reverse_volume.measurable.comp
        (measurable_snd.comp measurable_snd)))))

def reflect (q : Pair I × Interiors I m) : Pair I × Interiors I m :=
  (q.1,back q.2.2,back q.2.1)

theorem reflect_volume : MeasurePreserving (reflect (m := m) (I := I)) volume volume := by
  have hs : MeasurePreserving (Prod.swap (α := Fin m → Slice I) (β := Fin m → Slice I))
      volume volume := Measure.measurePreserving_swap
  exact (MeasurePreserving.id volume).prod ((reverse_volume.prod reverse_volume).comp hs)

theorem form_swap (F G : Test I m) (hf : Measurable (Function.uncurry F))
    (hg : Measurable (Function.uncurry G)) : D.form F G = D.form G F := by
  have ht (u : Fin m → Slice I) : back (back u) = u := by ext; simp [back]
  have he : (∫ q, D.integrand F G (reflect q)) = D.form F G := by
    rw [← integral_map reflect_volume.measurable.aemeasurable
      (D.integrand_meas hf hg).aestronglyMeasurable,reflect_volume.map_eq]
    rfl
  rw [← he]
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  simp only [integrand,reflect,joined,ht]
  have h₁ : D.arc m q.1.1 q.1.2 (back q.2.2) = D.arc m q.1.2 q.1.1 q.2.2 :=
    D.reverse m q.1.2 q.1.1 _
  have h₂ : D.arc m q.1.2 q.1.1 (back q.2.1) = D.arc m q.1.1 q.1.2 q.2.1 :=
    D.reverse m q.1.1 q.1.2 _
  rw [h₁,h₂]
  ring

end Action
end Ordered.ThermalTrace
end
