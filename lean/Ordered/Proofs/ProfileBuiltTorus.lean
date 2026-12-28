-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltTorusNumbers

/-! The pressure of a cubic torus of fixed side does not depend on the sequence of tori, and it is continuous in the coupling. The subtracted pressures have one common limit because the free limits agree, and the local terms are combinations of four convergent numbers. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature

variable {lam mu H : ℝ}

/-- One limit of the pressure integral for all sequences of tori and all coefficients with the given limits. -/
theorem torus_limit (hH : 0 < H) (T₀ : ScaleEvolution.Calculus) {a : ℝ} (ha : 0 < a) (β : ℝ) :
    ∃ p : ℝ, ∀ X : ℕ → TorusAt H, Tendsto (fun n => (X n).ε) atTop (𝓝 0) →
      ∀ κ b : ℕ → ℝ, (∀ n, 0 < κ n) → Tendsto κ atTop (𝓝 a) → Tendsto b atTop (𝓝 β) →
        Tendsto (fun n => (X n).G.homogeneousLog (X n).E (κ n) (b n)) atTop (𝓝 p) := by
  obtain ⟨s,hs⟩ := torus_numbers hH
  let Y := TorusAt.standard hH
  have hY := TorusAt.standard_step hH
  obtain ⟨c,hc,-⟩ := (torus_matched hH hs hY hY ha (fun _ => ha) (fun _ => ha) tendsto_const_nhds
    tendsto_const_nhds (tendsto_const_nhds (x := β)) (tendsto_const_nhds (x := β))).common_limit T₀
  refine ⟨c + H^3 * (-3*a*s 0^2 - β*s 0 + 12*a^2*s 2 + 288*a^3*s 3),fun X hX κ b hκ h1 h2 => ?_⟩
  obtain ⟨c',h3,h4⟩ := (torus_matched hH hs hX hY ha hκ (fun _ => ha) h1 tendsto_const_nhds h2
    tendsto_const_nhds).common_limit T₀
  rw [tendsto_nhds_unique h4 hc] at h3
  obtain ⟨r,hr,hl⟩ := hs X hX
  have h5 := h3.add (((((h1.const_mul (-3)).mul ((hl 0).pow 2)).sub (h2.mul (hl 0))).add
    (((h1.pow 2).const_mul 12).mul (hl 2)) |>.add (((h1.pow 3).const_mul 288).mul (hl 3))).const_mul
      (H^3))
  refine h5.congr fun n => ?_
  have h6 := ((X n).law (κ n) (b n) (hκ n)).difference
  rw [(X n).shift_eq _ _ _ (hr n),sub_eq_iff_eq_add'] at h6
  exact h6.symm

theorem torus_mass (lam mu : ℝ) : ContinuousOn (fun a => dFlat lam mu a/2) (Ioi 0) := by
  have h : ∀ a ∈ Ioi (0:ℝ), a ≠ 0 := fun _ ha => (mem_Ioi.mp ha).ne'
  unfold dFlat
  fun_prop (disch := exact h)

/-- The pressure of a cubic torus of fixed side. -/
theorem flat_pressure (hl : 0 < lam) (mu : ℝ) (T₀ : ScaleEvolution.Calculus) :
    ∃ P : ℝ → ℝ → ℝ, FlatPressure lam mu P ∧ ∀ H : ℝ, 0 < H → ContinuousOn (P H) (Ioi 0) := by
  choose p hp using fun (H : ℝ) (hH : 0 < H) (a : ℝ) (ha : 0 < a) =>
    torus_limit hH T₀ (mul_pos hl ha) (dFlat lam mu a/2)
  let P (H a : ℝ) : ℝ := if h : 0 < H ∧ 0 < a then
    (p H h.1 a h.2 - p H h.1 1 one_pos)/H^3 else 0
  have hP : FlatPressure lam mu P := by
    intro H hH q b a ha hq h1 h2 k m ε G E label hT hside hε
    let X (i : ℕ) : TorusAt H := ⟨k i,m i,ε i,G i,E i,label i,hT i,hside i⟩
    have h3 := hp H hH a ha X hε (fun i => lam*q i) b (fun i => mul_pos hl (hq i))
      (h1.const_mul lam) h2
    have h4 := hp H hH 1 one_pos X hε (fun _ => lam) (fun _ => dFlat lam mu 1/2) (fun _ => hl)
      (by rw [mul_one]; exact tendsto_const_nhds) tendsto_const_nhds
    have h5 := (h3.sub h4).div_const (H^3)
    simp only [P,dite_eq_left (show 0 < H ∧ 0 < a from ⟨hH,ha⟩)]
    exact h5
  refine ⟨P,hP,fun H hH => ?_⟩
  let X := TorusAt.standard hH
  refine torus_diagonal (V := fun n q => ((X n).G.homogeneousLog (X n).E (lam*q) (dFlat lam mu q/2) -
    (X n).G.homogeneousLog (X n).E lam (dFlat lam mu 1/2)) / H^3) fun a ha q hq h1 φ hφ => ?_
  have h2 : Tendsto (fun i => dFlat lam mu (q i)/2) atTop (𝓝 (dFlat lam mu a/2)) :=
    ((torus_mass lam mu a ha).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨h1,Eventually.of_forall hq⟩)
  exact hP H hH q _ a ha hq h1 h2 _ _ _ _ _ _ (fun i => (X (φ i)).cubic) (fun i => (X (φ i)).side)
    ((TorusAt.standard_step hH).comp hφ)

end Ordered.Profile.Built
end
