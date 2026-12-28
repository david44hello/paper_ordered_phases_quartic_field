-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SewnPath

/-! Section 23. Convert the raw pressure-normalized operator product
to the alternating slab and gap product in the slice representation. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace Ordered.SewnPath
open SlabTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {X : Type} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

theorem chain_shift (W : ℕ → E →L[ℂ] E) (k : ℕ) :
    Pressure.chain W (k+1) = W 0 * Pressure.chain (fun l => W (l+1)) k := by
  induction k with
  | zero => simp [Pressure.chain]
  | succ k ih =>
    rw [Pressure.chain, ih, mul_assoc]
    rfl

/-- Even indices are slab insertions and odd indices are empty gaps.
The isometry may embed the paired operator space in a slice space. -/
theorem chain_intertwine (e : E →ₗᵢ[ℂ] H μ) (W : ℕ → E →L[ℂ] E)
    {S : Fin (n+1) → Op μ} {G : Fin n → Op μ}
    (hs : ∀ l v, e (W (2*l.val) v) = S l (e v))
    (hg : ∀ l v, e (W (2*l.val+1) v) = G l (e v)) (v : E) :
    e (Pressure.chain W (2*n+1) v) = compose S G (e v) := by
  induction n generalizing W with
  | zero =>
    simpa [Pressure.chain,compose] using hs 0 v
  | succ n ih =>
    have h₁ (l : Fin (n+1)) (u : E) :
        e (W (2*l.val+1+1) u) = S l.succ (e u) := by
      rw [show 2*l.val+1+1 = 2*l.succ.val by simp; omega, hs]
    have h₂ (l : Fin n) (u : E) :
        e (W (2*l.val+1+1+1) u) = G l.succ (e u) := by
      rw [show 2*l.val+1+1+1 = 2*l.succ.val+1 by simp; omega, hg]
    have ht := ih (fun l => W (l+1+1)) h₁ h₂
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, chain_shift,
      chain_shift (fun l => W (l+1))]
    change e (W 0 (W 1 (Pressure.chain (fun l => W (l+1+1)) (2*n+1) v))) = _
    have he : ∀ u, e (W 0 u) = S 0 (e u) := hs 0
    have ho : ∀ u, e (W 1 u) = G 0 (e u) := hg 0
    rw [he, ho, ht]
    rfl

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
  {Y : Fin (n+1) → Type} [∀ l, MeasurableSpace (Y l)]
  {x : Ω → ∀ l, Y l} {A B : H μ}
  {U : ∀ l, Set (Y l) → Op μ} {G : Fin n → Op μ}

/-- It suffices to know the raw loop expectations on rectangles. The
local identifications are made after pressure scaling. All normalizing
factors telescope, including those on the two exterior vectors. -/
theorem RectangleLaw.of_pressure (D : Pressure.Traces) (R : ℝ) (t : ℕ → ℝ)
    (e : E →ₗᵢ[ℂ] H μ) (a b : E)
    (hA : e (Pressure.scalar D R 0 (t 0) • a) = A)
    (hB : e (Pressure.scalar D R (t (2*n+1)) (Pressure.halfTime R) • b) = B)
    (h : ∀ F : ∀ l, Set (Y l), (∀ l, MeasurableSet (F l)) →
      ∃ W : ℕ → E →L[ℂ] E,
        Q.real {ω | ∀ l, x ω l ∈ F l} =
          (Pressure.amplitude a b W (2*n+1) / (D.loop : ℂ)).re ∧
        (∀ l v, e (Pressure.scaled D R t W (2*l.val) v) = U l (F l) (e v)) ∧
        (∀ l v, e (Pressure.scaled D R t W (2*l.val+1) v) = G l (e v))) :
    RectangleLaw Q x A B U G (D.mass R) := by
  intro F hF
  obtain ⟨W,hW,hs,hg⟩ := h F hF
  rw [hW, ← Pressure.expectation_eq D R t, Complex.div_ofReal_re,
    Pressure.amplitude, ← e.inner_map_map, chain_intertwine e _ hs hg, hA, hB]

end Ordered.SewnPath
end
