-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairSmooth

/-! Deterministic estimates for s C_s and its scaled derivative on
[a,2a], derived from the heat equation and the two free row bounds. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block
namespace Path
variable {I : Type} [Fintype I] {g : Model I} {p : Heat g} {b : Path g} {s a M V : ℝ}

theorem Regular.build (h : b.Regular M) (hv : ∑ i, g.w i ≤ V)
    (ha : 1 ≤ a) (hs : s ∈ Icc a (2*a)) {T : Kernel I}
    (ht : ∀ i j, |T i j| ≤ b.major s i j)
    (hu : ∀ u ∈ Ioc 0 a⁻¹, ∀ i, absRow g.w (diff g.w (p.H u) T i) ≤ 8*(a*u)) :
    Nonempty (Free p a (8*M) 2 (64*V*M) (32*V) T) := by
  have hs1 := ha.trans hs.1
  have hp := h.nonneg
  have ha0 : 0 ≤ a := by linarith
  have hsqrt : Real.sqrt s ≤ 2 * Real.sqrt a := by
    have hs0 : 0 ≤ s := by linarith
    nlinarith [Real.sq_sqrt hs0,Real.sq_sqrt ha0,Real.sqrt_nonneg s,Real.sqrt_nonneg a,hs.2]
  have hx (i j) : comp g.w (b.major s) g.C i j ≤ 4*M*Real.sqrt a :=
    (h.energy hs1 i j).trans (by linarith [mul_le_mul_of_nonneg_left hsqrt hp])
  have htx (i j) : |comp g.w T g.C i j| ≤ 4*M*Real.sqrt a := by
    refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans (Finset.sum_le_sum ?_) (hx i j))
    intro k _
    rw [abs_mul,abs_mul,abs_of_nonneg (g.volume k).le,abs_of_nonneg (g.free_nonneg k j)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ht i k) (g.volume k).le)
      (g.free_nonneg k j)
  have hr (i) : absRow g.w (T i) ≤ 2 :=
    le_trans (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (ht i j) (g.volume j).le) (b.major_row hs1 i)
  refine ⟨⟨b.major s,ht,b.major_row hs1,?_,?_,?_⟩⟩
  · intro i
    let A := b.major s i
    have he : form g.w g.C A = ∑ j, g.w j * A j * comp g.w (b.major s) g.C i j := by
      simp only [form,comp,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [g.symmetric k j]
      unfold A; ring
    rw [he]
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx i j)
      (mul_nonneg (g.volume j).le (b.major_pos hs1 i j))).trans ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (b.major_row hs1 i) (by positivity)).trans_eq (by ring)
  · intro u htu
    have hp' := htu.1
    exact (trace_le (p.sym _ hp'.le) (p.stochastic _ hp'.le) hv (by positivity)
      (by positivity) htx (hu _ htu)).trans_eq (by ring)
  · intro u htu
    have hp' := htu.1
    exact (absTrace_le (p.sym _ hp'.le) (p.stochastic _ hp'.le) hv
      (by norm_num) (by positivity) hr (hu _ htu)).trans_eq (by ring)

theorem Regular.estimates (h : b.Regular M) (e : HeatEquation p)
    (hv : ∑ i, g.w i ≤ V) (ha : 1 ≤ a) :
    b.Estimates p a (8*M) 2 (64*V*M) (32*V) := by
  have ha0 : 0 ≤ a := by linarith
  constructor
  · apply h.build hv ha (s := a) ⟨le_rfl,by linarith⟩
    · intro i j
      rw [T,major,abs_of_nonneg (mul_nonneg ha0 (b.cpos ha i j))]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (b.sq_pos ha i j))
    · intro u hu i
      have hu0 := hu.1
      have he : absRow g.w (diff g.w (p.H u) (b.T a) i) =
          a * absRow g.w (diff g.w (p.H u) (b.C a) i) := by
        rw [absRow,absRow,Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have he' : diff g.w (p.H u) (b.T a) i k = a * diff g.w (p.H u) (b.C a) i k := by
          simp only [diff,T,comp,mul_sub,Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [he',abs_mul,abs_of_nonneg ha0]; ring
      rw [he]
      exact (mul_le_mul_of_nonneg_left (b.displacement e ha hu0 i) ha0).trans
        (by nlinarith [mul_nonneg ha0 hu0.le])
  intro t ht
  let s := time a t
  have hs : s ∈ Icc a (2*a) := time_mem ha ht
  have hs1 := ha.trans hs.1
  have hs0 := ha0.trans hs.1
  apply h.build hv ha hs
  · intro i j
    change |a * (b.C s i j - s * b.sqC s i j)| ≤ _
    rw [major,abs_mul,abs_of_nonneg ha0]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) ha0).trans ?_
    rw [abs_of_nonneg (b.cpos hs1 i j),abs_of_nonneg (mul_nonneg hs0 (b.sq_pos hs1 i j)),mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hs.1 (b.cpos hs1 i j))
      ((mul_le_mul_of_nonneg_right hs.1 (mul_nonneg hs0 (b.sq_pos hs1 i j))).trans_eq (by ring))
  · intro u hu i
    have he : b.dT a t = fun j k => a * b.C s j k - (a*s) * b.sqC s j k := by
      funext j k
      change a * (b.C s j k - s * b.sqC s j k) = _
      ring
    rw [he]
    refine (abs_diff_sum _ (fun k => (g.volume k).le) _ _ _ _).trans ?_
    rw [abs_of_nonneg ha0,abs_of_nonneg (mul_nonneg ha0 hs0),mul_assoc a s]
    have hu0 := hu.1
    linarith only [mul_le_mul_of_nonneg_left (b.displacement e hs1 hu0 i) ha0,
      mul_le_mul_of_nonneg_left (b.sq_disp e hs1 hu0 i) ha0, mul_nonneg ha0 hu0.le]

end Path
end Block
end Ordered.TruePair
end
