-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSepWindow
public import Ordered.Proofs.BulkGrid

/-! The dyadic torus as the periodic lattice of the model: labels, neighbours, representatives and the degree. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Ordered.Surface Ordered.Comparison

/-- The same residues for two equal moduli. -/
def sepCast {N M : ℕ} (h : N = M) : Collars.Site N ≃ (Fin 3 → ZMod M) := h ▸ Equiv.refl _

theorem sep_near {N : ℕ} (x y : Collars.Site N) : Near x y ↔ QuarticField.adj x y := by
  constructor
  · rintro ⟨d,h⟩
    refine ⟨d,h.imp (fun h => by simp [h]) (fun h => by simp [h]),fun j hj => ?_⟩
    rcases h with h | h <;> simp [h,hj]
  · rintro ⟨d,h,ho⟩
    refine ⟨d,h.imp (fun h => ?_) (fun h => ?_)⟩ <;> funext j <;> by_cases hj : j = d
    · subst hj; simp [h]
    · simp [ho j hj,hj]
    · subst hj; simp [h]
    · simp [ho j hj,hj]

theorem sepCast_adj {N M : ℕ} (h : N = M) (x y : Collars.Site N) :
    QuarticField.adj (sepCast h x) (sepCast h y) ↔ Near x y := by
  subst h
  exact (sep_near x y).symm

theorem sepCast_abs {N M : ℕ} (h : N = M) (x : Collars.Site N) (k : Fin 3) :
    (sepCast h x k).valMinAbs = (x k).valMinAbs := by
  subst h
  rfl

variable {n s : ℕ}

def sepRep (u : QuarticField.Torus n s) : QuarticField.Site := fun k => (u k).valMinAbs

theorem sepRep_residue (u : QuarticField.Torus n s) : residue n s (sepRep u) = u :=
  funext fun k => ZMod.coe_valMinAbs (u k)

theorem sepRep_lift {z : QuarticField.Site}
    (h : ‖QuarticField.point n z‖ < (QuarticField.side s : ℝ)/2) : sepRep (residue n s z) = z := by
  funext k
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,?_⟩
  have h1 := (norm_le_pi_norm (QuarticField.point n z) k).trans_lt h
  have hh := QuarticField.mesh_pos n
  rw [Real.norm_eq_abs,QuarticField.point,abs_mul,abs_of_pos hh,← mesh_period n s] at h1
  have h2 : |(z k:ℝ)| * 2 < QuarticField.period n s := by
    have h3 : QuarticField.mesh n * (|(z k:ℝ)| * 2) < QuarticField.mesh n * QuarticField.period n s := by
      linarith
    exact lt_of_mul_lt_mul_left h3 hh.le
  have h4 : |z k| * 2 < (QuarticField.period n s : ℤ) := by exact_mod_cast h2
  have h5 := abs_le.mp (le_refl |z k|)
  constructor <;> omega

theorem sep_loop (u : QuarticField.Torus n s) : ¬QuarticField.adj u u := by
  rintro ⟨k,h,-⟩
  have h1 : (1 : ZMod (QuarticField.period n s)) = 0 := by
    rcases h with h | h
    · exact left_eq_add.mp h
    · exact sub_eq_self.mp h.symm
  have h2 : QuarticField.period n s ∣ 1 := by
    have := (ZMod.natCast_eq_zero_iff 1 (QuarticField.period n s)).mp (by exact_mod_cast h1)
    exact this
  have h3 : 2 ≤ QuarticField.period n s := by
    unfold QuarticField.period QuarticField.side
    have := Nat.one_le_two_pow (n := n+1)
    nlinarith
  exact absurd (Nat.le_of_dvd one_pos h2) (by omega)

theorem sep_origin : Periodic.Fits n s {0} := by
  have hh := QuarticField.mesh_pos n
  have hh1 : QuarticField.mesh n ≤ 1/2 := by
    unfold QuarticField.mesh
    rw [pow_succ]
    have : (2:ℝ)⁻¹^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hs : (1:ℝ) ≤ (QuarticField.side s : ℝ)/2 := by
    unfold QuarticField.side
    push_cast
    linarith [show (0:ℝ) ≤ s from Nat.cast_nonneg s]
  intro x hx
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hh.le).mpr fun k => ?_) (by linarith :
    QuarticField.mesh n < (QuarticField.side s : ℝ)/2)
  have h1 : |(x k:ℝ)| ≤ 1 := by
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [Finset.mem_singleton.mp hx]; simp
    · obtain ⟨j,hj,ha⟩ := exterior_neighbor hx
      rw [Finset.mem_singleton.mp hj] at ha
      obtain ⟨m,hm,ho⟩ := ha
      by_cases hk : k = m
      · subst hk
        rcases hm with hm | hm <;> simp [hm]
      · simp [ho k hk]
  rw [QuarticField.point,Real.norm_eq_abs,abs_mul,abs_of_pos hh]
  exact mul_le_of_le_one_right hh.le h1

/-- Every site of the periodic lattice has six neighbours. -/
theorem sep_degree (u : QuarticField.Torus n s) :
    ∑ v, QuarticField.interaction n QuarticField.adj u v = 6*QuarticField.mesh n := by
  have fit := sep_origin (n := n) (s := s)
  let t : Bulk.Grid n {0} (QuarticField.interaction (V := QuarticField.Torus n s) n QuarticField.adj) :=
    { node := residue n s
      inj := fun x hx y hy he => residue_inj (fit x hx) (fit y hy) he
      edge := fun i _ j h => ite_eq_left (Periodic.edge h)
      support := fun i _ v h => by
        have ha : QuarticField.adj (residue n s i) v := by
          by_contra hn
          exact h (ite_eq_right hn)
        exact Periodic.lift_edge ha }
  have h := t.row_sum ⟨0,Finset.mem_singleton_self _⟩
  change ∑ v, QuarticField.interaction n QuarticField.adj (residue n s 0) v = _ at h
  rw [← h]
  refine (Equiv.sum_comp (Equiv.addRight u)
    (fun v => QuarticField.interaction n QuarticField.adj u v)).symm.trans ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  have h0 : residue n s 0 = 0 := by funext k; simp [residue]
  rw [h0]
  unfold QuarticField.interaction
  have he : QuarticField.adj u (Equiv.addRight u v) ↔ QuarticField.adj 0 v := by
    unfold QuarticField.adj
    refine exists_congr fun i => and_congr (or_congr ?_ ?_) (forall_congr' fun j => imp_congr_right fun _ => ?_)
    · simp [add_comm]
    · constructor
      · intro h
        have : v i + u i = u i - 1 := h
        rw [Pi.zero_apply,zero_sub]
        linear_combination this
      · intro h
        change v i + u i = u i - 1
        rw [Pi.zero_apply,zero_sub] at h
        linear_combination h
    · simp
  simp only [he]

end Ordered.Profile.Built
end
