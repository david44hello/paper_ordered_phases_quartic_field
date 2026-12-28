-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalTracePath

/-! Gibbs endpoints and trace identities at each finite time mesh. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalTrace
open Thermal FiniteParts

variable {I : Type} [Fintype I] {N m : ℕ} [NeZero N]

abbrev Pair (I : Type) := Slice I × Slice I
abbrev Interiors (I : Type) (m : ℕ) := (Fin m → Slice I) × (Fin m → Slice I)

namespace Action
variable (D : Action I)

def joined (m : ℕ) (q : Pair I × Interiors I m) :=
  D.arc m q.1.1 q.1.2 q.2.1 * D.arc m q.1.2 q.1.1 q.2.2

theorem joined_meas (m : ℕ) : Measurable (D.joined m) :=
  ((D.arc_cont (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
    (continuous_fst.comp continuous_snd)).mul
    (D.arc_cont (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst)
    (continuous_snd.comp continuous_snd))).measurable

def square (m : ℕ) (q : Pair I) := D.B m q.1 q.2 ^ 2

theorem square_meas (m : ℕ) : Measurable (D.square m) := (D.B_meas _).pow_const _

theorem square_pos (m : ℕ) (q : Pair I) : 0 < D.square m q := pow_pos (D.B_pos _ _ _) _

def trace (m : ℕ) := ∫ q, D.square m q

def raw (m : ℕ) : Measure (Pair I) :=
  volume.withDensity (fun q => ENNReal.ofReal (D.square m q))

theorem joined_integral (m : ℕ) (p : Pair I) :
    (∫⁻ u : Interiors I m, ENNReal.ofReal (D.joined m (p,u))) =
      ENNReal.ofReal (D.square m p) := by
  change (∫⁻ u : Interiors I m, ENNReal.ofReal
    (D.arc m p.1 p.2 u.1 * D.arc m p.2 p.1 u.2) ∂volume.prod volume) = _
  simp_rw [ENNReal.ofReal_mul (D.arc_pos _ _ _ _).le]
  rw [lintegral_prod_mul (D.arc_meas m p.1 p.2).ennreal_ofReal.aemeasurable
    (D.arc_meas m p.2 p.1).ennreal_ofReal.aemeasurable,D.arc_integral,D.arc_integral,
    D.B_symm m p.2 p.1, square,pow_two, ENNReal.ofReal_mul (D.B_pos _ _ _).le]

theorem raw_mass (m : ℕ) : D.raw m univ = ENNReal.ofReal (D.trace m) := by
  rw [raw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal (D.B_sq m)
    (ae_of_all _ fun _ => sq_nonneg _)).symm

end Action

variable [DecidableEq I] {ε : ℝ} {w lam : I → ℝ} {L : I → I → ℝ}
  (a : TimeAction N ε w lam L) (d r : I → ℝ) (s : ℝ)

def gibbs : Measure (ZMod N × I → ℝ) :=
  volume.withDensity (fun X => ENNReal.ofReal (a.model.weight (TimeAction.segment N d r s) X))

theorem gibbs_mass : gibbs a d r s univ = ENNReal.ofReal (a.Z d r s) := by
  rw [gibbs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal (a.model.integrable_weight_and_sq _).1
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm

omit [DecidableEq I] [Fintype I] [NeZero N] in
theorem endpoints_meas (k : ℕ) : Measurable (endpoints (N := N) (I := I) k) :=
  (Measurable.of_eval fun i => measurable_pi_apply (0,i)).prodMk
    (Measurable.of_eval fun i => measurable_pi_apply ((k:ZMod N),i))

/-- Integrate out exactly the two strips, leaving both antipodal slices. -/
theorem endpoint_law (hN : N = (m+1)+(m+1)) :
    (gibbs a d r s).map (endpoints (m+1)) = (ofTime a d r s).raw m := by
  let D := ofTime a d r s
  apply Measure.ext_of_lintegral
  intro f hf
  let F := fun p : Pair I × Interiors I m => ENNReal.ofReal (D.joined m p) * f p.1
  have hF : Measurable F := (D.joined_meas m).ennreal_ofReal.mul (hf.comp measurable_fst)
  rw [lintegral_map hf (endpoints_meas _),gibbs,lintegral_withDensity_eq_lintegral_mul _
    (a.model.continuous_weight _).measurable.ennreal_ofReal
    (g := fun X => f (endpoints (m+1) X)) (hf.comp (endpoints_meas _))]
  refine Eq.trans ?_ (((split_volume (I := I) hN).lintegral_comp hF).trans ?_)
  · apply lintegral_congr
    intro X
    rw [Pi.mul_apply,factor,arc_split _ hN]
    rfl
  change (∫⁻ q, F q ∂volume.prod volume) = ∫⁻ p, f p ∂D.raw m
  rw [lintegral_prod F hF.aemeasurable, Action.raw, lintegral_withDensity_eq_lintegral_mul _
    (D.square_meas _).ennreal_ofReal hf]
  apply lintegral_congr
  intro p
  change (∫⁻ u, ENNReal.ofReal (D.joined m (p,u)) * f p) = ENNReal.ofReal (D.square m p) * f p
  rw [lintegral_mul_const (f p) (f := fun u => ENNReal.ofReal (D.joined m (p,u)))
      ((D.joined_meas m).comp measurable_prodMk_left).ennreal_ofReal,
    D.joined_integral]

/-- Trace of the square of the positive transfer over half a period. -/
theorem trace_eq (hN : N = (m+1)+(m+1)) : a.Z d r s = (ofTime a d r s).trace m := by
  have ht : 0 ≤ (ofTime a d r s).trace m :=
    integral_nonneg fun p => ((ofTime a d r s).square_pos _ _).le
  apply (ENNReal.ofReal_eq_ofReal_iff (a.pos d r s).le ht).mp
  rw [← gibbs_mass,← Action.raw_mass,← endpoint_law a d r s hN,
    Measure.map_apply (endpoints_meas _) MeasurableSet.univ,preimage_univ]

variable [NeZero (2*N)] (a' : TimeAction (2*N) ε w lam L)

theorem double_trace_eq (hN : N = (m+1)+(m+1)) :
    a'.Z d r s =
      ∫ p : Pair I, (∫ u, (ofTime a d r s).B m p.1 u * (ofTime a d r s).B m u p.2)^2 := by
  let D := ofTime a d r s
  rw [trace_eq a' d r s (m := m+m+1) (by omega)]
  change D.trace (m+m+1) = _
  unfold Action.trace Action.square
  simp_rw [D.B_add]
  rfl

end Ordered.ThermalTrace
end
