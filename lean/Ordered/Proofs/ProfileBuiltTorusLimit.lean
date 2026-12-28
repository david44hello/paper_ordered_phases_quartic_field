-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltTorusHeat
public import Ordered.Proofs.ProfileBuiltFlatRowsLimit

/-! The heat kernels of all sequences of cubic tori of one side converge to one kernel on the box, in the Hilbert-Schmidt norm at every positive time. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Thermal ScaleEvolution Charts

variable {H : ℝ}

/-- The heat kernel of the box with periodic ends. -/
def torusTheta (H t : ℝ) (p : Flat.X × Flat.X) : ℝ :=
  let θ (d : Fin 3) := Dyadic.theta 1 ((H⁻¹)^2*t) ((p.1 d - p.2 d)/H)
  (H⁻¹)^3 * (θ 0 * (θ 1 * θ 2))

namespace TorusAt

theorem place_site (X : TorusAt H) (x : Flat.X) : Dyadic.place X.label (X.site x) =
    (((Flat.cell X.ε x 0 : ℤ) : ZMod (2*X.m)),((Flat.cell X.ε x 1 : ℤ) : ZMod (2*X.m)),
      ((Flat.cell X.ε x 2 : ℤ) : ZMod (2*X.m))) := by
  unfold Dyadic.place site
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem embedded_eq (X : TorusAt H) (t : ℝ) (p : Flat.X × Flat.X) :
    (X.cells.embedded t).val p = (Dyadic.mesh X.G X.label X.ε).kernel t (X.site p.1) (X.site p.2) := by
  change √1 * (Dyadic.mesh X.G X.label X.ε).kernel t (X.site p.1) (X.site p.2) * √1 = _
  rw [Real.sqrt_one,one_mul,mul_one]

theorem embedded_product (X : TorusAt H) [NeZero (2*X.m)] (hH : 0 < H) (t : ℝ)
    (p : Flat.X × Flat.X) :
    let q (d : Fin 3) := TimeWalk.heat (N := 2*X.m) (X.ε/H) ((H⁻¹)^2*t) 0
      ((Flat.cell X.ε p.1 d - Flat.cell X.ε p.2 d : ℤ) : ZMod (2*X.m))
    (X.cells.embedded t).val p = (H⁻¹)^3 * (q 0 * (q 1 * q 2)) := by
  intro q
  have he : 0 < X.ε/H := div_pos X.cubic.step hH
  rw [embedded_eq,(torus_kernel X.cubic hH X.side t _ _).1,place_site,place_site]
  congr 1
  have h (d : Fin 3) : TimeWalk.heat (N := 2*X.m) (X.ε/H) ((H⁻¹)^2*t)
      ((Flat.cell X.ε p.2 d : ℤ) : ZMod (2*X.m)) ((Flat.cell X.ε p.1 d : ℤ) : ZMod (2*X.m)) = q d := by
    rw [LineWalk.shift he,← Int.cast_sub]
  rw [← h 0,← h 1,← h 2]
  rfl

theorem embedded_limit {X : ℕ → TorusAt H} (hH : 0 < H)
    (hX : Tendsto (fun n => (X n).ε) atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) {p : Flat.X × Flat.X}
    (h1 : p.1 ∈ univ.pi fun _ : Fin 3 => Ico 0 H) (h2 : p.2 ∈ univ.pi fun _ : Fin 3 => Ico 0 H) :
    Tendsto (fun n => ((X n).cells.embedded t).val p) atTop (𝓝 (torusTheta H t p)) := by
  have hN (n : ℕ) : NeZero (2*(X n).m) := Dyadic.nonzero (X n).cubic
  have hs : 0 < (H⁻¹)^2*t := by positivity
  have h0 : Tendsto (fun n => (X n).ε/H) atTop (𝓝 0) := by simpa using hX.div_const H
  have hf (x : Flat.X) (d : Fin 3) :
      Tendsto (fun n => (Flat.cell (X n).ε x d : ℝ)*(X n).ε) atTop (𝓝 (x d)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hX
    have : 0 ≤ x d - (Flat.cell (X n).ε x d : ℝ)*(X n).ε ∧
        x d - (Flat.cell (X n).ε x d : ℝ)*(X n).ε ≤ (X n).ε :=
      Flat.cell_error (X n).cubic.step x d
    rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg this.1]
    exact this.2
  have hq (d : Fin 3) := Dyadic.circle_limit (H := 1) (x := (p.1 d - p.2 d)/H) one_pos (by
      rw [abs_div,abs_of_pos hH,div_le_one hH,abs_le]
      have a1 := h1 d trivial
      have a2 := h2 d trivial
      constructor <;> linarith [a1.1,a1.2,a2.1,a2.2]) hs (N := fun n => 2*(X n).m)
    (ε := fun n => (X n).ε/H) (fun n => div_pos (X n).cubic.step hH) h0
    (fun n => by rw [← mul_div_assoc,(X n).side,div_self hH.ne'])
    (m := fun n => Flat.cell (X n).ε p.1 d - Flat.cell (X n).ε p.2 d) (by
      refine (((hf p.1 d).sub (hf p.2 d)).div_const H).congr fun n => ?_
      push_cast
      ring)
  exact (((hq 0).mul ((hq 1).mul (hq 2))).const_mul ((H⁻¹)^3)).congr fun n =>
    ((X n).embedded_product hH t p).symm

theorem embedded_bound (X : TorusAt H) (hH : 0 < H) {t : ℝ} (ht : 0 < t) (p : Flat.X × Flat.X) :
    |(X.cells.embedded t).val p| ≤ torusHeat H * (1 + t^(-(3:ℝ)/2)) := by
  have := Dyadic.nonzero X.cubic
  have h := torus_semigroup X.cubic hH X.side
  rw [embedded_eq,abs_of_nonneg (h.nonneg t ht.le _ _)]
  exact h.heat_bound t ht _ _

theorem embedded_joint (X : TorusAt H) :
    Measurable fun z : (Flat.X × Flat.X) × ℝ => (X.cells.embedded z.2).val z.1 := by
  have h := X.cells.measurable_time (Dyadic.mesh X.G X.label X.ε).kernel fun i j =>
    continuous_iff_continuousAt.mpr fun t =>
      ((Dyadic.valid X.cubic).kernel_deriv i j t).continuousAt
  rw [show (fun z : (Flat.X × Flat.X) × ℝ => (X.cells.embedded z.2).val z.1) = fun z =>
    (Dyadic.mesh X.G X.label X.ε).kernel z.2 (X.site z.1.1) (X.site z.1.2) from
      funext fun z => X.embedded_eq z.2 z.1]
  exact h

end TorusAt

/-- A jointly measurable version of the limit kernel. -/
def torusP (hH : 0 < H) (t : ℝ) (p : Flat.X × Flat.X) : ℝ :=
  limsup (fun n => ((TorusAt.standard hH n).cells.embedded t).val p) atTop

theorem torusP_measurable (hH : 0 < H) :
    Measurable fun z : (Flat.X × Flat.X) × ℝ => torusP hH z.2 z.1 :=
  Measurable.limsup fun n => (TorusAt.standard hH n).embedded_joint

theorem torus_strong {X : ℕ → TorusAt H} (hH : 0 < H)
    (hX : Tendsto (fun n => (X n).ε) atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Strong ((torusBox H).prod (torusBox H)) 2 (fun n => ((X n).cells.embedded t).val)
      (torusP hH t) := by
  refine Converges.bounded_strong (Converges.ae (fun n => ((X n).cells.embedded t).meas) ?_)
    fun n p => (X n).embedded_bound hH ht p
  have hm : MeasurableSet (univ.pi fun _ : Fin 3 => Ico (0:ℝ) H) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have h0 : ∀ᵐ x ∂torusBox H, x ∈ univ.pi fun _ : Fin 3 => Ico (0:ℝ) H := ae_restrict_mem hm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0,Measure.quasiMeasurePreserving_snd.ae h0]
    with p h1 h2
  have h3 := TorusAt.embedded_limit hH (TorusAt.standard_step hH) ht h1 h2
  rw [torusP,h3.limsup_eq]
  exact TorusAt.embedded_limit hH hX ht h1 h2

end Ordered.Profile.Built
end
