-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleAlong
public import Ordered.Proofs.ScaleVarianceLimit

/-! Convergence of the centered quartic evaluated on the common Gaussian fields. The quadratic correction is the local graph Wick subtraction. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : ℕ → Grid ν d a b) (F : Realization G)

variable {P : ℝ → X × X → ℝ}

def pValue (hq : 1 ≤ q) (n : ℕ) (z : Sample G) :=
  let D := (G n).mesh.concrete hq
  D.M.atScale (Site.P D) q (noise G n 0 q z) - D.M.atScale (Site.P D) q 0

def quadratic (q : ℝ) (n : ℕ) (x : X) :=
  mass G n x - 6 * quartic G n x * diagonal G q n x

lemma coefficient_bound (hp : HeatLimit G P) (h : Coefficients G) (hq : 1 ≤ q) :
    Along.Bounded ν (quartic G) ∧ Along.Bounded ν (quadratic G q) := by
  obtain ⟨D,hD,hd⟩ := diagonal_limit G hp hq
  have hc : Along.Bounded ν (diagonal G q) := ⟨D,hD,hd,_,diagonal_bound G hq⟩
  have hk : Along.Bounded ν (quartic G) :=
    ⟨_,h.coupling_meas,h.lambda,d,quartic_bound G⟩
  have hm : Along.Bounded ν (mass G) :=
    ⟨_,h.residual_meas,h.massLimit,d,mass_bound G⟩
  exact ⟨hk,hm.sub (((Along.Bounded.const ν 6).mul hk).mul hc)⟩

lemma p_identity (hq : 1 ≤ q) (n : ℕ) (z : Sample G) :
    pValue G hq n z = ∫ x, density G n x *
      (quartic G n x * rawField G n 0 q (z,x)^4 +
        quadratic G q n x * rawField G n 0 q (z,x)^2) ∂ν := by
  let D := (G n).mesh.concrete hq
  let R := (G n).mesh
  let y := noise G n 0 q z
  let f (i : (G n).I) := R.k i * y i ^ 4 +
    (R.residual i / 2 - 6*R.k i*(R.valid.C i i - (G n).system.kernel q i i)) * y i ^ 2
  refine Eq.trans ?_ (((G n).cells.sum_eq f).symm)
  change D.M.atScale (Site.P D) q y - D.M.atScale (Site.P D) q 0 = _
  unfold Site.P
  rw [Site.mean D.M D.a.ref (zero_le_one.trans hq),Site.mean D.M D.a.ref (zero_le_one.trans hq),
    Scale.Graph.Pfield,Scale.Graph.Pfield,Scale.single,Scale.single,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change R.G.w i * (Site.current D q).localP i (y i) - R.G.w i *
    (Site.current D q).localP i 0 = _
  have hk : (Site.current D q).lam i = R.k i := rfl
  have hb : (Site.current D q).b i = R.residual i / 2 := rfl
  have hd : (Site.current D q).D i = R.valid.C i i - (G n).system.kernel q i i := rfl
  change _ = R.G.w i * f i
  simp only [Scale.Graph.localP,Scale.wick,ite_true,ite_false,Bool.false_eq_true,hk,hb,hd,f]
  ring

theorem p_limit (hp : HeatLimit G P) (h : Coefficients G) (hq : 1 ≤ q) :
    Along.Mean F.prob.toMeasure (pValue G hq) := by
  have hz := in_measure G F hp (le_refl (0:ℝ)) (zero_le_one.trans hq)
  rw [zero_add] at hz
  obtain ⟨Z,hm,hz⟩ := hz
  have hpow (r : ℕ) : Along.Mean (F.prob.toMeasure.prod ν)
      (fun n y => rawField G n 0 q y ^ r) :=
    ⟨_,hm.pow_const r,site_converges G F hq hz r⟩
  have hd : Along.Bounded ν (density G) :=
    ⟨_,measurable_const,hp.density_conv,_,hp.density_le⟩
  obtain ⟨hk,hb⟩ := coefficient_bound G hp h hq
  have proj := Measure.quasiMeasurePreserving_snd (μ := F.prob.toMeasure) (ν := ν)
  have hv := (((hpow 4).weight (hk.pull Prod.snd measurable_snd proj)).add
    ((hpow 2).weight (hb.pull Prod.snd measurable_snd proj))).weight
      (hd.pull Prod.snd measurable_snd proj)
  exact hv.rows.congr fun n z => (p_identity G hq n z).symm

end Grid

end Ordered.ScaleEvolution
end
