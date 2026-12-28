-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeBoundRows
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.RingTheory.SimpleRing.Principal
public import Ordered.Proofs.LongitudeEnergy

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Cross covariance from independence of added frequencies

It is enough for the high-minus-low increment at the first point to
be independent of the two low field coordinates. The increment does
not need a separate Gaussian-law hypothesis. Cancellation against the
nonzero low characteristic function identifies every joint projection,
including projections of variance zero.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GaussianSites

variable {T : Type} [MeasurableSpace T] {X : Interaction} (F G : GaussianSites T X)

private def cf (v t : ℝ) : ℂ := (exp (-(v * t^2 / 2)) : ℝ)

private theorem cf_normal (q : ℝ≥0) (t : ℝ) :
    charFun (gaussianReal 0 q) t = cf q t := by
  rw [charFun_gaussianReal, cf, Complex.ofReal_exp]
  push_cast
  simp

private theorem of_cf {Z : X.Ω → ℝ} (hZ : AEMeasurable Z X.μ) (v : ℝ)
    (h : ∀ t, charFun (X.μ.map Z) t = cf v t) :
    ∃ q : ℝ≥0, (q:ℝ) = v ∧ HasLaw Z (gaussianReal 0 q) X.μ := by
  have hp : IsProbabilityMeasure (X.μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  have hv : 0 ≤ v := by
    have hu := norm_charFun_le_one (μ := X.μ.map Z) (1:ℝ)
    rw [h, cf, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff] at hu
    linarith
  let q : ℝ≥0 := ⟨v,hv⟩
  refine ⟨q,rfl,hZ,?_⟩
  apply Measure.ext_of_charFun
  funext t
  rw [h, cf_normal]
  rfl

theorem eval_meas (t : T) : Measurable (fun z => F.φ z t) :=
  F.field_meas.comp (measurable_id.prodMk measurable_const)

private theorem single_char (t : T) (r u : ℝ) :
    charFun (X.μ.map (fun z => r * F.φ z t)) u = cf (r^2 * F.K t t) u := by
  obtain ⟨q,hq,hl⟩ := F.projections 1 (fun _ => t) (fun _ => r)
  have hh : HasLaw (fun z => r * F.φ z t) (gaussianReal 0 q) X.μ := by simpa using hl
  rw [hh.map_eq, cf_normal, hq]
  simp [sq]

/-- This follows in particular from independent longitude blocks. -/
def IncrementIndependent : Prop :=
  ∀ t u, IndepFun (fun z => F.φ z t - G.φ z t) (fun z => (G.φ z t, G.φ z u)) X.μ

theorem coupled_of_increment (h : F.IncrementIndependent G) : F.Coupled G G.selfCov := by
  intro t u r s
  have hf := F.eval_meas t
  have hg := G.eval_meas t
  have hu := G.eval_meas u
  let D := fun z => r * (F.φ z t - G.φ z t)
  let L := fun z => r * G.φ z t
  let Z := fun z => r * F.φ z t + s * G.φ z u
  let S := fun z => r * G.φ z t + s * G.φ z u
  have hd : Measurable D := (hf.sub hg).const_mul _
  have hl : Measurable L := hg.const_mul _
  have hs : Measurable S := hl.add (hu.const_mul _)
  have hz : Measurable Z := (hf.const_mul _).add (hu.const_mul _)
  have hind₁ : IndepFun D L X.μ := (h t u).comp
    (φ := fun x => r*x) (ψ := fun p : ℝ × ℝ => r*p.1) (by fun_prop) (by fun_prop)
  have hind₂ : IndepFun D S X.μ := (h t u).comp
    (φ := fun x => r*x) (ψ := fun p : ℝ × ℝ => r*p.1 + s*p.2) (by fun_prop) (by fun_prop)
  obtain ⟨q,hq,hq'⟩ := G.pair t u r s
  change (q:ℝ) = r^2 * G.K t t + 2*r*s * G.selfCov t u + s^2 * G.K u u at hq
  change HasLaw S _ X.μ at hq'
  refine of_cf (X := X) hz.aemeasurable _ (fun a => ?_)
  have h₁ := congrFun (hind₁.charFun_map_fun_add_eq_mul hd.aemeasurable hl.aemeasurable) a
  have h₂ := congrFun (hind₂.charFun_map_fun_add_eq_mul hd.aemeasurable hs.aemeasurable) a
  have he : (fun z => D z + L z) = fun z => r * F.φ z t := by
    ext z
    unfold D L
    ring
  have he' : (fun z => D z + S z) = Z := by
    ext z
    unfold D S Z
    ring
  rw [he, Pi.mul_apply, single_char] at h₁
  rw [he', Pi.mul_apply, hq'.map_eq, cf_normal] at h₂
  have hL : charFun (X.μ.map L) a = cf (r^2 * G.K t t) a := G.single_char _ _ _
  rw [hL] at h₁
  have hn : cf (r^2 * G.K t t) a ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  rw [h₂]
  apply mul_right_cancel₀ hn
  rw [mul_right_comm, ← h₁]
  unfold cf
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← exp_add, ← exp_add, hq]
  congr 2
  ring

/-! ## Realization by independent mode blocks

The consecutive blocks may group the sine and cosine coordinates
for a given frequency, or a whole band of absolute frequencies. All
points in a single block belong to the same random function.
-/

structure Blocks (I : Type) (A : ℕ → GaussianSites T X) where
  modes : I → X.Ω → T → ℝ
  support : ℕ → Finset I
  mono : Monotone support
  meas : ∀ i, Measurable (modes i)
  independent : iIndepFun modes X.μ
  sum : ∀ n t, (fun z => (A n).φ z t) =ᵐ[X.μ]
    (fun z => ∑ i ∈ support n, modes i z t)

namespace Blocks

variable {I : Type} {A : ℕ → GaussianSites T X} (W : Blocks I A)

private def evalSum (S : Finset I) (t : T) (Z : S → T → ℝ) := ∑ i, Z i t

omit [MeasurableSpace T] in
private theorem evalSum_meas (S : Finset I) (t : T) : Measurable (evalSum S t) := by
  unfold evalSum
  fun_prop

private theorem evalSum_eq (S : Finset I) (t : T) (z : X.Ω) :
    evalSum S t (fun i => W.modes i z) = ∑ i ∈ S, W.modes i z t := by
  unfold evalSum
  exact Finset.sum_attach S (fun i => W.modes i z t)

include W

theorem increment {n m : ℕ} (hn : n ≤ m) : (A m).IncrementIndependent (A n) := by
  classical
  intro t u
  let L := W.support n
  let H := W.support m \ L
  have h : Disjoint H L := sdiff_disjoint
  have h₀ := W.independent.indepFun_finset H L h W.meas
  have hi := h₀.comp (evalSum_meas H t)
    ((evalSum_meas L t).prodMk (evalSum_meas L u))
  refine hi.congr ?_ ?_
  · filter_upwards [W.sum m t, W.sum n t] with z hm' hn'
    change evalSum H t (fun i => W.modes i z) = (A m).φ z t - (A n).φ z t
    rw [W.evalSum_eq, hm', hn']
    exact sum_sdiff_eq_sub (W.mono hn)
  · filter_upwards [W.sum n t, W.sum n u] with z ht hu
    change (evalSum L t (fun i => W.modes i z), evalSum L u (fun i => W.modes i z)) =
      ((A n).φ z t, (A n).φ z u)
    rw [W.evalSum_eq, W.evalSum_eq, ht, hu]

theorem coupled {n m : ℕ} (hn : n ≤ m) :
    (A m).Coupled (A n) (A n).selfCov :=
  (A m).coupled_of_increment (A n) (W.increment hn)

theorem mixed_mean {n m : ℕ} (hn : n ≤ m) (t u : T) :
    Mean X.μ (fun z => (A m).φ z t * (A n).φ z u) ((A n).selfCov t u) := by
  have h := W.coupled hn t u
  refine ((((h.moment 1 1 2).sub (h.left 2)).sub (h.right 2)).scale (1/2)).congr
    (fun z => by ring) ?_
  norm_num [gaussMoment]
  ring

end Blocks

end GaussianSites

end Ordered.Longitude
