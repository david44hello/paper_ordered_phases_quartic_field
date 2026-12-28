-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Ordered.Proofs.TruePairSup
public import Ordered.Proofs.TruePairFrozen
public import Ordered.Proofs.TruePairSignal

/-! Apply the scalar maximal inequality at each vertex and each difference
of two vertices. Finite sums recover the heat norm. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block
open Ordered.TruePair.Maximal
variable {I T Ω : Type} [Fintype I] [m : MeasurableSpace Ω]
  [TopologicalSpace T] [SecondCountableTopology T] [CompactSpace T] [Nonempty T] [LinearOrder T]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration T m} {g : Model I}
  {p : Heat g} {a : ℝ}

/-- Null-set issues for uncountable time are avoided by requiring the
chosen continuous version of the paths. -/
structure Driver (B : T → Ω → I → ℝ) (ℱ : Filtration T m) (μ : Measure Ω) : Prop where
  continuous : ∀ ω, Continuous (fun s => B s ω)
  measurable : ∀ s, Measurable (B s)
  martingale : ∀ f : (I → ℝ) →ₗ[ℝ] ℝ, Martingale (fun s ω => f (B s ω)) ℱ μ
  moments : ∀ f : (I → ℝ) →ₗ[ℝ] ℝ, ∀ s, Integrable (fun ω => f (B s ω)^128) μ

def mat (g : Model I) (K : Kernel I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun := act g K
  map_add' x y := by funext i; simp [act,smear,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [act,smear,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def read (g : Model I) (K : Kernel I) (k : Index I) := (coord k).comp (mat g K)

def env (p : Heat g) (a : ℝ) (B : T → Ω → I → ℝ) (K : Kernel I) (ω : Ω) :=
  ∑ k : Index I, p.weight a k * Maximal.top (fun s ω => (read g K k (B s ω))^64) ω ^ 2

variable {B : T → Ω → I → ℝ}

lemma power_64 (b : ℝ) : (b^64)^2 = b^128 := by rw [← pow_mul]

theorem scalar (hb : Driver B ℱ μ) (f : (I → ℝ) →ₗ[ℝ] ℝ) {b : T} (he : ∀ t, t ≤ b) :
    let Z := Maximal.top (fun s ω => (f (B s ω))^64)
    Integrable (fun ω => Z ω ^ 2) μ ∧ (∫ ω, Z ω ^ 2 ∂μ) ≤ 4 * ∫ ω, f (B b ω)^128 ∂μ := by
  let X := fun s ω => f (B s ω)
  let Y := fun s ω => X s ω ^ 64
  have hx : Martingale X ℱ μ := hb.martingale f
  have hmeas (s) : StronglyMeasurable[ℱ s] (Y s) := by
    let _ : MeasurableSpace Ω := ℱ s
    exact (hx.stronglyAdapted s).pow 64
  have hl (s) : MemLp (Y s) 2 μ := by
    refine (memLp_two_iff_integrable_sq ((hmeas s).mono (ℱ.le s)).aestronglyMeasurable).mpr ?_
    simp only [Y,X,power_64]
    exact hb.moments f s
  have hi (s) : Integrable (Y s) μ := (hl s).integrable (by norm_num)
  have hy : Submartingale Y ℱ μ := by
    refine ⟨hmeas,?_,hi⟩
    intro s t hst
    have hc := (show Even 64 by decide).convexOn_pow (𝕜 := ℝ)
    have hj := hc.map_condExp_le_univ (ℱ.le s)
      (continuous_id.pow 64).lowerSemicontinuous (hx.integrable t) (hi t)
    filter_upwards [hj,hx.condExp_ae_eq hst] with ω hω heq
    change (μ[X t | ℱ s] ω)^64 ≤ μ[Y t | ℱ s] ω at hω
    rw [heq] at hω
    exact hω
  have hc (ω) : Continuous (fun t => Y t ω) :=
    (f.continuous_of_finiteDimensional.comp (hb.continuous ω)).pow _
  have h := doob hy hl (fun _ _ => by unfold Y; positivity) hc b he
  simp only [Y,X,power_64] at h
  exact h

omit m [TopologicalSpace T] [SecondCountableTopology T] [CompactSpace T] [Nonempty T]
  [LinearOrder T] in
theorem env_nonneg (ha : 0 < a) (B : T → Ω → I → ℝ) (K : Kernel I) (ω : Ω) :
    0 ≤ env p a B K ω :=
  Finset.sum_nonneg fun k _ => mul_nonneg (p.weight_pos ha k) (sq_nonneg _)

omit [SecondCountableTopology T] [Nonempty T] [IsProbabilityMeasure μ] in
theorem cover (hb : Driver B ℱ μ) (ha : 0 < a) (K : Kernel I) (s : T) (ω : Ω) :
    p.cost a (act g K (B s ω)) ≤ env p a B K ω := by
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (p.weight_pos ha k)
  let f := read g K k
  have hc (ω) : Continuous (fun t => f (B t ω) ^ 64) :=
    (f.continuous_of_finiteDimensional.comp (hb.continuous ω)).pow _
  change f (B s ω) ^ 128 ≤ _
  rw [← power_64]
  exact pow_le_pow_left₀ (by positivity) (Maximal.upper (X := fun t ω => f (B t ω)^64) hc s ω) 2

theorem env_bound (hb : Driver B ℱ μ) (ha : 0 < a) (K : Kernel I) {b : T} (he : ∀ t, t ≤ b) :
    Integrable (env p a B K) μ ∧
      (∫ ω, env p a B K ω ∂μ) ≤ 4 * ∫ ω, p.cost a (act g K (B b ω)) ∂μ := by
  have hi (k : Index I) := (scalar hb (read g K k) he).1.const_mul (p.weight a k)
  have hj (k : Index I) : Integrable (fun ω =>
      p.weight a k * (coord k (act g K (B b ω)))^128) μ :=
    (hb.moments (read g K k) b).const_mul (p.weight a k)
  refine ⟨integrable_finsetSum _ fun k _ => hi k,?_⟩
  unfold env Heat.cost
  rw [integral_finsetSum _ (fun k _ => hi k),integral_finsetSum _ (fun k _ => hj k),Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_const_mul,integral_const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scalar hb (read g K k) he).2 (p.weight_pos ha k)

end Block
end Ordered.TruePair
end
