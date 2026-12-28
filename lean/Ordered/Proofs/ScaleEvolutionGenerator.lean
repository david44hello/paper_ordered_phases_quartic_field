-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionGaussian
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The generator in diagonal coordinates. The weighted graph enters via its
orthonormal modes b and the positive eigenvalues of I + L. Neither
orthogonality nor a particular choice of coordinates is needed for Itô. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace ContDiff

namespace Ordered.ScaleEvolution
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

abbrev Params (E I : Type) := E × (I → ℝ)
abbrev Noise (I : Type) := EuclideanSpace ℝ I

structure Modes (E I : Type) where
  b : I → E
  mass : I → ℝ
  pos : ∀ i, 0 < mass i

namespace Modes
variable (M : Modes E I)

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

def r (s : ℝ) (i : I) := (M.mass i + s)⁻¹
def amp (s : ℝ) (i : I) := Real.sqrt (M.r s i)
def speed (s : ℝ) (i : I) := -(M.r s i ^ 2) / (2 * M.amp s i)

lemma r_pos {s : ℝ} (hs : 0 ≤ s) (i : I) : 0 < M.r s i :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg (M.pos i) hs)

lemma r_deriv {s : ℝ} (hs : 0 ≤ s) (i : I) :
    HasDerivAt (fun t => M.r t i) (-(M.r s i ^ 2)) s := by
  simpa [r, div_eq_mul_inv] using! ((hasDerivAt_id' s).const_add (M.mass i)).inv
    (add_pos_of_pos_of_nonneg (M.pos i) hs).ne'

lemma speed_mul {s : ℝ} (hs : 0 ≤ s) (i : I) :
    M.speed s i * M.amp s i = -(M.r s i ^ 2) / 2 := by
  have hp : 0 < M.amp s i := Real.sqrt_pos.mpr (M.r_pos hs i)
  unfold speed
  field_simp

lemma amp_zero : Tendsto M.amp atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have h := (tendsto_const_nhds (x := M.mass i)).add_atTop tendsto_id
  simpa [amp, r] using h.inv_tendsto_atTop.sqrt
end

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] in
lemma amp_deriv {s : ℝ} (hs : 0 ≤ s) : HasDerivAt M.amp (M.speed s) s :=
  hasDerivAt_pi.mpr fun i => (M.r_deriv hs i).sqrt (M.r_pos hs i).ne'

def atScale (f : Params E I → ℝ) (s : ℝ) (x : E) := f (x, M.amp s)

def v (i : I) : Params E I := (M.b i, 0)

/-- Brownian integrand, with *positive* gradient. -/
def G (f : Params E I → ℝ) (s : ℝ) (x : E) : Noise I :=
  WithLp.toLp 2 (fun i => M.r s i * M.atScale (D (M.v i) f) s x)

/-- Time derivative and half the trace of the second derivative. -/
def L (f : Params E I → ℝ) (s : ℝ) (x : E) :=
  M.atScale (D (0, M.speed s) f) s x +
    (∑ i, M.r s i ^ 2 * M.atScale (D (M.v i) (D (M.v i) f)) s x) / 2

variable {f g : Params E I → ℝ} {s : ℝ} {x : E}

theorem time (hf : Test f) (hs : 0 ≤ s) (x : E) :
    HasDerivAt (fun t => M.atScale f t x) (M.atScale (D (0, M.speed s) f) s x) s :=
  (hf.diff (x, M.amp s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s x).prodMk (M.amp_deriv hs))

lemma spatial (hf : Test f) (s : ℝ) (y : E) :
    D y (M.atScale f s) = M.atScale (D (y, 0) f) s := by
  funext x
  have h := (hf.diff (x, M.amp s)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (M.amp s) x))
  exact congrArg (fun L : E →L[ℝ] ℝ => L y) h.fderiv

theorem generator (hf : Test f) (hs : 0 ≤ s) (x : E) :
    M.L f s x = deriv (fun t => M.atScale f t x) s +
      (∑ i, M.r s i ^ 2 * D (M.b i) (D (M.b i) (M.atScale f s)) x) / 2 := by
  simp only [L, (M.time hf hs x).deriv, M.spatial hf, M.spatial (hf.dir _), v]

theorem harmonic [FiniteDimensional ℝ E] {μ : Measure (I → ℝ)}
    (h : Standard μ) {u : E → ℝ} (hu : Test u) (hs : 0 ≤ s) (x : E) :
    M.L (avg M.b μ u) s x = 0 := by
  simp only [L, atScale, v, avg_spatial _ h hu, avg_spatial _ h (hu.dir _),
    avg_amplitude _ h hu, M.speed_mul hs]
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by ring

lemma G_add (hf : Test f) (hg : Test g) (s : ℝ) (x : E) :
    M.G (fun a => f a + g a) s x = M.G f s x + M.G g s x := by
  ext i
  change M.r s i * _ = M.r s i * _ + M.r s i * _
  simp only [hf.D_add hg, atScale, mul_add]

lemma G_mul (hf : Test f) (hg : Test g) (s : ℝ) (x : E) :
    M.G (fun a => f a * g a) s x =
      M.atScale f s x • M.G g s x + M.atScale g s x • M.G f s x := by
  ext i
  simp only [G, atScale, hf.D_mul hg, PiLp.add_apply, PiLp.smul_apply,
    WithLp.ofLp_toLp, smul_eq_mul]
  ring

lemma L_add (hf : Test f) (hg : Test g) (s : ℝ) (x : E) :
    M.L (fun a => f a + g a) s x = M.L f s x + M.L g s x := by
  simp only [L, atScale, hf.D_add hg, (hf.dir _).D_add (hg.dir _), mul_add,
    Finset.sum_add_distrib]
  ring

lemma L_scale (hf : Test f) (c s : ℝ) (x : E) :
    M.L (fun a => c * f a) s x = c * M.L f s x := by
  have d (v) {g : Params E I → ℝ} (hg : Test g) :
      D v (fun a => c * g a) = fun a => c * D v g a := by
    simp only [(Test.const c).D_mul hg, Test.D_const, mul_zero, add_zero]
  simp only [L, atScale, d _ hf, d _ (hf.dir _)]
  rw [mul_add, ← mul_div_assoc, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma L_mul (hf : Test f) (hg : Test g) (s : ℝ) (x : E) :
    M.L (fun a => f a * g a) s x =
      M.atScale f s x * M.L g s x + M.atScale g s x * M.L f s x +
        ⟪M.G f s x, M.G g s x⟫_ℝ := by
  simp only [L, atScale, hf.D_mul hg, (hf.mul (hg.dir _)).D_add (hg.mul (hf.dir _)),
    hf.D_mul (hg.dir _), hg.D_mul (hf.dir _), PiLp.inner_apply, G,
    Real.inner_apply]
  simp only [mul_add, Finset.sum_add_distrib, add_div, ← mul_div_assoc, Finset.mul_sum]
  have h (a : ℝ) (u : I → ℝ) :
      (∑ i, M.r s i ^ 2 * (a * u i)) = ∑ i, a * (M.r s i ^ 2 * u i) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have k (u w : I → ℝ) :
      (∑ i, M.r s i * u i * (M.r s i * w i)) =
        ∑ i, M.r s i ^ 2 * (u i * w i) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have j (u w : I → ℝ) :
      (∑ i, M.r s i ^ 2 * (u i * w i)) = ∑ i, M.r s i ^ 2 * (w i * u i) :=
    Finset.sum_congr rfl fun _ _ => by ring
  simp only [h, k, j]
  ring

end Modes
end Ordered.ScaleEvolution
end
