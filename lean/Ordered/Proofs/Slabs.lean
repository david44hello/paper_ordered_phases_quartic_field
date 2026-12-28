-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Spheres

/-! Section 24 and the conditional-expectation step of Section 25.
The observation law is local. There is no whole-space extension assumption on P. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Topology ENNReal RealInnerProductSpace

namespace Ordered

variable {P Q : State} {F : Field → ℝ} {H R r C : ℝ} {c : E}

def annulus (c : E) (R : ℝ) : Set Space :=
  {x | dist (coord.symm x) c ∈ Ioo (19/10*R) (31/10*R)}

/-- The slabs have open radial support and a log-width of one sixteenth
of one step. This works also at the two endpoint spheres. -/
def slab (c : E) (R : ℝ) (n j : ℕ) : Set Space :=
  {x | dist (coord.symm x) c ∈ Ioo
    (sphereRadius R n j * Real.exp (-(angle n/32)))
    (sphereRadius R n j * Real.exp (angle n/32))}

def rotate (c : E) (g : O) := act g (c - g c)

def OnSlabs (c : E) (R : ℝ) (n : ℕ) (f : ℕ → Field → ℝ) : Prop :=
  ∀ j ≤ n, Measurable[regionSigma (slab c R n j)] (f j) ∧ ∃ a : ℝ, ∀ X, |f j X| ≤ a

def sineSum (P : State) (c : E) (g : O) (n : ℕ) (f : ℕ → Field → ℝ) (t : ℝ) :=
  ∑ j ∈ Finset.range n, |mean P (fun X => Real.sin (t*(f j (rotate c g X) - f j X)))|

def incrementSum (P : State) (n : ℕ) (f : ℕ → Field → ℝ) :=
  ∑ j ∈ Finset.range n, mean P (fun X => (f (j+1) X - f j X)^2)

/-- The area comparison concerns only the annulus about c. -/
def Dominated (P Q : State) (c : E) (R A : ℝ) : Prop :=
  marginal P (annulus c R) ≤ ENNReal.ofReal (Real.exp (A * R^2)) • marginal Q (annulus c R)

/-- The fixed-placement signed sine estimate, specialized to the chosen slabs.
Q must work for all partitions, phase factors, tests and dominated laws. -/
def SineLaw (Q : State) (c : E) (g : ℝ → O) (R C : ℝ) : Prop :=
  ∀ P : State, ∀ A : ℝ, 0 ≤ A → Dominated P Q c R A →
    ∀ n : ℕ, 0 < n → ∀ f, OnSlabs c R n f → ∀ t : ℝ, 0 < t →
      sineSum P c (g (angle n)) n f t ≤ C * (A * R^2 + R^2 + t^2 * incrementSum P n f)

/-- A local version of the prediction, valid at the original and rotated
observations for this fixed rotation. -/
def SlabPredictions (P : State) (F : Field → ℝ) (H R : ℝ) (c : E) (g : ℝ → O) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ f, OnSlabs c R n f ∧
    (∀ j ≤ n, f j =ᵐ[P.toMeasure] prediction P F H R c n j) ∧
    ∀ j < n, f j ∘ rotate c (g (angle n)) =ᵐ[P.toMeasure]
      P.toMeasure[F ∘ rotate c (g (angle n)) | ringExterior H R c n j]

theorem increment_eq {n : ℕ} {f : ℕ → Field → ℝ}
    (he : ∀ j ≤ n, f j =ᵐ[P.toMeasure] prediction P F H R c n j) :
    incrementSum P n f = losses P F H R c n := by
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  apply integral_congr_ae
  filter_upwards [he j hj'.le, he (j+1) hj'] with X h₁ h₂
  simp only [h₁,h₂]

/-- Bound an increment of a prediction by the bound on the test increment. -/
theorem cond_bound (U : Set Space)
    (hi : Integrable F P.toMeasure) (b : ℝ) (hb : ∀ᵐ X ∂P.toMeasure, |F X| ≤ b) :
    ∀ᵐ X ∂P.toMeasure, |P.toMeasure[F | regionSigma U] X| ≤ b := by
  have hm := regionSigma_le U
  have upper := condExp_mono (m := regionSigma U) hi (integrable_const b)
    (hb.mono fun _ hx => (abs_le.mp hx).2)
  have lower := condExp_mono (m := regionSigma U) (integrable_const (-b)) hi
    (hb.mono fun _ hx => (abs_le.mp hx).1)
  rw [condExp_const hm b] at upper
  rw [condExp_const hm (-b)] at lower
  filter_upwards [lower,upper] with X h₁ h₂
  exact abs_le.mpr ⟨h₁,h₂⟩

def trialSine (P : State) (F : Field → ℝ) (H R : ℝ) (c : E) (g : ℝ → O) (t : ℝ)
    (n j : ℕ) := mean P (fun X => Real.sin (t *
      (P.toMeasure[F ∘ rotate c (g (angle n)) - F | ringExterior H R c n j] X)))

theorem trialSine_bound {g : ℝ → O} {A : ℝ}
    (hf : SmoothLocal P r F) (hpred : SlabPredictions P F H R c g)
    (hA : 0 ≤ A) (hd : Dominated P Q c R A) (hs : SineLaw Q c g R C)
    (hC : 0 < C) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ Finset.range n, |trialSine P F H R c g t n j| ≤
      (C * (A+1)) * (R^2 + t^2*losses P F H R c n) := by
  obtain ⟨f,hf',he,hu⟩ := hpred n hn
  have hi := hf.memLp.integrable one_le_two
  have hg : Integrable (F ∘ rotate c (g (angle n))) P.toMeasure := by
    obtain ⟨b,hb⟩ := hf.2.1
    apply Integrable.of_bound (hf.measurable.comp (measurable_act _ _)).aestronglyMeasurable b
    exact ae_of_all _ fun X => by simpa [Real.norm_eq_abs,rotate] using hb (rotate c (g (angle n)) X)
  have eq : ∑ j ∈ Finset.range n, |trialSine P F H R c g t n j| =
      sineSum P c (g (angle n)) n f t := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    apply congrArg abs
    apply integral_congr_ae
    filter_upwards [he j hj'.le, hu j hj', condExp_sub hg hi (ringExterior H R c n j)]
      with X h₁ h₂ h₃
    unfold prediction at h₁
    rw [h₃, Pi.sub_apply, ← h₁]
    exact congrArg (fun y => Real.sin (t*(y - f j X))) h₂.symm
  rw [eq]
  have hb := hs P A hA hd n hn f hf' t ht
  rw [increment_eq he] at hb
  refine hb.trans ?_
  have hx : 0 ≤ losses P F H R c n :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  linarith only [show 0 ≤ C*A*t^2*losses P F H R c n by positivity]

end Ordered
end
