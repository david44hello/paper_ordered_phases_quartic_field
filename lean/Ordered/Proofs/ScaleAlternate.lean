-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSampleSequence

/-! Interleave two unrelated approximations of the same space. All convergence here is on the common volume measure. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts
namespace Alternate
variable {X : Type*} {u v : ℕ → X} {x : X}

def combine (u v : ℕ → X) (n : ℕ) := if n % 2 = 0 then u (n/2) else v (n/2)

@[simp] lemma even (u v : ℕ → X) (n : ℕ) : combine u v (2*n) = u n := by
  simp [combine]

@[simp] lemma odd (u v : ℕ → X) (n : ℕ) : combine u v (2*n+1) = v n := by
  unfold combine
  rw [ite_eq_right (by omega),show (2*n+1)/2 = n by omega]

lemma each {p : ℕ → Prop} (ha : ∀ n, p (2*n)) (hb : ∀ n, p (2*n+1)) (n : ℕ) : p n := by
  by_cases h : n % 2 = 0
  · exact (show 2*(n/2) = n by omega) ▸ ha (n/2)
  · exact (show 2*(n/2)+1 = n by omega) ▸ hb (n/2)

lemma eventually {p : ℕ → Prop} (ha : ∀ᶠ n in atTop, p (2*n))
    (hb : ∀ᶠ n in atTop, p (2*n+1)) : ∀ᶠ n in atTop, p n := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 ha
  obtain ⟨b,hb⟩ := eventually_atTop.1 hb
  refine eventually_atTop.2 ⟨2*(a+b),fun n hn => ?_⟩
  by_cases h : n % 2 = 0
  · simpa only [show 2*(n/2) = n by omega] using ha (n/2) (by omega)
  · simpa only [show 2*(n/2)+1 = n by omega] using hb (n/2) (by omega)

theorem limit {F : Filter X} (ha : Tendsto (fun n => u (2*n)) atTop F)
    (hb : Tendsto (fun n => u (2*n+1)) atTop F) : Tendsto u atTop F := by
  intro s hs
  exact eventually (p := fun n => u n ∈ s) (ha hs) (hb hs)

theorem mapped {Y : Type*} (f : X → Y) {F : Filter Y}
    (ha : Tendsto (fun n => f (u n)) atTop F)
    (hb : Tendsto (fun n => f (v n)) atTop F) :
    Tendsto (fun n => f (combine u v n)) atTop F := by
  apply limit
  · simpa only [even] using! ha
  · simpa only [odd] using! hb

variable [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ} {g : X → ℝ}

theorem measure (ha : Converges μ (fun n => f (2*n)) g)
    (hb : Converges μ (fun n => f (2*n+1)) g) : Converges μ f g := by
  refine ⟨each (p := fun n => Measurable (f n)) ha.meas hb.meas,
    tendstoInMeasure_iff_dist.mpr fun ε hε => ?_⟩
  exact limit (tendstoInMeasure_iff_dist.mp ha.lim ε hε) (tendstoInMeasure_iff_dist.mp hb.lim ε hε)

theorem strong (ha : Strong μ 2 (fun n => f (2*n)) g)
    (hb : Strong μ 2 (fun n => f (2*n+1)) g) : Strong μ 2 f g :=
  ⟨each (p := fun n => Measurable (f n)) ha.meas hb.meas,
   each (p := fun n => MemLp (f n) 2 μ) ha.mem hb.mem,ha.limit,limit ha.norm hb.norm⟩

variable {Z : Type*} {A B : ℕ → Z}

theorem measured (w : Z → X → ℝ)
    (ha : Converges μ (fun n => w (A n)) g) (hb : Converges μ (fun n => w (B n)) g) :
    Converges μ (fun n => w (combine A B n)) g := by
  apply measure
  · simpa only [even] using! ha
  · simpa only [odd] using! hb

theorem squared (w : Z → X → ℝ)
    (ha : Strong μ 2 (fun n => w (A n)) g) (hb : Strong μ 2 (fun n => w (B n)) g) :
    Strong μ 2 (fun n => w (combine A B n)) g := by
  apply strong
  · simpa only [even] using! ha
  · simpa only [odd] using! hb

end Alternate

end Ordered.ScaleEvolution
end
