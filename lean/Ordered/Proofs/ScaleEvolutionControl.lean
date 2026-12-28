-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionLocalization

/-! Progressively stopped controls and the corrected noise. All paths are
clamped at q when extending the coefficients to earlier times. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {q : ℝ}

def Modes.push (M : Modes E I) (t : ℝ) (z : Noise I) : E :=
  ∑ i, (M.r t i * z i) • M.b i

structure Control (E I : Type) [NormedAddCommGroup E] (q : ℝ) where
  a : ℝ → E → Noise I
  gate : ℝ → E → ℝ
  ca : ContinuousOn (fun p : ℝ × E => a p.1 p.2) (Ici q ×ˢ univ)
  cg : ContinuousOn (fun p : ℝ × E => gate p.1 p.2) (Ici q ×ˢ univ)

namespace Control
variable (u : Control E I q) (M : Modes E I) (X : Paths E Ω q)

def cut (n : ℕ) : Control E I q where
  a := u.a
  gate t x := max (u.gate t x) (‖x‖ - n)
  ca := u.ca
  cg := continuous_max.comp_continuousOn (u.cg.prodMk
    (continuous_snd.norm.sub continuous_const).continuousOn)

def live (x : Ω) (t : ℝ) :=
  active q (fun r => u.gate r (X.X r x)) (max q t)

def value (x : Ω) (t : ℝ) : Noise I :=
  if u.live X x t then u.a (max q t) (X.X (max q t) x) else 0

def drift (x : Ω) (t : ℝ) := -M.push (max q t) (u.value X x t)
def energy (x : Ω) := ∫ t in Ioi q, ‖u.value X x t‖ ^ 2

def innovation (x : Ω) (s : ℝ) :=
  X.X (max q s) x - X.X q x - ∫ t in Ioc q s, u.drift M X x t

def driver (x : Ω) : E × (ℝ → E) := (X.X q x, u.innovation M X x)

section
omit [NormedSpace ℝ E] [Fintype I] [BorelSpace E] [FiniteDimensional ℝ E]

lemma below {x : Ω} {t : ℝ} (ht : q ≤ t) (h : u.live X x t) : u.gate t (X.X t x) < 0 :=
  h t ⟨ht,le_max_right _ _⟩

lemma value_eq {x : Ω} {t : ℝ} (ht : q ≤ t) (h : u.live X x t) :
    u.value X x t = u.a t (X.X t x) := by
  rw [value, ite_eq_left h, max_eq_right ht]

lemma cut_eq {x : Ω} {n : ℕ} (hx : x ∈ X.ball n) :
    (u.cut n).value X x = u.value X x := by
  funext t
  have h : (u.cut n).live X x t ↔ u.live X x t := by
    constructor
    · exact fun h r hr => (max_lt_iff.mp (h r hr)).1
    · exact fun h r hr => max_lt (h r hr) (sub_neg.mpr (hx r hr.1))
  simp only [value,h,show (u.cut n).a = u.a from rfl]

end

omit [BorelSpace E] [FiniteDimensional ℝ E] in
lemma driver_eq {x : Ω} {n : ℕ} (hx : x ∈ X.ball n) :
    (u.cut n).driver M X x = u.driver M X x := by
  unfold driver innovation drift
  rw [u.cut_eq X hx]

section
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma lift_meas {F : Type} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {f : ℝ → E → F} (hc : ContinuousOn (fun p : ℝ × E => f p.1 p.2) (Ici q ×ˢ univ)) :
    Measurable (fun p : ℝ × Ω => f (max q p.1) (X.X (max q p.1) p.2)) := by
  let g := fun t x => f (max q t) (X.X (max q t) x)
  have hcont (x : Ω) : Continuous (fun t => g t x) := by
    have hk : Continuous (fun t : ℝ => max q t) := continuous_const.max continuous_id
    exact hc.comp_continuous (hk.prodMk
      ((X.cont x).comp_continuous hk (fun _ => le_max_left _ _)))
      (fun _ => ⟨le_max_left _ _,mem_univ _⟩)
  refine measurable_uncurry_of_continuous_of_measurable (u := g) hcont fun t => ?_
  have ht : Continuous (fun y => f (max q t) y) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ => ⟨le_max_left _ _,mem_univ _⟩
  exact ht.measurable.comp (X.meas _)

omit [Fintype I] in
lemma live_meas : MeasurableSet {p : Ω × ℝ | u.live X p.1 p.2} := by
  let g := fun (r : ℝ) (p : Ω × ℝ) =>
    u.gate (min r (max q p.2)) (X.X (min r (max q p.2)) p.1)
  have he : {p : Ω × ℝ | u.live X p.1 p.2} = inside q g := by
    ext p
    constructor
    · intro h r hr
      exact h _ ⟨le_min hr (le_max_left _ _),min_le_right _ _⟩
    · intro h r hr
      simpa only [g,min_eq_left hr.2] using h r hr.1
  rw [he]
  apply inside_meas
  · intro r hr
    have hm := (lift_meas X u.cg).comp
      ((measurable_const.min (measurable_const.max measurable_snd)).prodMk measurable_fst :
        Measurable (fun p : Ω × ℝ => (min r (max q p.2),p.1)))
    simpa only [Function.comp_def, max_eq_right (le_min hr (le_max_left _ _))] using hm
  · intro p
    have hk : ContinuousOn (fun r => min r (max q p.2)) (Ici q) :=
      (continuous_id.min continuous_const).continuousOn
    exact u.cg.comp (hk.prodMk ((X.cont _).comp hk fun _ ht =>
      le_min ht (le_max_left _ _))) (fun _ ht => ⟨le_min ht (le_max_left _ _),mem_univ _⟩)

lemma value_meas : Measurable (fun p : Ω × ℝ => u.value X p.1 p.2) := by
  exact Measurable.ite (u.live_meas X) ((lift_meas X u.ca).comp measurable_swap) measurable_const

lemma energy_meas : Measurable (u.energy X) :=
  (((u.value_meas X).norm.pow_const 2).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi q))).measurable

end

lemma drift_meas : Measurable (fun p : Ω × ℝ => u.drift M X p.1 p.2) := by
  unfold drift Modes.push
  have hv := u.value_meas X
  have hm (i : I) : Measurable (fun p : Ω × ℝ => u.value X p.1 p.2 i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp hv
  unfold Modes.r
  fun_prop (disch := exact hm _)

lemma driver_meas : Measurable (u.driver M X) := by
  refine (X.meas q).prodMk (Measurable.of_eval (f := u.innovation M X) fun t => ?_)
  exact ((X.meas (max q t)).sub (X.meas q)).sub
    ((u.drift_meas M X).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc q t))).measurable

end Control
end Ordered.ScaleEvolution
end
