-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairTime
public import Ordered.Proofs.TruePairTrace

/-! The true field in Section 13. We work with the mass resolvent
itself and its scale derivative, in site-volume coordinates. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
open Function
namespace Block

variable {I Ω : Type} [Fintype I] {g : Model I} {p : Heat g} {a D L R S U V : ℝ}

abbrev Kernel (I : Type) := I → I → ℝ

/-- The resolvent is (1+s+L)⁻¹, acting by summation against g.w. -/
structure Path (g : Model I) where
  C : ℝ → Kernel I
  meas : ∀ i j, Measurable (fun s => C s i j)
  solves : ∀ s ≥ 1, Pair.Resolvent g.J (fun i => (1+s)*g.w i) (C s)
  sym : ∀ s ≥ 1, ∀ i j, C s i j = C s j i
  deriv : ∀ s ≥ 1, ∀ i j, HasDerivAt (fun u => C u i j) (-comp g.w (C s) (C s) i j) s

def time (a t : ℝ) := a + t*a

theorem time_mem (ha : 1 ≤ a) {t : ℝ} (ht : t ∈ Icc 0 1) :
    time a t ∈ Icc a (2*a) := by
  unfold time
  constructor <;> nlinarith [ht.1,ht.2]

theorem time_cancel (ha : 0 < a) (s : ℝ) : time a ((s-a)/a) = s := by
  unfold time; field_simp; ring

theorem act_deriv {K : ℝ → Kernel I} {T : Kernel I} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun u => K u i j) (T i j) t) (x : I → ℝ) :
    HasDerivAt (fun u => act g (K u) x) (act g T x) t := by
  apply hasDerivAt_pi.mpr
  intro i
  exact HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => ((h i j).const_mul (g.w j)).mul_const (x j))

theorem act_cont {K : ℝ → Kernel I} (h : ∀ i j, ContinuousOn (fun u => K u i j) (Icc 0 1))
    (x : I → ℝ) : ContinuousOn (fun u => act g (K u) x) (Icc 0 1) := by
  refine continuousOn_pi.mpr fun i => ?_
  exact continuousOn_finsetSum _ fun j _ => (continuousOn_const.mul (h i j)).mul continuousOn_const

namespace Path
variable (b : Path g)

def T (s : ℝ) : Kernel I := fun i j => s * b.C s i j

def dT (a t : ℝ) : Kernel I :=
  let s := time a t
  fun i j => a * (b.C s i j - s * comp g.w (b.C s) (b.C s) i j)

def dC (a t : ℝ) : Kernel I :=
  let s := time a t
  fun i j => -a * comp g.w (b.C s) (b.C s) i j

theorem deriv_c (ha : 1 ≤ a) {t : ℝ} (ht : t ∈ Icc 0 1) (i j : I) :
    HasDerivAt (fun r => b.C (time a r) i j) (b.dC a t i j) t := by
  have h : HasDerivAt (time a) a t := by
    simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const a).const_add a
  convert! (b.deriv _ (ha.trans (time_mem ha ht).1) i j).comp t h using 1
  unfold dC; ring

theorem deriv_t (ha : 1 ≤ a) {t : ℝ} (ht : t ∈ Icc 0 1) (i j : I) :
    HasDerivAt (fun r => b.T (time a r) i j) (b.dT a t i j) t := by
  have h : HasDerivAt (time a) a t := by
    simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const a).const_add a
  convert! h.mul (b.deriv_c ha ht i j) using 1
  unfold dT dC; ring

theorem d_cont (ha : 1 ≤ a) (i j : I) :
    ContinuousOn (fun t => b.dC a t i j) (Icc 0 1) ∧
    ContinuousOn (fun t => b.dT a t i j) (Icc 0 1) := by
  have hc (k l : I) : ContinuousOn (fun t => b.C (time a t) k l) (Icc 0 1) :=
    fun _ ht => (b.deriv_c ha ht k l).continuousAt.continuousWithinAt
  have hs : ContinuousOn (time a) (Icc 0 1) := by unfold time; fun_prop
  have hh : ContinuousOn (fun t => comp g.w (b.C (time a t)) (b.C (time a t)) i j)
      (Icc 0 1) := continuousOn_finsetSum _ fun k _ =>
    (continuousOn_const.mul (hc i k)).mul (hc k j)
  exact ⟨continuousOn_const.mul hh,continuousOn_const.mul ((hc i j).sub (hs.mul hh))⟩

theorem d_meas (a : ℝ) (i j : I) :
    Measurable (fun t => b.dC a t i j) ∧ Measurable (fun t => b.dT a t i j) := by
  have ht : Measurable (time a) := by unfold time; fun_prop
  have hc (k l : I) := (b.meas k l).comp ht
  have hh : Measurable (fun t => comp g.w (b.C (time a t)) (b.C (time a t)) i j) :=
    Finset.measurable_fun_sum _ fun k _ => (measurable_const.mul (hc i k)).mul (hc k j)
  exact ⟨measurable_const.mul hh,measurable_const.mul ((hc i j).sub (ht.mul hh))⟩

/-- All entries concern deterministic operators on a free graph.
The second condition uses the derivative with respect to t on [0,1]. -/
def Estimates (p : Heat g) (a L R S U : ℝ) : Prop :=
  Nonempty (Free p a L R S U (b.T a)) ∧
    ∀ t ∈ Icc 0 1, Nonempty (Free p a L R S U (b.dT a t))

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → I → ℝ}

def costScale (D L R S U V : ℝ) := costConst (L+D*R^2) (S+D*U) V

theorem signal (ha : 1 ≤ a) (h : g.Close D) (hd : 0 ≤ D)
    (hu : 0 ≤ U) (hl : 0 ≤ L) (hv : ∑ i, g.w i ≤ V)
    (hX : Measurable X) (hlaw : μ.map X = g.law)
    (e : b.Estimates p a L R S U) :
    let m := costScale D L R S U V
    OnBlock p μ a (2^128*(m+m)) (fun s ω => act g (b.T s) (X ω)) := by
  let m := costScale D L R S U V
  have ha0 : 0 < a := by linarith
  let F := fun (K : Kernel I) (ω : Ω) => p.cost a (act g K (X ω))
  have hF (K : Kernel I) (he : Nonempty (Free p a L R S U K)) :
      Integrable (F K) μ ∧ (∫ ω, F K ω ∂μ) ≤ m * a^32 := by
    obtain ⟨eK⟩ := he
    have hi := (p.fixed_integral a K).1
    have hb := eK.fixed h ha hd hu hl hv
    rw [← hlaw] at hi hb
    have hm : Measurable (act g K) := Measurable.of_eval fun i => measurable_smear _ _
    have hmeas : Measurable (fun x => p.cost a (act g K x)) := (p.cost_cont a).measurable.comp hm
    rw [integral_map hX.aemeasurable hmeas.aestronglyMeasurable] at hb
    exact ⟨hi.comp_measurable hX,hb⟩
  have hb := hF _ e.1
  have hi (t) (ht : t ∈ Icc (0:ℝ) 1) := hF _ (e.2 t ht)
  refine of_derivative (x := fun _ t ω => act g (b.T (time a t)) (X ω))
    (d := fun _ t ω => act g (b.dT a t) (X ω)) (Z := fun t => F (b.dT a t))
    ha0 hb.1 (fun _ => p.cost_pos ha0 _) hb.2 ?_ (fun _ _ _ => p.cost_pos ha0 _)
    (fun t ht => (hi t ht).1) (fun t ht => (hi t ht).2) ?_ ?_
  · apply (p.cost_cont a).measurable.comp
    refine Measurable.of_eval fun i => ?_
    exact Finset.measurable_fun_sum _ fun j _ =>
      (measurable_const.mul ((b.d_meas a i j).2.comp measurable_fst)).mul
        (((measurable_pi_apply j).comp hX).comp measurable_snd)
  · intro ω
    exact ((p.cost_cont a).comp_continuousOn
      (act_cont (K := b.dT a) (fun i j => (b.d_cont ha i j).2) (X ω))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  · intro s hs ω
    refine ⟨by rw [time_cancel ha0],?_,act_cont (K := b.dT a)
      (fun i j => (b.d_cont ha i j).2) (X ω),fun t ht => ⟨?_,le_rfl⟩⟩
    · simp only [F,time,zero_mul,add_zero,le_refl]
    · exact act_deriv (K := fun r => b.T (time a r)) (b.deriv_t ha ht) (X ω)

end Path
end Block
end Ordered.TruePair
end
