-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionEnergy

/-! Finite-time Itô and convergence of the stochastic integral are the
stochastic inputs. The infinite-time action identity is proved here. -/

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

variable {free : Measure Ω} {X : Paths E Ω q} {M : Modes E I}

/-- Standard Itô formula for any C² time-space test on this diffusion,
with convergence of a continuous local martingale on finite bracket. -/
structure Ito (g : Girsanov M X free) : Prop where
  formula : ∀ F : ℝ → E → ℝ,
    ContDiffOn ℝ 2 (fun p : ℝ × E => F p.1 p.2) (Ici q ×ˢ univ) →
    ∀ u : Control E I q, (∀ x t, q ≤ t → ∀ i,
      u.value X x t i = M.r t i * D (M.b i) (F t) (X.X t x)) →
    ∀ᵐ x ∂free, ∃ m : ℝ → ℝ,
      (∀ t ≥ q, F t (X.X t x) = F q (X.X q x) + m t +
        ∫ s in Ioc q t, (deriv (fun r => F r (X.X s x)) s +
          (∑ i, M.r s i ^ 2 * D (M.b i) (D (M.b i) (F s)) (X.X s x)) / 2)) ∧
      (IntegrableOn (fun t => ‖u.value X x t‖ ^ 2) (Ioi q) →
        Tendsto m atTop (𝓝 (g.last (u.value X) x)))

def Modes.uncut (M : Modes E I) {f : Params E I → ℝ} (hf : Test f) (hq : 0 < q) :
    Control E I q where
  a := M.G f
  gate _ _ := -1
  ca := M.G_cont hf hq
  cg := continuousOn_const

omit [BorelSpace E] [FiniteDimensional ℝ E] in
lemma Modes.uncut_value {f : Params E I → ℝ} (hf : Test f) (hq : 0 < q)
    (x : Ω) {t : ℝ} (ht : q ≤ t) :
    (M.uncut hf hq).value X x t = M.G f t (X.X t x) :=
  (M.uncut hf hq).value_eq X ht fun _ _ => neg_one_lt_zero

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
  {g : Girsanov M X free} {Φ : Ω → E}

omit [BorelSpace E] in
theorem Ito.endpoint (h : Ito g) (A : Action E) (hz : Standard μ) (hq : 0 < q)
    (hend : ∀ᵐ x ∂free, Tendsto (fun t => X.X t x) atTop (𝓝 (Φ x))) :
    ∀ᵐ x ∂free, IntegrableOn (fun t => M.L (A.V M μ) t (X.X t x)) (Ioi q) ∧
      IntegrableOn (fun t => ‖M.G (A.V M μ) t (X.X t x)‖ ^ 2) (Ioi q) ∧
      A.U (Φ x) + A.W (Φ x) =
        M.atScale (A.V M μ) q (X.X q x) +
        g.last ((M.uncut (A.testV M hz) hq).value X) x +
        ∫ t in Ioi q, M.L (A.V M μ) t (X.X t x) := by
  have hv := A.testV M hz
  let u := M.uncut hv hq
  have hi := h.formula (M.atScale (A.V M μ)) (M.scale_smooth hv hq) u
    (fun x t ht i => by
      rw [show u.value X x t = _ from Modes.uncut_value hv hq x ht,M.spatial hv]
      rfl)
  filter_upwards [hend,hi] with x hx hix
  obtain ⟨m,hm,hl⟩ := hix
  have hL := M.action_int hz A (X.cont x) hx hq
  have hG := M.bracket hv (X.cont x) hx hq
  have hu : IntegrableOn (fun t => ‖u.value X x t‖ ^ 2) (Ioi q) :=
    hG.congr_fun (fun _ ht => by rw [show u.value X x _ = _ from
      Modes.uncut_value hv hq x ht.le]) measurableSet_Ioi
  refine ⟨hL,hG, tendsto_nhds_unique (A.terminal M hz hx) ?_⟩
  apply (((tendsto_const_nhds.add (hl hu)).add
    (intervalIntegral_tendsto_integral_Ioi q hL tendsto_id)).congr')
  filter_upwards [eventually_ge_atTop q] with t ht
  simp only [id_eq, hm t ht, intervalIntegral.integral_of_le ht]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  exact M.generator hv (hq.trans hs.1).le _

end Ordered.ScaleEvolution
end
