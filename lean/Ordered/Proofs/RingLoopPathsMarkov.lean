-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsInnovation

/-! Section 22. The stationary line after a time a depends on the past
only through its slice at a. The statement is for arbitrary nonnegative
functionals of the two sides, known up to null sets. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Ordered.RingLoop.Paths
open MeridianApprox.FreeIntervals Ordered.RingModes.Noise
open OU (Rate State History)

variable (R : Rate) {a b c : ℝ}

/-- All coordinates of the line, and their restriction to an interval. -/
def whole (ω : Path) : History := fun p => OU.coord R p.1 p.2 ω
def hold (f : ℝ → ℝ) (h : History) : History := fun p => h (f p.1,p.2)

theorem whole_meas : Measurable (whole R) := Measurable.of_eval fun _ => OU.meas R _ _
theorem hold_meas (f : ℝ → ℝ) : Measurable (hold f) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- Functionals of the path before a, after a, and on [a,b]. -/
def Past (a : ℝ) (H : Path → ℝ≥0∞) : Prop :=
  ∃ Γ : History → ℝ≥0∞, Measurable Γ ∧ H =ᵐ[law] Γ ∘ hold (min a) ∘ whole R
def Future (a : ℝ) (H : Path → ℝ≥0∞) : Prop :=
  ∃ Γ : History → ℝ≥0∞, Measurable Γ ∧ H =ᵐ[law] Γ ∘ hold (max a) ∘ whole R
def Between (a b : ℝ) (H : Path → ℝ≥0∞) : Prop :=
  ∃ Γ : History → ℝ≥0∞, Measurable Γ ∧ H =ᵐ[law] Γ ∘ hold (fun t => max a (min b t)) ∘ whole R

variable {R} {G H : Path → ℝ≥0∞}

theorem Past.aemeas (h : Past R a H) : AEMeasurable H law := by
  obtain ⟨Γ,hΓ,he⟩ := h
  exact ⟨_,hΓ.comp ((hold_meas _).comp (whole_meas R)),he⟩
theorem Future.aemeas (h : Future R a H) : AEMeasurable H law := by
  obtain ⟨Γ,hΓ,he⟩ := h
  exact ⟨_,hΓ.comp ((hold_meas _).comp (whole_meas R)),he⟩
theorem Between.aemeas (h : Between R a b H) : AEMeasurable H law := by
  obtain ⟨Γ,hΓ,he⟩ := h
  exact ⟨_,hΓ.comp ((hold_meas _).comp (whole_meas R)),he⟩

theorem Past.mul (h : Past R a G) (k : Past R a H) : Past R a (G * H) := by
  obtain ⟨Γ,hΓ,he⟩ := h
  obtain ⟨Δ,hΔ,hd⟩ := k
  exact ⟨Γ * Δ,hΓ.mul hΔ,he.mul hd⟩
theorem Future.mul (h : Future R a G) (k : Future R a H) : Future R a (G * H) := by
  obtain ⟨Γ,hΓ,he⟩ := h
  obtain ⟨Δ,hΔ,hd⟩ := k
  exact ⟨Γ * Δ,hΓ.mul hΔ,he.mul hd⟩
theorem Between.mul (h : Between R a b G) (k : Between R a b H) : Between R a b (G * H) := by
  obtain ⟨Γ,hΓ,he⟩ := h
  obtain ⟨Δ,hΔ,hd⟩ := k
  exact ⟨Γ * Δ,hΓ.mul hΔ,he.mul hd⟩

theorem Between.past (h : Between R a b H) (ha : a ≤ b) (hc : b ≤ c) : Past R c H := by
  obtain ⟨Γ,hΓ,he⟩ := h
  refine ⟨Γ ∘ hold (fun t => max a (min b t)),hΓ.comp (hold_meas _),he.trans ?_⟩
  refine ae_of_all _ fun ω => congrArg Γ (funext fun p => ?_)
  change whole R ω (max a (min b p.1),p.2) = whole R ω (min c (max a (min b p.1)),p.2)
  rw [min_eq_right ((max_le ha (min_le_left _ _)).trans hc)]

theorem Between.future (h : Between R a b H) (hc : c ≤ a) : Future R c H := by
  obtain ⟨Γ,hΓ,he⟩ := h
  refine ⟨Γ ∘ hold (fun t => max a (min b t)),hΓ.comp (hold_meas _),he.trans ?_⟩
  refine ae_of_all _ fun ω => congrArg Γ (funext fun p => ?_)
  change whole R ω (max a (min b p.1),p.2) = whole R ω (max c (max a (min b p.1)),p.2)
  rw [max_eq_right (hc.trans (le_max_left _ _))]

theorem Past.mono (h : Past R a H) (hc : a ≤ c) : Past R c H := by
  obtain ⟨Γ,hΓ,he⟩ := h
  refine ⟨Γ ∘ hold (min a),hΓ.comp (hold_meas _),he.trans ?_⟩
  refine ae_of_all _ fun ω => congrArg Γ (funext fun p => ?_)
  change whole R ω (min a p.1,p.2) = whole R ω (min c (min a p.1),p.2)
  rw [min_eq_right ((min_le_left _ _).trans hc)]

theorem Future.mono (h : Future R a H) (hc : c ≤ a) : Future R c H := by
  obtain ⟨Γ,hΓ,he⟩ := h
  refine ⟨Γ ∘ hold (max a),hΓ.comp (hold_meas _),he.trans ?_⟩
  refine ae_of_all _ fun ω => congrArg Γ (funext fun p => ?_)
  change whole R ω (max a p.1,p.2) = whole R ω (max c (max a p.1),p.2)
  rw [max_eq_right (hc.trans (le_max_left _ _))]

/-- One slice belongs to every interval that contains it. -/
theorem Between.slice (ha : a ≤ c) (hb : c ≤ b) {f : State → ℝ≥0∞} (hf : Measurable f) :
    Between R a b (f ∘ OU.x R c) := by
  refine ⟨fun h => f fun i => h (c,i),hf.comp (Measurable.of_eval fun _ =>
    measurable_pi_apply _),ae_of_all _ fun ω => ?_⟩
  change f _ = f fun i => whole R ω (max a (min b c),i)
  rw [min_eq_right hb,max_eq_right ha]
  rfl

/-- Noise accumulated after a, before standardization. -/
def later (R : Rate) (a : ℝ) (p : ℝ × ℕ) : Path → ℝ :=
  OU.coord R (max a p.1) p.2 - OU.decay R (max a p.1-a) p.2 • OU.coord R a p.2

theorem later_meas (p : ℝ × ℕ) : Measurable (later R a p) :=
  (OU.meas R _ _).sub ((OU.meas R _ _).const_smul _)

theorem later_joint (R : Rate) (a : ℝ) :
    IsGaussianProcess (Sum.elim (fun p : ℝ × ℕ => OU.coord R (min a p.1) p.2) (later R a)) law := by
  classical
  apply (OU.gaussian R).of_isGaussianProcess
  rintro (p|⟨b,i⟩)
  · exact ⟨{(min a p.1,p.2)},.proj ⟨(min a p.1,p.2),by simp⟩,fun _ => rfl⟩
  let I : Finset (ℝ × ℕ) := {(a,i),(max a b,i)}
  let L (t : ℝ) (ht : (t,i) ∈ I) : (I → ℝ) →L[ℝ] ℝ := .proj ⟨(t,i),ht⟩
  exact ⟨I,L (max a b) (by simp [I]) - OU.decay R (max a b-a) i • L a (by simp [I]),fun _ => rfl⟩

theorem later_orthogonal {s : ℝ} (hs : s ≤ a) (i : ℕ) (p : ℝ × ℕ) :
    covariance (OU.coord R s i) (later R a p) law = 0 := by
  obtain ⟨b,j⟩ := p
  have hb : a ≤ max a b := le_max_left _ _
  rw [later,covariance_sub_right (OU.coord_mem R _ _) (OU.coord_mem R _ _)
    ((OU.coord_mem R _ _).const_smul _),covariance_smul_right,OU.cov,OU.cov]
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    rw [abs_of_nonneg (sub_nonneg.mpr (hs.trans hb)),abs_of_nonneg (sub_nonneg.mpr hs),
      OU.decay,← Real.exp_add,sub_eq_zero]
    congr 1
    ring
  · simp [h]

theorem later_independent (R : Rate) (a : ℝ) :
    IndepFun (OU.history R a) (fun ω p => later R a p ω) law :=
  (later_joint R a).indepFun_of_covariance_eq_zero
    (fun _ => (OU.meas _ _ _).aemeasurable) (fun p => (later_meas p).aemeasurable)
    (fun q p => later_orthogonal (min_le_left _ _) q.2 p)

/-- Rebuild the path after a from its slice at a and the later noise. -/
def rebuild (R : Rate) (a : ℝ) (q : State × History) : History := fun p =>
  OU.decay R (max a p.1-a) p.2 * q.1 p.2 + q.2 p

theorem rebuild_meas : Measurable (rebuild R a) := Measurable.of_eval fun p =>
  (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst)).add
    ((measurable_pi_apply p).comp measurable_snd)

theorem rebuild_eq (ω : Path) :
    rebuild R a (OU.x R a ω,fun p => later R a p ω) = hold (max a) (whole R ω) := by
  funext p
  change OU.decay R _ _ * OU.coord R a p.2 ω + (OU.coord R (max a p.1) p.2 ω -
    OU.decay R _ _ * OU.coord R a p.2 ω) = OU.coord R (max a p.1) p.2 ω
  ring

/-- Markov property at time a for all nonnegative functionals. -/
theorem Future.markov (h : Future R a H) :
    ∃ Θ : State → ℝ≥0∞, Measurable Θ ∧ ∀ G, Past R a G →
      (∫⁻ ω, G ω * H ω ∂law) = ∫⁻ ω, G ω * Θ (OU.x R a ω) ∂law := by
  obtain ⟨Γ,hΓ,he⟩ := h
  let N := fun ω p => later R a p ω
  have hN : Measurable N := Measurable.of_eval fun p => later_meas p
  let Q := law.map N
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).mpr inferInstance
  let Θ := fun x => ∫⁻ n, Γ (rebuild R a (x,n)) ∂Q
  have hΘ : Measurable Θ := (hΓ.comp rebuild_meas).lintegral_prod_right'
  refine ⟨Θ,hΘ,?_⟩
  rintro G ⟨Δ,hΔ,hd⟩
  let D := fun ω => OU.history R a ω
  have hD : Measurable D := OU.history_meas R a
  let F := fun q : History × History => Δ q.1 * Γ (rebuild R a (OU.current a q.1,q.2))
  have hF : Measurable F := (hΔ.comp measurable_fst).mul (hΓ.comp (rebuild_meas.comp
    (((OU.current_meas a).comp measurable_fst).prodMk measurable_snd)))
  have hc (ω : Path) : OU.current a (D ω) = OU.x R a ω := congrFun (OU.current_history R a) ω
  have hi := (later_independent R a).map_prod_eq_prod_map_map hD.aemeasurable hN.aemeasurable
  have h₁ : (∫⁻ ω, G ω * H ω ∂law) = ∫⁻ ω, F (D ω,N ω) ∂law := by
    apply lintegral_congr_ae
    filter_upwards [he,hd] with ω hω hg
    rw [hω,hg]
    change Δ (hold (min a) (whole R ω)) * Γ (hold (max a) (whole R ω)) =
      Δ (D ω) * Γ (rebuild R a (OU.current a (D ω),N ω))
    rw [hc,rebuild_eq]
    rfl
  have h₂ : (∫⁻ ω, F (D ω,N ω) ∂law) = ∫⁻ q, F q ∂(law.map D).prod Q := by
    rw [← hi,lintegral_map hF (hD.prodMk hN)]
  have hK : Measurable (fun x => Δ x * Θ (OU.current a x)) := hΔ.mul (hΘ.comp (OU.current_meas a))
  rw [h₁,h₂,lintegral_prod _ hF.aemeasurable]
  have h₃ (x : History) : (∫⁻ n, F (x,n) ∂Q) = Δ x * Θ (OU.current a x) := by
    have hm : Measurable (fun n : History => Γ (rebuild R a (OU.current a x,n))) :=
      hΓ.comp (rebuild_meas.comp (measurable_const.prodMk measurable_id))
    exact lintegral_const_mul (Δ x) hm
  simp_rw [h₃]
  rw [lintegral_map hK hD]
  apply lintegral_congr_ae
  filter_upwards [hd] with ω hg
  rw [hc,hg]
  rfl

end Ordered.RingLoop.Paths
end
