-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopPathsTurn

/-! Section 23. The two weighted paths on a retained interval: endpoint
law, and rotation of the first path when its weight is invariant. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace Ordered.RingLoop.Paths
open MeridianApprox.FreeIntervals RingModes RingModes.Noise SlabTransfer Angular
open OU (Rate State History)

theorem map_density {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (M : Measure α)
    {φ : α → β} (hφ : Measurable φ) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (M.withDensity (g ∘ φ)).map φ = (M.map φ).withDensity g := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hφ hs,withDensity_apply _ (hφ hs),withDensity_apply _ hs,
    setLIntegral_map hs hg hφ]
  rfl

theorem state_eq {α : Type} [MeasurableSpace α] {f g : α → State} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {y | f y = g y} := by
  have h : {y | f y = g y} = ⋂ i, {y | f y i = g y i} := by
    ext y
    simp [funext_iff]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    ((measurable_pi_apply i).comp hf) ((measurable_pi_apply i).comp hg)

variable {n : ℕ} {R b : ℝ} {P : Model n R b} (W : Weights P) {s e t : ℝ}

theorem clamp_left (h : s ≤ e) : clamp s e s = s := max_eq_left (min_le_right _ _)
theorem clamp_right (h : s ≤ e) : clamp s e e = e := by rw [clamp,min_self,max_eq_right h]
theorem clamp_inside (h : t ∈ Icc s e) : clamp s e t = t := by
  rw [clamp,min_eq_right h.2,max_eq_right h.1]

/-- Rational readings of a path on [s,e]. -/
def rational (s e : ℝ) (h : History) : Skeleton := fun p => h (clamp s e p.1,p.2)

theorem rational_meas (s e : ℝ) : Measurable (rational s e) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem rational_whole (s e : ℝ) (ω : Path) :
    rational s e (whole (rate P) ω) = lineRead P s e ω := rfl

theorem whole_slice (R : Rate) (t : ℝ) :
    MeasurePreserving (fun h : History => fun i => h (t,i)) (law.map (whole R)) OU.μ := by
  have hm : Measurable (fun h : History => fun i => h (t,i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  refine ⟨hm,?_⟩
  rw [Measure.map_map hm (whole_meas R)]
  exact (OU.stationary R t).map_eq

namespace Weights

theorem piece_ac (s e : ℝ) : W.piece s e ≪ law.map (lineRead P s e) :=
  (withDensity_absolutelyContinuous _ _).map (lineRead_measurable P s e)

theorem piece_ends (h : s < e) :
    (W.piece s e).map (fun y => (value y s,value y e)) =
      (OU.μ.prod OU.μ).withDensity (fun p => ENNReal.ofReal (W.k s e p)) := by
  have hm : Measurable (fun y : Skeleton => (value y s,value y e)) :=
    (value_at s).prodMk (value_at e)
  rw [← W.joint s e h,piece,Measure.map_map hm (lineRead_measurable P s e)]
  apply Measure.map_congr
  have hac : law.withDensity (W.N s e) ≪ law := withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le (line_value P h.le s),hac.ae_le (line_value P h.le e)] with ω h₁ h₂
  simp only [Function.comp_apply,h₁,h₂,clamp_left h.le,clamp_right h.le]

theorem twin_joint (h : s < e) :
    (W.double s e).map (fun y => (readAt s y,readAt e y)) =
      SlabTransfer.density ((OU.μ.prod OU.μ).prod (OU.μ.prod OU.μ))
        (twin (W.k s e) (W.k s e)) := by
  have := W.piece_finite h
  let p := fun y : Skeleton => (value y s,value y e)
  have hp : Measurable p := (value_at s).prodMk (value_at e)
  let κ := fun q : State × State => ENNReal.ofReal (W.k s e q)
  have hκ : Measurable κ := (W.kernel s e).ennreal_ofReal
  have hfin : IsFiniteMeasure ((OU.μ.prod OU.μ).withDensity κ) := by
    rw [← W.piece_ends h]
    infer_instance
  have hT := (twin_meas (W.kernel s e) (W.kernel s e)).ennreal_ofReal
  change (W.double s e).map (middle ∘ Prod.map p p) = _
  rw [← Measure.map_map middle_meas (hp.prodMap hp),double,← Measure.map_prod_map _ _ hp hp,
    W.piece_ends h,prod_withDensity hκ hκ]
  have he : (fun z : (State × State) × (State × State) => κ z.1 * κ z.2) =
      (fun q => ENNReal.ofReal (twin (W.k s e) (W.k s e) q)) ∘ middle := by
    funext z
    exact (ENNReal.ofReal_mul (W.nonneg s e _)).symm
  rw [he,map_density _ middle_meas hT,(middle_mp OU.μ OU.μ OU.μ OU.μ).map_eq]
  rfl

def endpoints (h : s < e) :
    EndpointLaw (W.double s e) (OU.μ.prod OU.μ) (OU.μ.prod OU.μ) (twin (W.k s e) (W.k s e)) :=
  ⟨readAt s,readAt e,readAt_meas s,readAt_meas e,W.twin_joint h⟩

theorem piece_nonzero (hp : ∀ ω, W.N s e ω ≠ 0) : W.piece s e ≠ 0 := by
  intro h
  have he := W.piece_lintegral s e (Φ := fun _ => 1) measurable_const
  rw [h,lintegral_zero_measure] at he
  have hz := (lintegral_eq_zero_iff ((W.meas s e).mul_const 1)).mp he.symm
  obtain ⟨ω,hω⟩ := hz.exists
  exact hp ω (by simpa using hω)

theorem double_nonzero (h : s < e) (hp : ∀ ω, W.N s e ω ≠ 0) : W.double s e ≠ 0 := by
  have := W.piece_finite h
  intro hz
  have hu := congrArg (fun m : Measure Two => m (univ ×ˢ univ)) hz
  dsimp only [double] at hu
  rw [Measure.prod_prod] at hu
  exact W.piece_nonzero hp (Measure.measure_univ_eq_zero.mp (mul_self_eq_zero.mp hu))

section Rotate
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NeZero (Module.finrank ℂ E)]

/-- Every weight is an invariant functional of the path. -/
def Spun : Prop := ∀ s e, s < e → ∃ Γ : History → ℝ≥0∞, Measurable Γ ∧
  W.N s e =ᵐ[law] Γ ∘ whole (rate P) ∧
    ∀ θ, Γ ∘ turnAll E θ =ᵐ[law.map (whole (rate P))] Γ

variable {W E} (hR : ∀ i, (rate P).ω (OU.mate E i) = (rate P).ω i)
include hR

theorem piece_turn (hW : W.Spun E) (h : s < e) (θ : Angle) :
    MeasurePreserving (turnAll E θ) (W.piece s e) (W.piece s e) := by
  obtain ⟨Γ,hΓ,he,hi⟩ := hW s e h
  have ht := turnAll_at E (I := ℚ) θ
  refine ⟨ht,Measure.ext_of_lintegral _ fun Φ hΦ => ?_⟩
  have hq := rational_meas s e
  have hf (Ψ : Skeleton → ℝ≥0∞) (hΨ : Measurable Ψ) : (∫⁻ y, Ψ y ∂W.piece s e) =
      ∫⁻ h, Γ h * Ψ (rational s e h) ∂law.map (whole (rate P)) := by
    have hj : Measurable (fun h : History => Γ h * Ψ (rational s e h)) := hΓ.mul (hΨ.comp hq)
    rw [W.piece_lintegral s e hΨ,lintegral_map hj (whole_meas _)]
    apply lintegral_congr_ae
    filter_upwards [he] with ω hω
    rw [hω]
    rfl
  have hj : Measurable (fun h : History => Γ h * Φ (rational s e h)) := hΓ.mul (hΦ.comp hq)
  rw [lintegral_map hΦ ht,hf (fun y => Φ (turnAll E θ y)) (hΦ.comp ht),hf Φ hΦ]
  refine Eq.trans ?_ ((line_turn E (rate P) hR θ).lintegral_comp hj)
  apply lintegral_congr_ae
  filter_upwards [hi θ] with h hh
  simp only [Function.comp_apply] at hh
  rw [hh]
  rfl

omit hR in
theorem value_full (h : s ≤ e) (t : ℝ) : ∀ᵐ x ∂law.map (whole (rate P)),
    value (rational s e x) t = fun i => x (clamp s e t,i) := by
  have hm : MeasurableSet {x : History | value (rational s e x) t = fun i => x (clamp s e t,i)} :=
    state_eq ((value_at t).comp (rational_meas s e))
      (Measurable.of_eval fun _ => measurable_pi_apply _)
  exact (ae_map_iff (whole_meas _).aemeasurable hm).mpr (line_value P h t)

theorem value_turn (h : s ≤ e) (t : ℝ) (θ : Angle) : ∀ᵐ y ∂W.piece s e,
    value (turnAll E θ y) t = turn E θ (value y t) := by
  have hm : MeasurableSet {y : Skeleton | value (turnAll E θ y) t = turn E θ (value y t)} :=
    state_eq ((value_at t).comp (turnAll_at E θ)) ((turn_at E θ).comp (value_at t))
  apply (W.piece_ac s e).ae_le
  have hw : law.map (lineRead P s e) = (law.map (whole (rate P))).map (rational s e) :=
    (Measure.map_map (rational_meas s e) (whole_meas _)).symm
  rw [hw]
  refine (ae_map_iff (rational_meas s e).aemeasurable hm).mpr ?_
  filter_upwards [value_full (P := P) h t,
    (line_turn E (rate P) hR θ).quasiMeasurePreserving.ae (value_full (P := P) h t)] with x h₁ h₂
  change value (turnAll E θ (rational s e x)) t = turn E θ (value (rational s e x) t)
  rw [h₁]
  exact h₂

/-- Rotation of the first path. -/
def actFirst (θ : Angle) (y : Two) : Two := (turnAll E θ y.1,y.2)

omit hR in
theorem actFirst_meas : Measurable (Function.uncurry (actFirst (E := E))) :=
  ((turnAll_meas E).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd

def symmetry (hW : W.Spun E) (h : s < e) :
    Symmetry (W.endpoints h) (spin E (rate P)) (spin E (rate P)) :=
  have := W.piece_finite h
  have hs (t : ℝ) (θ : Angle) : readAt t ∘ actFirst (E := E) θ =ᵐ[W.double s e]
      (spin E (rate P)).U θ ∘ readAt t := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (value_turn (W := W) hR h.le t θ)]
      with y hy
    exact Prod.ext hy rfl
  { act := actFirst (E := E)
    preserves := fun θ => (piece_turn hR hW h θ).prod (.id (W.piece s e))
    zero := by funext y; simp [actFirst,turnAll_zero]
    add := fun θ φ => by funext y; simp [actFirst,turnAll_add]
    left := hs s
    right := hs e }

end Rotate
end Weights

end Ordered.RingLoop.Paths
end
