-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowBackward

/-! The structure `Flow` for one finite graph, assembled from its fields. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Profile.Built.FlowSite
open ScaleEvolution Thermal FlowPath Collars

variable {k : ℕ} {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}

/-- All fields on the observation space of one Wiener sample per mode. -/
def flow {A₀ : ℝ} (hT : MarkovHeatSemigroup G.w L T A₀) (hf : Free G (conductance G L))
    (hC : ∀ i j, G.C i j = freeResolvent T 1 i j) (F : FlowModes.Frame G.w L T)
    {κ β : Fin k → ℝ} (hκ : ∀ i, 0 < κ i) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (B : Input F.M μ) (h0 : ∀ x, B.W 0 x = 0) :
    Flow G hT κ β Ω (inter F κ β B) where
  prob := probability (well_valid G κ β hκ F.M)
  past t := past B (t-1)
  le t := past_le B _
  mono _ _ h := past_mono B (sub_le_sub_right h 1)
  Φ := B.Φ
  X := pathX F B
  Y := pathY F κ β B
  g := pathg F κ β B
  measurable := F.M.synth.continuous.measurable.comp B.my
  joint := joint_paths κ β hκ
  adapted _ ht i := adapted_paths κ β hκ ht i
  gibbs f hf' := path_gibbs κ β hκ (terminal_law hT.hL hf F B) f hf'
  moments q i := by
    obtain ⟨m,hm⟩ := path_moments (B := B) κ β hκ h0 q i
    exact ⟨m,fun t ht => ⟨⟨(hm t).1.1,((hm t).2.2.2 ht).1,(hm t).1.2⟩,(hm t).2.1,
      ((hm t).2.2.2 ht).2,(hm t).2.2.1⟩⟩
  begins x := path_begins (B := B) κ β h0 x
  observe _ ht := by
    obtain ⟨N,h₁,h₂,h₃,h₄⟩ := path_observe (B := B) κ β hκ ht
    exact ⟨N,h₁,h₂,h₃,ae_of_all _ fun x => h₄ x⟩
  gaussian _ ht b := path_gaussian κ β hκ h0 hC ht b
  continuous t _ i := by
    obtain ⟨h₁,h₂⟩ := path_continuous (B := B) κ β hκ h0 t i
    exact ⟨h₁.mono_left nhdsWithin_le_nhds,h₂.mono_left nhdsWithin_le_nhds,fun _ => ⟨h₁,h₂⟩⟩
  gradient _ ht i := path_gradient κ β hκ ht i
  field _ ht i := path_field κ β hκ ht i
  drift := ae_of_all _ fun x _ ht i => path_drift κ β hκ ht x i
  ito f _ ht := path_ito κ β hκ f ht
  limit f := path_limit κ β hκ f
  backward _ ht i := path_backward κ β hκ hT.symm ht i

theorem flow_exists (T₀ : ScaleEvolution.Calculus) {κ β a v : Fin k → ℝ} {A₀ M A c : ℝ}
    (hs : Setting G L T κ β a v A₀ M A c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), Nonempty (Flow G hs.heat κ β Ω P) := by
  obtain ⟨F⟩ : Nonempty (FlowModes.Frame G.w L T) :=
    FlowModes.exists_frame (A₀ := A₀) (by convert hs.heat)
  have hc : 0 < c := hs.heat.hA₀.trans_le hs.heat_le
  have hκ (i) : 0 < κ i := (inv_pos.mpr hc).trans_le (hs.quartic i).1
  let B := Wiener.input T₀.brownian F.M
  have h0 (x : Fin k → Wiener.Sample) : B.W 0 x = 0 := by
    funext i
    change Wiener.noise 0 (x i) = 0
    simp [Wiener.noise]
  exact ⟨_,inferInstance,_,⟨flow hs.heat hs.law hs.free F hκ B h0⟩⟩

end Ordered.Profile.Built.FlowSite
end
