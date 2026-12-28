-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowAssembly
public import Ordered.Proofs.ProfileBuiltWeight
public import Ordered.Proofs.ProfileBuiltSlices
public import Ordered.Proofs.ProfileBuiltRough
public import Ordered.Proofs.ProfileBuiltPoly
public import Ordered.Proofs.ProfileBuiltCoefMain
public import Ordered.Proofs.ProfileBuiltBackMain
public import Ordered.Proofs.ProfileBuiltFlow
public import Ordered.Proofs.ProfileBuiltSpins

/-! The estimates of Section 20: windows, weight and pair
bounds on the ring graph, then five estimates for one finite graph with
constants independent of the graph. Together they give the collar bound. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

section OneGraph

/-- The drift. The interacting path of one graph, with all identities at fixed graph. -/
theorem exists_flow (T₀ : ScaleEvolution.Calculus) {k : ℕ} (G : Collars.Grid (Fin k))
    {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {κ β a v : Fin k → ℝ} {A₀ M A c : ℝ}
    (hs : Setting G L T κ β a v A₀ M A c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), Nonempty (Flow G hs.heat κ β Ω P) := by
  exact FlowSite.flow_exists T₀ hs

/-- Moments and increments of the path, of the Gaussian path and of the segment between them. -/
theorem rough_path (c : ℝ) : ∃ c' : ℕ → ℝ, ∀ {k : ℕ} (G : Collars.Grid (Fin k))
    {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {κ β a v : Fin k → ℝ} {A₀ M A : ℝ}
    (hs : Setting G L T κ β a v A₀ M A c) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (F : Flow G hs.heat κ β Ω P), ∀ t ≥ 1,
      (∀ u ∈ Icc (0:ℝ) 1, Rough G T v P M t c' (fun x i => F.Y t x i + u*(F.X t x i - F.Y t x i))) ∧
      ∀ (q : ℕ) i, Integrable (fun x => |∑ j, G.w j * square G T t i j * F.g t x j|^q) P ∧
        (∫ x, |∑ j, G.w j * square G T t i j * F.g t x j|^q ∂P) ≤ c' q * t^(-3*(q:ℝ)/4) := by
  exact ⟨RoughPath.roughConst c,fun _ _ _ _ _ _ _ _ _ _ hs _ _ _ F _ ht => RoughPath.main hs F ht⟩

/-- The two polynomial terms, at any random input with the moment bounds of the path. -/
theorem poly_bounds (c : ℝ) (c' : ℕ → ℝ) : ∃ d : ℝ, ∀ {k : ℕ} (G : Collars.Grid (Fin k))
    {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {κ β a v : Fin k → ℝ} {A₀ M A : ℝ}
    (hs : Setting G L T κ β a v A₀ M A c) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω},
    IsProbabilityMeasure P → ∀ t ≥ 1, ∀ x : Ω → Fin k → ℝ, Rough G T v P M t c' x →
      PolyBounds G a v P M t d (scaled G T κ β hs.heat.symm t) (square G T t) x := by
  exact Poly.bounds c c'

/-- The backward inequality: the drift of the gradient in five parts with their bounds. -/
theorem exists_backward (c : ℝ) (c' : ℕ → ℝ) (d : ℝ) : ∃ D : ℝ, ∀ D' ≥ D,
    ∀ {k : ℕ} (G : Collars.Grid (Fin k))
    {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {κ β a v : Fin k → ℝ} {A₀ M A : ℝ}
    (hs : Setting G L T κ β a v A₀ M A c) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (F : Flow G hs.heat κ β Ω P),
    (∀ t ≥ 1, (∀ u ∈ Icc (0:ℝ) 1,
        Rough G T v P M t c' (fun x i => F.Y t x i + u*(F.X t x i - F.Y t x i)) ∧
        PolyBounds G a v P M t d (scaled G T κ β hs.heat.symm t) (square G T t)
          (fun x i => F.Y t x i + u*(F.X t x i - F.Y t x i))) ∧
      ∀ (q : ℕ) i, Integrable (fun x => |∑ j, G.w j * square G T t i j * F.g t x j|^q) P ∧
        (∫ x, |∑ j, G.w j * square G T t i j * F.g t x j|^q ∂P) ≤ c' q * t^(-3*(q:ℝ)/4)) →
    ∃ B : Backward (Lp ℝ 2 (local' G v P M)) D', Reads F a v M B := by
  exact backward_exists c c' d

/-- The differentiated pressure: the test algebra and the coefficient identities. -/
theorem exists_coefficients {k : ℕ} (G : Collars.Grid (Fin k)) (K l β v : Fin k → ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0:ℝ) 1) {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {A₀ M A c : ℝ}
    (hs : Setting G L T (Collars.Grid.interpolate K l u) β (K-l) v A₀ M A c)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (F : Flow G hs.heat (Collars.Grid.interpolate K l u) β Ω P) {d : ℝ}
    (B : Backward (Lp ℝ 2 (local' G v P M)) d) (hB : Reads F (K-l) v M B) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℝ R),
      Nonempty (G.Coefficients K l β B.path R M u) := by
  exact Coef.coefficients hs F B hB

end OneGraph

section Ring
variable {lam mu b : ℝ}

/-- Heat windows on the ring graph, with the energy, translation and strip estimates. -/
theorem ring_windows (hl : 0 < lam) (mu : ℝ) (hb : 0 < b) : ∃ d₀ : ℝ,
    ∀ (B : Budget), withConstants B = B → ∀ (R : ℝ) (K : Kernel R B), 8 ≤ R → ∀ (n : ℕ) (hn : 2 ≤ n),
      ∃ lower : ℕ, ∀ j ≥ lower, ∀ x ∈ Icc (1:ℝ) 5, let Q := graph K hn hl mu j
        ∃ W : Q.G.Windows d₀, W.Inputs (collect Q.F) (Q.k fun _ => x) (Q.b fun _ => x)
          (Q.k ((ramp R hb).patch x)) (Q.b ((ramp R hb).patch x)) (area R) := by
  exact SlicesFinal.exists_ring_windows hl mu hb

/-- Localization. The weight decays exponentially in time away from the strips. -/
theorem ring_weight (hl : 0 < lam) (mu : ℝ) (hb : 0 < b) : ∃ c : ℝ,
    ∀ (B : Budget), withConstants B = B → ∀ (R : ℝ) (K : Kernel R B), 8 ≤ R → ∀ (n : ℕ) (hn : 2 ≤ n),
      ∃ lower : ℕ, ∀ j ≥ lower, let Q := graph K hn hl mu j
        ∃ (L : Fin Q.n → Fin Q.n → ℝ) (T : ℝ → Fin Q.n → Fin Q.n → ℝ) (A₀ : ℝ),
          MarkovHeatSemigroup Q.G.w L T A₀ ∧ A₀ ≤ c ∧ (∀ i l, Q.G.C i l = freeResolvent T 1 i l) ∧
          Free Q.G (conductance Q.G L) ∧ Scale.WickRule Q.G.μ Q.G.C (fun i x => x i) ∧
          ∀ x ∈ Icc (1:ℝ) 5, ∃ (v : Fin Q.n → ℝ) (M : ℝ),
            Weight Q.G L (Q.k (fun _ => x) - Q.k ((ramp R hb).patch x)) v M (area R) c := by
  exact exists_ring_weight hl mu hb

/-- The interacting two-point function, uniformly in the volume, for all couplings on the segment. -/
theorem ring_spins (hl : 0 < lam) (mu : ℝ) (hb : 0 < b) : ∃ c : ℝ,
    ∀ (B : Budget), withConstants B = B → ∀ (R : ℝ) (K : Kernel R B), 8 ≤ R → ∀ (n : ℕ) (hn : 2 ≤ n),
      ∃ lower : ℕ, ∀ j ≥ lower, ∀ x ∈ Icc (1:ℝ) 5, let Q := graph K hn hl mu j
        let e := Q.k fun _ => x
        let l := Q.k ((ramp R hb).patch x)
        let β := Q.G.residual (collect Q.F) l (Q.b ((ramp R hb).patch x))
        (∀ i, |Q.G.spin e (Q.G.residual (collect Q.F) e (Q.b fun _ => x)) i - Q.G.C i i| ≤ c) ∧
        (∀ i, |β i| ≤ c) ∧
        ∀ u ∈ Icc (0:ℝ) 1, ∀ i s, |pairMean Q.G (Collars.Grid.interpolate e l u) β i s - Q.G.C i s| ≤ c := by
  obtain ⟨c,h⟩ := spins_ring hl mu hb
  exact ⟨c,fun B hB R K hR n hn => ⟨0,fun j _ x hx => h B hB R K hR n hn j x hx⟩⟩

end Ring

end Ordered.Profile.Built
end
