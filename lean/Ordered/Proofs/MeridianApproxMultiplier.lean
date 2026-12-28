-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxSmoothing
public import Ordered.Proofs.MeridianApproxClosure

/-! Section 22. Hölder multiplication and reflected insertions. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
abbrev Op (μ : Measure Ω) := H μ →L[ℂ] H μ

/-- The pair of exponents can be chosen independently for each positive gap.
The factor F lies in L^(2q), so the full insertion lies in L^q. -/
structure Gain (A : Op μ) where
  p : ℝ≥0∞
  gt : 2 < p
  finite : p ≠ ∞
  smoothing : letI : Fact (1 ≤ p) := ⟨one_le_two.trans gt.le⟩
              Smoothing A p

namespace Gain
variable {A : Op μ} (D : Gain A)

instance pFact : Fact (1 ≤ D.p) := ⟨one_le_two.trans D.gt.le⟩

def q := ((2:ℝ≥0∞)⁻¹ - D.p⁻¹)⁻¹

theorem finite_q : D.q ≠ ∞ :=
  ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (ENNReal.inv_lt_inv.mpr D.gt)).ne'

instance holder : ENNReal.HolderTriple D.q D.p 2 where
  inv_add_inv_eq_inv := by
    rw [q,inv_inv,tsub_add_cancel_of_le (ENNReal.inv_le_inv.mpr D.gt.le)]

instance qFact : Fact (1 ≤ D.q) := ⟨one_le_two.trans (ENNReal.HolderTriple.le D.q D.p 2)⟩

def exponent := 2 * D.q

theorem exponent_ne_top : D.exponent ≠ ∞ := ENNReal.mul_ne_top (by norm_num) D.finite_q

instance exponentFact : Fact (1 ≤ D.exponent) := two_fact D.q
instance halfHolder : ENNReal.HolderTriple D.exponent D.exponent D.q := twice D.q

/-- Multiplication after a smoothed gap. Only the composition has to act
boundedly on L². -/
def after (u : Lp ℝ D.q μ) : Op μ :=
  let z := Complex.ofRealCLM.compLpL D.q μ u
  (prodLp μ D.q D.p 2 z).comp D.smoothing.lift

theorem after_ae (u : Lp ℝ D.q μ) (v : H μ) :
    ⇑(D.after u v) =ᵐ[μ] fun s => (u s : ℂ) * A v s := by
  let z := Complex.ofRealCLM.compLpL D.q μ u
  refine (prodLp_ae (r := 2) z (D.smoothing.lift v)).trans ?_
  exact (Complex.ofRealCLM.coeFn_compLpL u).mul (D.smoothing.ae v)

theorem after_continuous : Continuous D.after := by
  have h := (prodLp (𝕜 := ℂ) μ D.q D.p 2).continuous.comp
    (Complex.ofRealCLM.compLpL D.q μ).continuous
  exact h.clm_comp continuous_const

variable {θ : Ω → Ω} (hθ : MeasurePreserving θ μ μ)

def full (hθ : MeasurePreserving θ μ μ) (u : Lp ℝ D.exponent μ) : Lp ℝ D.q μ :=
  prodLp μ D.exponent D.exponent D.q u (Lp.compMeasurePreserving θ hθ u)

theorem full_ae (u : Lp ℝ D.exponent μ) :
    ⇑(D.full hθ u) =ᵐ[μ] fun s => u s * u (θ s) := by
  refine (prodLp_ae (r := D.q) u (Lp.compMeasurePreserving θ hθ u)).trans ?_
  exact (EventuallyEq.rfl.mul (Lp.coeFn_compMeasurePreserving u hθ))

theorem full_continuous : Continuous (D.full hθ) := by
  let R := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := D.exponent) ℝ θ hθ
  exact (prodLp (𝕜 := ℝ) μ D.exponent D.exponent D.q).continuous.clm_apply R.continuous

def insert (hθ : MeasurePreserving θ μ μ) (u : Lp ℝ D.exponent μ) :=
  D.after (D.full hθ u)

theorem insert_continuous : Continuous (D.insert hθ) :=
  D.after_continuous.comp (D.full_continuous hθ)

theorem insert_ae {u : Lp ℝ D.exponent μ} {f : Ω → ℝ} (hu : ⇑u =ᵐ[μ] f) (v : H μ) :
    ⇑(D.insert hθ u v) =ᵐ[μ] fun s => ((f s * f (θ s) : ℝ) : ℂ) * A v s := by
  refine (D.after_ae (D.full hθ u) v).trans ?_
  filter_upwards [D.full_ae hθ u,hu,hθ.quasiMeasurePreserving.ae_eq_comp hu] with s he hs ht
  simp only [Function.comp_apply] at ht
  rw [he,hs,ht]

end Gain

variable {A B A' B' : Op μ} {D : Gain B} {θ : Ω → Ω}
  {T : MeasurePreserving θ μ μ}

def doubled (θ : Ω → Ω) (f : Ω → ℝ) (s : Ω) := f s * f (θ s)

/-- Pointwise specification used before combining adjacent gaps. -/
def Acts (U : Op μ) (w : Ω → ℝ) (B : Op μ) :=
  ∀ v, ⇑(U v) =ᵐ[μ] fun s => (w s : ℂ) * B v s

theorem Gain.acts (D : Gain B) (T : MeasurePreserving θ μ μ)
    {u : Lp ℝ D.exponent μ} {f : Ω → ℝ} (hu : ⇑u =ᵐ[μ] f) :
    Acts (D.insert T u) (doubled θ f) B :=
  D.insert_ae T hu

theorem Acts.unique {U V : Op μ} {w : Ω → ℝ} (h : Acts U w B) (g : Acts V w B) : U = V := by
  apply ContinuousLinearMap.ext
  exact fun v => Lp.ext ((h v).trans (g v).symm)

theorem Acts.pair {U V : Op μ} {w : Ω → ℝ} (h : Acts U w B) (g : Acts V w A)
    (u v : H μ) : ⟪A u,U v⟫_ℂ = ⟪V u,B v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h v,g u] with s hs hs'
  rw [RCLike.inner_apply',RCLike.inner_apply',hs,hs',map_mul,Complex.conj_ofReal]
  ring

/-- Reversing the two gaps is the adjoint even for unbounded real insertions. -/
theorem Acts.adjoint {U V : Op μ} {w : Ω → ℝ} (h : Acts U w B) (g : Acts V w A)
    (ha : A.adjoint = A) (hb : B.adjoint = B) :
    (A.comp U).adjoint = B.comp V := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_inner_left,
    ha,h.pair g, ← ContinuousLinearMap.adjoint_inner_right B,hb]

variable {ρ : ℝ → Op μ} {α : ℝ → Ω → Ω}

/-- Multiplication preserves a mode when the actual full weight is invariant.
This is not required for the polynomial approximations. -/
theorem Acts.preserve {U : Op μ} {w : Ω → ℝ} {n : ℤ} (h : Acts U w B)
    (hp : ∀ a, MeasurePreserving (α a) μ μ)
    (hr : ∀ a (v : H μ), ⇑(ρ a v) =ᵐ[μ] (v ∘ α a))
    (hw : ∀ a, w ∘ α a =ᵐ[μ] w) {v : H μ} (hv : B v ∈ Pressure.sector ρ n) :
    U v ∈ Pressure.sector ρ n := by
  intro a
  let c := Complex.exp (n * a * Complex.I)
  have he : B v ∘ α a =ᵐ[μ] c • ⇑(B v) := by
    refine (hr a _).symm.trans ?_
    rw [hv a]
    exact Lp.coeFn_smul c _
  apply Lp.ext
  refine (hr a _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
  filter_upwards [h v,(hp a).quasiMeasurePreserving.ae_eq_comp (h v),he,hw a]
    with x hu ht hb hw'
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul] at *
  rw [ht,hw',hb,hu]
  ring

theorem Acts.shift {U V : Op μ} {w : Ω → ℝ} {n : ℤ} {a : ℝ}
    (h : Acts U w B) (g : Acts V w B')
    (hp : ∀ s, MeasurePreserving (α s) μ μ)
    (hr : ∀ s (v : H μ), ⇑(ρ s v) =ᵐ[μ] (v ∘ α s))
    (hw : ∀ s, w ∘ α s =ᵐ[μ] w)
    (hb : ActsByShift (Pressure.sector ρ n) a B B') :
    ActsByShift (Pressure.sector ρ n) a U V := by
  refine ⟨fun v hv => h.preserve hp hr hw (hb.1 v hv),?_⟩
  intro v hv
  let c := (Real.exp a : ℂ)
  apply Lp.ext
  have he : ⇑(B' v) =ᵐ[μ] c • ⇑(B v) := by rw [hb.2 v hv]; exact Lp.coeFn_smul c _
  filter_upwards [g v,h v,he,Lp.coeFn_smul c (U v)] with x hg hu ht hc
  change _ = (c • U v) x
  rw [hg,hc,ht,Pi.smul_apply,Pi.smul_apply,hu,smul_eq_mul,smul_eq_mul]
  ring

end Ordered.MeridianApprox
end
