-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsFock
public import Ordered.Proofs.FreeIntervalsEnergy

/-! §§22–23. The stationary Gaussian construction with ordinary transfer.
All the spatial random variables are on the product of standard normals.
The external Wiener–Itô interface is independent of the interaction,
the mesh, the time filtration, and the annular data. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open ProbabilityTheory Ordered.RingModes.Noise
namespace OU

open MeridianDensity SlabTransfer MeridianDensity.Rings Pressure
open scoped Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NeZero (Module.finrank ℂ E)] {P : Rings E}
  {e : OrthonormalBasis (Index E) ℂ E}

/-- A real ring component with conjugate Fourier coefficients. -/
def RealComponent (P : Rings E) (e : OrthonormalBasis (Index E) ℂ E) (v : First E) : Prop :=
  ∃ i : Index E, ∃ c : ℤ → ℂ, (∀ k, c (-k) = conj (c k)) ∧
    ∀ k, v k = c k • P.raw e k (e i)

omit [NeZero (Module.finrank ℂ E)] in
theorem real_direction (P : Rings E) (e : OrthonormalBasis (Index E) ℂ E) (l : Label E) :
    RealComponent P e (direction P e false l) := by
  refine ⟨l.2,fun k => (Real.sqrt (2*π) : ℂ)⁻¹ * l.1.coeff k,?_,?_⟩
  · intro k
    dsimp only
    rw [coeff_reflect,map_mul,map_inv₀,Complex.conj_ofReal]
  intro k
  change (Real.sqrt (2*π) : ℂ)⁻¹ • (l.1.coeff k • P.raw e k (e l.2)) = _
  rw [smul_smul]

/-- Named external Gaussian chaos facts for the chosen coordinate basis.
The real structure has to be compatible with the physical ring coordinates. -/
structure Transform (P : Rings E) (e : OrthonormalBasis (Index E) ℂ E) where
  J : Space E ≃ₗᵢ[ℂ] H μ
  vacuum : J (MeridianDensity.vacuum _) = Slice.one (μ := μ)
  mehler : MehlerFormula P (enumeration E) J
  first : FirstSpan ((enumeration E).frequencies P) J
  real : ∀ v : First E, RealComponent P e v → ∀ᵐ x ∂μ, (field e J v x).im = 0
  mirror : ∀ v w : First E, (∀ k, v (-k) = w k) →
    ⇑(field e J v) ∘ reflect E =ᵐ[μ] field e J w
  rotation : ∀ r v, ⇑(rotateOp J r v) =ᵐ[μ] v ∘ rotate E r
  wickPolynomial : ∀ {m : ℕ} (v : Fin m → First E),
    ∃ f ∈ Algebra.adjoin ℂ (range (fun i => ⇑(field e J (v i)))),
      ⇑(J (lp.single 2 m (wick e v))) =ᵐ[μ] f

namespace Transform
variable (T : Transform P e)

def process := line P (enumeration E) T.J T.mehler

def smear (l : Label E) (ω : State) := (field e T.J (direction P e false l) ω).re

theorem smear_meas (l : Label E) : Measurable (T.smear l) :=
  Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable _).measurable

theorem smear_ae (l : Label E) :
    ⇑(field e T.J (direction P e false l)) =ᵐ[μ] fun x => (T.smear l x : ℂ) := by
  filter_upwards [T.real _ (real_direction P e l)] with x hx
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im]
  exact hx

def spatial : T.process.Spatial (Label E) where
  X := T.smear
  measurable := T.smear_meas
  gaussian := slice_gaussian _ T.smear_meas T.J T.first _ (fun _ => field_off _ _ _) T.smear_ae
  θ := reflect E
  reflect := reflect_preserves ((enumeration E).frequencies P) E
  α := rotate E
  preserves := rotate_preserves ((enumeration E).frequencies P) E
  rotate := T.rotation

def S : Slice P μ (Label E) := T.process.slice T.spatial

def F : Flow T.S law := T.process.flow T.spatial

theorem vector_eq (b : Bool) (l : Label E) :
    vector T.S b l = field e T.J (direction P e b l) := by
  apply Lp.ext
  refine (vector_ae _ _ _).trans ?_
  cases b with
  | false => exact (T.smear_ae l).symm
  | true =>
    exact ((reflect_preserves ((enumeration E).frequencies P) E).quasiMeasurePreserving.ae_eq_comp
      (T.smear_ae l).symm).trans (T.mirror _ _ (direction_reflect P e l))

def smooth : Smooth T.S where
  smear := Prod.fst
  ring l := e l.2
  coordinates b l := by
    rw [T.vector_eq]
    refine ⟨field_off _ _ _,fun w => ?_⟩
    exact (field_at e T.J _ w).trans (direction_coord P e b l _ _)

def chaos : WienerIto T.S e where
  field := field e T.J
  vacuum := T.vacuum
  degree := field_off e T.J
  first := field_at e T.J
  wickPolynomial := T.wickPolynomial

theorem realizes : T.S.Realizes e :=
  T.chaos.realizes (A := T.smooth) (fun s i => ⟨(s,i),rfl,rfl⟩)

theorem gaussianReadings : T.F.GaussianReadings :=
  readings ((enumeration E).frequencies P) rfl T.first T.smooth

theorem block (V : ℝ → Energy T.S) {a b : ℝ} (h : a < b) (i : ℕ) :
    BlockModel (subspace T.J) (b-a) P.radius (Mesh.product V a (sub_pos.mpr h) i) :=
  Flow.sampled_model T.gaussianReadings T.smooth.localized T.realizes V h i

variable {R : ℝ} {D : Traces}

/-- The fully assembled ordinary transfer input. -/
def input {V : ℝ → Energy T.S} (G : SliceProfile V) (hR : P.radius = R)
    (ht : (G.regular T.F).ConstantTrace R D) (C : (G.regular T.F).Collars R D) :
    LoopInput (H μ) R D (rotateOp T.J) :=
  (G.regular T.F).input T.gaussianReadings T.smooth.localized T.realizes hR ht C

def mixtureInput {I : Type} [Fintype I] (M : Mixture T.S I) (hR : P.radius = R)
    (ht : (M.regular T.F).ConstantTrace R D) (C : (M.regular T.F).Collars R D) :
    LoopInput (H μ) R D (rotateOp T.J) :=
  T.input M.sliceProfile hR ht C

end Transform
end OU

end Ordered.MeridianApprox.FreeIntervals
end
