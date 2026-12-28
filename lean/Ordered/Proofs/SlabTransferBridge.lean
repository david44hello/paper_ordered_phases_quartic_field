-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTransferBlocks
public import Ordered.Proofs.SlabTransferEdge

/-! Section 24. The disintegrated interval and its symmetries. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SlabTransfer
open Angular PairEntropy

variable {X Y S T Ω : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure X} {ν : Measure Y} {σ : Measure S} {τ : Measure T}

variable {K : X × Y → ℝ} {G : H ν →L[ℂ] H μ}

/-- This input only specifies the projection of σ onto the two endpoint slices.
A conditional bridge on the other variables is unrestricted. -/
structure EndpointLaw (σ : Measure S) (μ : Measure X) (ν : Measure Y) (K : X × Y → ℝ) where
  i : S → X
  j : S → Y
  hi : Measurable i
  hj : Measurable j
  joint : σ.map (fun s => (i s, j s)) = density (μ.prod ν) K

namespace EndpointLaw

variable (d : EndpointLaw σ μ ν K)

theorem flip [SFinite μ] [SFinite ν] (hk : Measurable K) :
    σ.map (fun s => (d.j s,d.i s)) = density (ν.prod μ) (K ∘ Prod.swap) := by
  have h : Measurable (fun s => (d.i s,d.j s)) := d.hi.prodMk d.hj
  change σ.map (Prod.swap ∘ fun s => (d.i s,d.j s)) = _
  rw [← Measure.map_map measurable_swap h, d.joint]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_swap, density, density,
    lintegral_withDensity_eq_lintegral_mul _ hk.ennreal_ofReal
      (g := fun p => f p.swap) (hf.comp measurable_swap),
    lintegral_withDensity_eq_lintegral_mul _ (hk.comp measurable_swap).ennreal_ofReal hf,
    ← lintegral_prod_swap]
  rfl

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
theorem left_ac : σ.map d.i ≪ μ := by
  have h : Measurable (fun s => (d.i s,d.j s)) := d.hi.prodMk d.hj
  change σ.map (Prod.fst ∘ fun s => (d.i s,d.j s)) ≪ _
  rw [← Measure.map_map measurable_fst h, d.joint]
  exact ((withDensity_absolutelyContinuous _ _).map measurable_fst).trans
    measurePreserving_fst.quasiMeasurePreserving.absolutelyContinuous

theorem right_ac : σ.map d.j ≪ ν := by
  have h : Measurable (fun s => (d.i s,d.j s)) := d.hi.prodMk d.hj
  change σ.map (Prod.snd ∘ fun s => (d.i s,d.j s)) ≪ _
  rw [← Measure.map_map measurable_snd h, d.joint]
  exact ((withDensity_absolutelyContinuous _ _).map measurable_snd).trans
    measurePreserving_snd.quasiMeasurePreserving.absolutelyContinuous

theorem finite (d : EndpointLaw σ μ ν K) (h : Represents K G) : IsFiniteMeasure σ := by
  let e := memLp_const (μ := ν) (p := 2) (1 : ℂ)
  have hK : Integrable K (μ.prod ν) := by
    refine (h.row_int (e.toLp _)).re.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp e.coeFn_toLp] with p hp
    simp only [Function.comp_apply] at hp
    change (row K (e.toLp _) p.1 p.2).re = K p
    rw [row, hp, mul_one, Complex.ofReal_re]
  have hm : Measurable (fun s => (d.i s,d.j s)) := d.hi.prodMk d.hj
  constructor
  rw [← Set.preimage_univ (f := fun s => (d.i s,d.j s)), ← Measure.map_apply hm .univ,
    d.joint, density, withDensity_apply _ .univ, Measure.restrict_univ]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ h.nonneg)).mp hK.hasFiniteIntegral

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem matrix (h : Represents K G) (u : H μ) (v : H ν) :
    ⟪u,G v⟫_ℂ = ∫ s, conj (u (d.i s)) * v (d.j s) ∂σ := by
  have hm : Measurable (fun s => (d.i s,d.j s)) := d.hi.prodMk d.hj
  let F := fun p : X × Y => conj (u p.1) * v p.2
  have hf : Measurable F :=
    (Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable u).measurable.comp
      measurable_fst)).mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  change _ = ∫ s, F (d.i s,d.j s) ∂σ
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, d.joint, density,
    integral_withDensity_eq_integral_toReal_smul h.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← h.matrix]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    simp only [ENNReal.toReal_ofReal (h.nonneg p), Complex.real_smul, form, F]

variable {R : SlabRotation μ} {U : SlabRotation ν}

def bridge (h : Represents K G) (hn : ∀ v, ‖G v‖ ≤ ‖v‖)
    (hc : ∀ θ v, R.rotation.act θ (G v) = G (U.rotation.act θ v))
    (hne : σ ≠ 0) : Bridge σ (h.blocks R U hn hc) where
  i := d.i
  j := d.j
  hi := d.hi
  hj := d.hj
  left_ac := d.left_ac
  right_ac := d.right_ac
  left := bridgeSide_of_kernel d.hi d.hj _ h.meas.ennreal_ofReal d.joint h.rows.lintegral
  right := bridgeSide_of_kernel d.hj d.hi _ (h.meas.comp measurable_swap).ennreal_ofReal
    (d.flip h.meas) h.adjoint.rows.lintegral
  nonzero := hne

end EndpointLaw

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {R : SlabRotation μ} {U : SlabRotation ν} {d : EndpointLaw σ μ ν K}

/-- Physical action on the unweighted interval, before the Neumann construction. -/
structure Symmetry (d : EndpointLaw σ μ ν K) (R : SlabRotation μ) (U : SlabRotation ν) where
  act : Angle → S → S
  preserves : ∀ θ, MeasurePreserving (act θ) σ σ
  zero : act 0 = id
  add : ∀ θ φ, act (θ + φ) = act φ ∘ act θ
  left : ∀ θ, d.i ∘ act θ =ᵐ[σ] R.U θ ∘ d.i
  right : ∀ θ, d.j ∘ act θ =ᵐ[σ] U.U θ ∘ d.j

namespace Symmetry

variable (A : Symmetry d R U) (h : Represents K G)

theorem matrix_rot (A : Symmetry d R U) (h : Represents K G) (θ)
    (u : H μ) (v : H ν) :
    ⟪R.rotation.act θ u, G (U.rotation.act θ v)⟫_ℂ = ⟪u,G v⟫_ℂ := by
  let f := fun s => conj (u (d.i s)) * v (d.j s)
  have hf : Measurable f := (Complex.continuous_conj.measurable.comp
    ((Lp.stronglyMeasurable u).measurable.comp d.hi)).mul
    ((Lp.stronglyMeasurable v).measurable.comp d.hj)
  have hi : QuasiMeasurePreserving d.i σ μ := ⟨d.hi.aemeasurable,d.left_ac⟩
  have hj : QuasiMeasurePreserving d.j σ ν := ⟨d.hj.aemeasurable,d.right_ac⟩
  have eu : ⇑(R.rotation.act θ u) =ᵐ[μ] u ∘ R.U θ := Lp.coeFn_compMeasurePreserving _ _
  have ev : ⇑(U.rotation.act θ v) =ᵐ[ν] v ∘ U.U θ := Lp.coeFn_compMeasurePreserving _ _
  have eq : (∫ s, f (A.act θ s) ∂σ) = ∫ s, f s ∂σ := by
    rw [← integral_map (A.preserves θ).measurable.aemeasurable hf.aestronglyMeasurable,
      (A.preserves θ).map_eq]
  rw [d.matrix h, d.matrix h]
  refine Eq.trans (integral_congr_ae ?_) eq
  filter_upwards [hi.ae_eq_comp eu,hj.ae_eq_comp ev,A.left θ,A.right θ] with s hs ht hi' hj'
  simp only [Function.comp_apply,f] at *
  rw [hs, ht, hi', hj']

/-- Equivariance follows from the joint law. In particular no equivariance
assumption is needed on an individually chosen conditional bridge version. -/
theorem comm (A : Symmetry d R U) (h : Represents K G) (θ) (v : H ν) :
    R.rotation.act θ (G v) = G (U.rotation.act θ v) := by
  apply ext_inner_left ℂ
  intro u
  have hu : R.rotation.act θ (R.rotation.act (-θ) u) = u := by
    rw [R.rotation.add, add_neg_cancel, R.rotation.zero]
  rw [← hu, LinearIsometry.inner_map_map, A.matrix_rot h]

variable (hn : ∀ v, ‖G v‖ ≤ ‖v‖) (hne : σ ≠ 0)

/-- An actual pair of L² blocks from a single complex operator, with
positivity, transpose and symmetry all proved. -/
def blocks : Blocks R U := h.blocks R U hn (A.comm h)

def bridge : Bridge σ (A.blocks h hn) := d.bridge h hn (A.comm h) hne

def action : Action (A.bridge h hn hne) where
  U := A.act
  preserves := A.preserves
  zero := A.zero
  add := A.add
  left := A.left
  right := A.right

end Symmetry

end Ordered.SlabTransfer
end
