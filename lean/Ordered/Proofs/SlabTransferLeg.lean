-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTransferBase
public import Ordered.Proofs.Pressure

/-! Section 24. Contractions and rotation equivariance on path space. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SlabTransfer
open Angular PairEntropy

variable {X Y S T Ω : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure X} {ν : Measure Y} {σ : Measure S} {τ : Measure T}

theorem norm_sq_lintegral (u : H μ) :
    (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ) = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [l2_sq, ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u))
    (ae_of_all _ fun _ => sq_nonneg _)]

namespace Leg
variable (l : Leg σ μ)

def pull (u : H μ) (s : S) := (l.c s : ℂ) * u (l.π s)

theorem pull_meas (u : H μ) : Measurable (l.pull u) :=
  l.mc.complex_ofReal.mul ((Lp.stronglyMeasurable u).measurable.comp l.meas)

theorem pull_sq (u : H μ) :
    (∫⁻ s, ENNReal.ofReal (‖l.pull u s‖ ^ 2) ∂σ) ≤ ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [← norm_sq_lintegral]
  simp only [pull, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ENNReal.ofReal_mul (sq_nonneg _)]
  exact l.dom (fun x => ENNReal.ofReal (‖u x‖ ^ 2))
    (((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal)

theorem pull_mem (u : H μ) : MemLp (l.pull u) 2 σ := by
  have hm := (l.pull_meas u).aestronglyMeasurable (μ := σ)
  rw [memLp_two_iff_integrable_sq_norm hm]
  exact ⟨(hm.norm.pow 2), (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr
    ((l.pull_sq u).trans_lt ENNReal.ofReal_lt_top)⟩

def apply (u : H μ) := (l.pull_mem u).toLp (l.pull u)

theorem apply_ae (u : H μ) : ⇑(l.apply u) =ᵐ[σ] l.pull u := MemLp.coeFn_toLp _

theorem apply_norm (u : H μ) : ‖l.apply u‖ ≤ ‖u‖ := by
  have h : ENNReal.ofReal (‖l.apply u‖ ^ 2) ≤ ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [← norm_sq_lintegral]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (l.pull_sq u)
    exact (l.apply_ae u).fun_comp (fun z => ENNReal.ofReal (‖z‖ ^ 2))
  exact le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h) (norm_nonneg _)

theorem quasi : QuasiMeasurePreserving l.π σ μ := ⟨l.meas.aemeasurable,l.ac⟩

def lin : H μ →ₗ[ℂ] H σ where
  toFun := l.apply
  map_add' u v := by
    apply Lp.ext
    filter_upwards [l.apply_ae (u+v), Lp.coeFn_add (l.apply u) (l.apply v), l.apply_ae u,
      l.apply_ae v, l.quasi.ae_eq_comp (Lp.coeFn_add u v)] with s he ha hu hv h
    change (u+v) (l.π s) = u (l.π s) + v (l.π s) at h
    rw [he, ha, Pi.add_apply, hu, hv]
    simp only [pull, h, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [l.apply_ae (c • u), Lp.coeFn_smul c (l.apply u), l.apply_ae u,
      l.quasi.ae_eq_comp (Lp.coeFn_smul c u)] with s he ha hu h
    change (c • u) (l.π s) = c * u (l.π s) at h
    change _ = (c • l.apply u) s
    rw [he, ha, Pi.smul_apply, hu]
    simp only [pull, h, smul_eq_mul, mul_left_comm]

def lift : H μ →L[ℂ] H σ :=
  l.lin.mkContinuous 1 fun u => (l.apply_norm u).trans_eq (one_mul _).symm

theorem lift_ae (u : H μ) :
    ⇑(l.lift u) =ᵐ[σ] fun s => (l.c s : ℂ) * u (l.π s) := l.apply_ae u

theorem contract (u : H μ) : ‖l.lift u‖ ≤ ‖u‖ := l.apply_norm u

theorem adj_contract (v : H σ) : ‖l.lift.adjoint v‖ ≤ ‖v‖ := by
  have hn : ‖l.lift‖ ≤ 1 := l.lift.opNorm_le_bound zero_le_one
    (fun x => (l.contract x).trans_eq (one_mul _).symm)
  refine (l.lift.adjoint.le_opNorm v).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) hn

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]

/-- The weights need only be invariant almost surely for each fixed angle. -/
structure Equivariant (A : SlabRotation σ) (R : SlabRotation μ) : Prop where
  coord : ∀ θ, l.π ∘ A.U θ =ᵐ[σ] R.U θ ∘ l.π
  factor : ∀ θ, l.c ∘ A.U θ =ᵐ[σ] l.c

variable {A : SlabRotation σ} {R : SlabRotation μ} {l : Leg σ μ}

theorem Equivariant.comm (h : l.Equivariant A R) (θ : Angle) (u : H μ) :
    A.rotation.act θ (l.lift u) = l.lift (R.rotation.act θ u) := by
  have e : ⇑(R.rotation.act θ u) =ᵐ[μ] u ∘ R.U θ :=
    Lp.coeFn_compMeasurePreserving _ _
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (l.lift u) (A.preserves θ)).trans ?_
  filter_upwards [(A.preserves θ).quasiMeasurePreserving.ae_eq_comp (l.lift_ae u),
    h.coord θ, h.factor θ, l.lift_ae (R.rotation.act θ u), l.quasi.ae_eq_comp e]
    with s ha hb hc hd he
  simp only [Function.comp_apply] at *
  rw [ha, hd, he, hb, hc]

theorem Equivariant.adj_comm (h : l.Equivariant A R) (θ : Angle) (v : H σ) :
    R.rotation.act θ (l.lift.adjoint v) = l.lift.adjoint (A.rotation.act θ v) := by
  apply ext_inner_right ℂ
  intro u
  have hu : R.rotation.act θ (R.rotation.act (-θ) u) = u := by
    rw [R.rotation.add, add_neg_cancel, R.rotation.zero]
  rw [← hu, LinearIsometry.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, ← h.comm θ, LinearIsometry.inner_map_map]

end Leg

theorem preserve_density {U : S → S} (hu : MeasurePreserving U σ σ)
    {f : S → ℝ≥0∞} (hf : Measurable f) (he : f ∘ U =ᵐ[σ] f) :
    MeasurePreserving U (σ.withDensity f) (σ.withDensity f) := by
  refine ⟨hu.measurable, Measure.ext_of_lintegral _ ?_⟩
  intro g hg
  rw [lintegral_map hg hu.measurable, lintegral_withDensity_eq_lintegral_mul _ hf
    (g := fun s => g (U s)) (hg.comp hu.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hf hg, ← hu.lintegral_comp (hf.mul hg)]
  apply lintegral_congr_ae
  filter_upwards [he] with s hs
  exact congrArg (· * g (U s)) hs.symm

theorem preserve_base {U : S → S} [IsFiniteMeasure σ] [NeZero σ]
    (h : MeasurePreserving U σ σ) :
    MeasurePreserving U (base σ).toMeasure (base σ).toMeasure :=
  ⟨h.measurable, by
    change Measure.map U ((σ univ)⁻¹ • σ) = (σ univ)⁻¹ • σ
    rw [Measure.map_smul, h.map_eq]
    exact h.measurable.aemeasurable⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {R : SlabRotation μ} {R' : SlabRotation ν} {B : Blocks R R'} {n : ℕ}

/-- Action on the *unweighted* bridge law. This is where invariance of
the path law, including the conditional bridge, enters. -/
structure Action (d : Bridge σ B) where
  U : Angle → S → S
  preserves : ∀ θ, MeasurePreserving (U θ) σ σ
  zero : U 0 = id
  add : ∀ θ φ, U (θ + φ) = U φ ∘ U θ
  left : ∀ θ, d.i ∘ U θ =ᵐ[σ] R.U θ ∘ d.i
  right : ∀ θ, d.j ∘ U θ =ᵐ[σ] R'.U θ ∘ d.j

namespace Action

variable {d : Bridge σ B} (A : Action d) (w : Scaling B n)

theorem ia (θ) : (weight w.a ∘ d.i) ∘ A.U θ =ᵐ[σ] weight w.a ∘ d.i := by
  have h : QuasiMeasurePreserving d.i σ μ := ⟨d.hi.aemeasurable, d.left_ac⟩
  exact ((A.left θ).fun_comp (weight w.a)).trans (h.ae_eq_comp (weight_invariant (w.rot θ)))

theorem jb (θ) : (weight w.b ∘ d.j) ∘ A.U θ =ᵐ[σ] weight w.b ∘ d.j := by
  have h : QuasiMeasurePreserving d.j σ ν := ⟨d.hj.aemeasurable, d.right_ac⟩
  exact ((A.right θ).fun_comp (weight w.b)).trans (h.ae_eq_comp (weight_invariant (w.rot' θ)))

theorem preserves_prob (θ) :
    MeasurePreserving (A.U θ) (base (d.scaled w)).toMeasure (base (d.scaled w)).toMeasure := by
  apply preserve_base
  apply preserve_density (A.preserves θ) (measurable_slabDensity _ d.hi d.hj w.a w.b)
  filter_upwards [A.ia w θ, A.jb w θ] with s hs ht
  simp only [Function.comp_apply, slabDensity] at *
  rw [hs, ht]

def rotation (hc : ∀ g : H (base (d.scaled w)).toMeasure, Continuous
    (fun θ => Lp.compMeasurePreserving (A.U θ) (A.preserves_prob w θ) g)) :
    SlabRotation (base (d.scaled w)).toMeasure :=
  ⟨A.U,A.preserves_prob w,A.zero,A.add,hc⟩

theorem prob_ac : (base (d.scaled w)).toMeasure ≪ σ :=
  Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

theorem enter_equiv (hc) : (d.enter w).Equivariant (A.rotation w hc) R := by
  refine ⟨fun θ => (prob_ac (d := d) w).ae_eq (A.left θ), fun θ => ?_⟩
  exact (prob_ac (d := d) w).ae_eq ((A.ia w θ).fun_comp (root (d.scaled w) / ·))

theorem leave_equiv (hc) : (d.leave w).Equivariant (A.rotation w hc) R' := by
  refine ⟨fun θ => (prob_ac (d := d) w).ae_eq (A.right θ), fun θ => ?_⟩
  exact (prob_ac (d := d) w).ae_eq ((A.jb w θ).fun_comp (root (d.scaled w) / ·))

end Action

structure Bounds (R : SlabRotation μ) (R' : SlabRotation ν)
    (α : ℝ) (G : H ν →L[ℂ] H μ) : Prop where
  norm : ∀ v, ‖G v‖ ≤ ‖v‖
  comm : ∀ θ v, R.rotation.act θ (G v) = G (R'.rotation.act θ v)
  mode : ∀ m v, R'.rotation.IsMode m v → ‖G v‖ ≤ rate α m * ‖v‖

section Paired
open Pressure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {r C a b α : ℝ} {D : Traces} {P : Annulus E r D} {ρ : ℝ → E →L[ℂ] E}

/-- Isometric realization of a slice in the pair Hilbert space from Section 23. -/
structure Slice (R : SlabRotation μ) (ρ : ℝ → E →L[ℂ] E) where
  J : H μ →ₗᵢ[ℂ] Pair E E
  act : ∀ (θ : ℝ) v, J (R.rotation.act (θ : Angle) v) = first (ρ θ) (J v)

theorem Slice.sector_mem (S₁ : Slice R ρ) {m : ℤ} {v : H μ}
    (hv : R.rotation.IsMode m v) : S₁.J v ∈ sector (fun θ => first (ρ θ)) m := by
  intro θ
  rw [← S₁.act, hv, map_smul, fourier_radians, wave]
  push_cast
  rw [mul_comm (θ : ℂ)]

theorem Bounds.ofPaired (h : P.Paired ρ C)
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ halfTime r)
    (gap : r * α / 2 ≤ b - a)
    (I : Slice R ρ) (J : Slice R' ρ) {G : H ν →L[ℂ] H μ}
    (rep : ∀ v, I.J (G v) = P.pair a b (J.J v)) : Bounds R R' α G where
  norm v := by
    rw [← I.J.norm_map (G v), rep, ← J.J.norm_map v]
    exact ((P.pair a b).le_opNorm _).trans (mul_le_of_le_one_left
      (norm_nonneg _) (h.contraction a b ha hab.le hb))
  comm θ v := by
    obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective θ
    apply I.J.injective
    rw [I.act, rep, rep, J.act]
    exact congrArg (fun L : Pair E E →L[ℂ] Pair E E => L (J.J v))
      (h.intertwines a b ha hab hb θ).eq.symm
  mode m v hv := by
    rw [← I.J.norm_map (G v), rep, ← J.J.norm_map v]
    refine (h.angular a b ha hab hb m _ (J.sector_mem hv)).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [decay, rate, Real.exp_le_exp, div_le_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_left gap (abs_nonneg (m : ℝ))]

end Paired

def compress (l : Leg σ μ) (d : Leg τ ν) (G : H ν →L[ℂ] H μ) :
    H τ →L[ℂ] H σ := l.lift.comp (G.comp d.lift.adjoint)

variable [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]

theorem Bounds.compress {A : SlabRotation σ} {A' : SlabRotation τ}
    {l : Leg σ μ} {d : Leg τ ν} {G : H ν →L[ℂ] H μ} {α : ℝ}
    (h : Bounds R R' α G) (hl : l.Equivariant A R) (hd : d.Equivariant A' R') :
    Bounds A A' α (compress l d G) where
  norm v := (l.contract _).trans ((h.norm _).trans (d.adj_contract v))
  comm θ v := by
    change A.rotation.act θ (l.lift (G (d.lift.adjoint v))) =
      l.lift (G (d.lift.adjoint (A'.rotation.act θ v)))
    rw [hl.comm, h.comm, hd.adj_comm]
  mode m v hv := by
    have hmode : R'.rotation.IsMode m (d.lift.adjoint v) := by
      intro θ
      rw [hd.adj_comm, hv, map_smul]
    exact (l.contract _).trans ((h.mode _ _ hmode).trans
      (mul_le_mul_of_nonneg_left (d.adj_contract v) (rate_pos _ _).le))

end Ordered.SlabTransfer
end
