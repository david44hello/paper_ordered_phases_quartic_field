-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Curvature
public import Ordered.Proofs.Collars
public import Ordered.Proofs.CollarsChart
public import Ordered.Proofs.CollarsDilation

/-!
# Changing reference on the two physical charts

Sections 18 to 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Profile

open Filter Topology MeasureTheory Set

open Ordered.Collars Ordered.Curvature Ordered.Pressure

variable {lam mu R w : ℝ} {F G : LocalRows}

/-- A representative of the flat lattice convention in coordinates
relative to M = physicalRows G p. Only its row *differences* from M
are fixed by the lattice limits. In particular the combined fourth
row, rather than either fourth row separately, has a limit. -/
def euclidean (L : Lattices lam mu) (G : LocalRows) (p : ℝ) : LocalRows :=
  let M := physicalRows G p
  let δ := (1/p-1)/(4*Real.pi)
  ⟨M.γ + δ, M.j - Real.log p/(16*Real.pi^2),
   M.h + 4*δ*M.j + L.h p, M.t-L.tri p⟩

theorem flat_change (L : Lattices lam mu) (G : LocalRows) (p a : ℝ) :
    scalarTransport (physicalRows G p) (euclidean L G p) (lam*a/p) (exactFlatBM lam mu p a) =
      L.flat.S p a := by
  change _ = flatScalar lam mu L.h L.tri p a
  have hb : exactFlatBM lam mu p a = bMass lam mu p a := rfl
  rw [hb]
  simp only [scalarTransport,euclidean,flatScalar,add_sub_cancel_left,sub_sub_cancel]
  ring

/-- The exact algebraic change and the dilation mesh limit give the
same scalar. -/
theorem dilation_limit (L : Lattices lam mu) (G : LocalRows) {H p : ℝ} (a : ℝ)
    (hH : 0 < H) (hp : 0 < p) :
    Tendsto (fun i => ((L.approximation H hH p hp).D i).correction lam mu a) atTop
      (𝓝 (scalarTransport (physicalRows G p) (euclidean L G p) (lam*a/p)
        (exactFlatBM lam mu p a))) := by
  rw [flat_change]
  exact (L.approximation H hH p hp).correction_limit

def mass (R lam mu B J a : ℝ) :=
  cylinderResidualMass R lam mu (B+(1-a)/(4*Real.pi)) (J-Real.log a/(16*Real.pi^2)) a

def chartShift (L : Lattices lam mu) (K : CylinderCurvatureKernelBounds F G R) (p a : ℝ) :=
  scalarTransport (physicalRows F p) (euclidean L G p) (lam*a/p)
    (exactChartB R lam mu K.BR1 K.JR1 p a)

theorem chart_mass (L : Lattices lam mu) (K : CylinderCurvatureKernelBounds F G R)
    {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    transferResidual (physicalRows F p) (euclidean L G p) (lam*a/p)
      (exactChartB R lam mu K.BR1 K.JR1 p a) = dFlat lam mu (a/p)/2 := by
  rw [← transferResidual_trans _ (physicalRows G p),
    transferResidual_physicalRows_to_flatBM F G hp.ne' K.hdiag K.hcube]
  simp only [transferResidual,euclidean,add_sub_cancel_left,sub_sub_cancel]
  exact matched lam mu hp ha

/-- Comparison via any common graph reference. The test scalar cancels
only after changing the coefficient of the Wick square. -/
theorem common_cancel (L : Lattices lam mu) (K : CylinderCurvatureKernelBounds F G R)
    (C : LocalRows) {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    scalarTransport (physicalRows F p) C (lam*a/p) (exactChartB R lam mu K.BR1 K.JR1 p a) -
    scalarTransport (euclidean L G p) C (lam*(a/p)) (dFlat lam mu (a/p)/2) =
    chartShift L K p a := by
  rw [← chart_mass L K hp ha, ← mul_div_assoc, scalarTransport_sub_common]
  rfl

def curvatureBudget (lam mu B D T : ℝ) := curvaturePointwiseConst lam mu 1 1 5 B D T

/-- The three kernel constants can be chosen before R. -/
theorem curvature (L : Lattices lam mu) (K : CylinderCurvatureKernelBounds F G R)
    {B D T c : ℝ} (hB : K.cfp ≤ B) (hD : K.cFourth ≤ D) (hT : K.cTri ≤ T)
    (hc : curvatureBudget lam mu B D T ≤ c) :
    Collars.Curvature L.flat R c (chartShift L K) := by
  let K' : CylinderCurvatureKernelBounds F G R :=
    { K with
      cfp := B, cFourth := D, cTri := T
      hcfp_nonneg := K.hcfp_nonneg.trans hB
      hcFourth_nonneg := K.hcFourth_nonneg.trans hD
      hcTri_nonneg := K.hcTri_nonneg.trans hT
      hfp_bound := K.hfp_bound.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
      hfourth_bound := K.hfourth_bound.trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
      htri_bound := K.htri_bound.trans (mul_le_mul_of_nonneg_right hT (sq_nonneg _)) }
  intro p hp a ha
  rw [← flat_change L G,div_eq_mul_inv c,← inv_pow]
  exact (curvature_replacement_pointwise_bound (lam := lam) (mu := mu)
    (euclidean L G p) K' one_pos one_pos hp.1 hp.2 ha.1 ha.2).trans
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

theorem shift_cont (L : Lattices lam mu) (K : CylinderCurvatureKernelBounds F G R)
    {p a : ℝ → ℝ} {I : Set ℝ} (hp : ContinuousOn p I) (ha : ContinuousOn a I)
    (hpos : ∀ t ∈ I, 0 < p t) (hapos : ∀ t ∈ I, 0 < a t) :
    ContinuousOn (fun t => chartShift L K (p t) (a t)) I := by
  have hh : ContinuousOn (fun t => L.h (p t)) I := L.h_cont.comp hp hpos
  have ht : ContinuousOn (fun t => L.tri (p t)) I := L.tri_cont.comp hp hpos
  have h₁ : ∀ t ∈ I, p t ≠ 0 := fun t h => (hpos t h).ne'
  have h₂ : ∀ t ∈ I, a t ≠ 0 := fun t h => (hapos t h).ne'
  have h₃ : ∀ t ∈ I, 2 * p t ^ 2 ≠ 0 := fun t h => by
    have := hpos t h
    positivity
  have h₄ : 0 < R := zero_lt_one.trans_le K.hR
  simp only [chartShift,scalarTransport,euclidean,physicalRows,exactChartB,
    chartQuadraticB,cylinderResidualMass]
  fun_prop (disch := first | exact h₁ | exact h₂ | exact h₃ | positivity)

theorem shift_integrable (L : Lattices lam mu) (K : CylinderCurvatureKernelBounds F G R)
    (U : Mask R w) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 5) :
    IntegrableOn (U.curved (chartShift L K) x) (Ioc 0 (period R)) := by
  have hr := zero_lt_one.trans_le K.hR
  have hp : ContinuousOn (profile R) (Icc 0 (period R)) := (continuous_profile R).continuousOn
  have hpos : ∀ t ∈ Icc 0 (period R), 0 < profile R t :=
    fun _ ht => zero_lt_one.trans_le (profile_mem hr ht).1
  have ht := shift_cont L K hp (U.continuous_patch x).continuousOn hpos
    (fun _ h => zero_lt_one.trans_le (U.patch_mem hr hx h).1)
  have hb := shift_cont L K hp hp hpos hpos
  exact ((continuousOn_const.mul (hp.pow 3)).mul (ht.sub hb)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

/-- The radius-dependent residual in cylinder units, after the cancellation
of the two logarithms and finite-part shifts. -/
theorem mass_eq (R lam mu B J a : ℝ) :
    mass R lam mu B J a = dFlat lam mu a + 1/(4*R^2) - 12*lam*a*B + 96*lam^2*a^2*J := by
  unfold mass dFlat cylinderResidualMass
  ring

end Ordered.Profile
