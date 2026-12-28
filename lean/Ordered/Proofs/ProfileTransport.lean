-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileCharts
public import Ordered.Proofs.ProfileCurvature
public import Ordered.Proofs.ProfileLaw

/-!
# Transport with the same limiting rows in both charts

Sections 18 to 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Profile

open Filter Topology MeasureTheory Set

open Ordered.Collars Ordered.Curvature Ordered.Pressure

variable {R lam mu w x : ℝ} {F G : LocalRows}

/-- A fixed-cutoff cell extension after integrating the angular variables.
The error estimate is on the weighted sum, so a fourth-row estimate after
symmetrization suffices. Bounds at a fixed cutoff can depend on the cutoff.
All convergence in this file is at a fixed radius. -/
structure Cutoff (R : ℝ) (z : ℕ → ℝ) (y : ℝ → ℝ) where
  cell : ℕ → ℕ → ℝ → ℝ
  limit : ℕ → ℝ → ℝ
  major : ℕ → ℝ → ℝ
  err : ℕ → ℝ
  small : Tendsto err atTop (𝓝 0)
  measurable : ∀ q i, AEStronglyMeasurable (cell q i) (volume.restrict (Ioc 0 (period R)))
  dom : ∀ q, IntegrableOn (major q) (Ioc 0 (period R))
  bound : ∀ q i, ∀ᵐ t ∂volume.restrict (Ioc 0 (period R)), ‖cell q i t‖ ≤ major q t
  fixed : ∀ q, ∀ᵐ t ∂volume.restrict (Ioc 0 (period R)),
    Tendsto (fun i => cell q i t) atTop (𝓝 (limit q t))
  finite : ∀ q, ∀ᶠ i in atTop,
    |z i - ∫ t in Ioc 0 (period R), cell q i t| ≤ err q
  continuum : ∀ q, IntegrableOn (limit q) (Ioc 0 (period R))
  target : IntegrableOn y (Ioc 0 (period R))
  tail : ∀ q, (∫ t in Ioc 0 (period R), |limit q t - y t|) ≤ err q

theorem Cutoff.converges {z : ℕ → ℝ} {y : ℝ → ℝ} (Q : Cutoff R z y) :
    Tendsto z atTop (𝓝 (∫ t in Ioc 0 (period R), y t)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hd : 0 < ε/3 := by positivity
  obtain ⟨q,hq⟩ := (Q.small.eventually (gt_mem_nhds hd)).exists
  have ht := tendsto_integral_of_dominated_convergence (Q.major q) (Q.measurable q)
    (Q.dom q) (Q.bound q) (Q.fixed q)
  have h₁ : |(∫ t in Ioc 0 (period R), Q.limit q t) - ∫ t in Ioc 0 (period R), y t| ≤
      Q.err q := by
    rw [← integral_sub (Q.continuum q) Q.target, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [Real.norm_eq_abs] using Q.tail q
  filter_upwards [Q.finite q, Metric.tendsto_nhds.mp ht _ hd] with i hi hi'
  rw [Real.dist_eq] at hi' ⊢
  refine lt_of_le_of_lt (abs_sub_le _ (∫ t in Ioc 0 (period R), Q.cell q i t) _) ?_
  linarith [abs_sub_le (∫ t in Ioc 0 (period R), Q.cell q i t)
    (∫ t in Ioc 0 (period R), Q.limit q t) (∫ t in Ioc 0 (period R), y t)]

/-- The four stable combinations. No field for either divergent fourth row
on its own is required. -/
def channel (K C : LocalRows) (k b : ℝ) : Fin 4 → ℝ :=
  ![-3*k*(C.γ-K.γ)^2, -b*(C.γ-K.γ), 12*k^2*(C.h-K.h-4*(C.γ-K.γ)*K.j),
    288*k^3*(K.t-C.t)]

theorem channel_sum (K C : LocalRows) (k b : ℝ) :
    ∑ j, channel K C k b j = scalarTransport K C k b := by
  simp [Fin.sum_univ_four,channel,scalarTransport]
  ring

def partialShift (D : Law) (j : Fin 4) := ∑ i, D.G.w i *
  channel (D.rows i) (graphRows D.G.w D.G.C i) (D.k i) (D.b i) j

theorem shift_sum (D : Law) : ∑ j, partialShift D j = D.shift := by
  unfold partialShift
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,channel_sum]
  rfl

/-- Limiting local K→C and E→C rows in one common exclusion convention.
C may depend on cylinder time. All terms are in cylinder volume. -/
def density (L : Lattices lam mu) (K : CylinderCurvatureKernelBounds F G R)
    (C : ℝ → LocalRows) (p a t : ℝ) (v : Bool) (j : Fin 4) :=
  area R * p^3 * (if v then
    channel (euclidean L G p) (C t) (lam*(a/p)) (dFlat lam mu (a/p)/2) j
    else channel (physicalRows F p) (C t) (lam*a/p) (exactChartB R lam mu K.BR1 K.JR1 p a) j)

def difference (L : Lattices lam mu) (K : CylinderCurvatureKernelBounds F G R)
    (U : Mask R w) (x : ℝ) (C : ℝ → LocalRows) (v : Bool) (j : Fin 4) (t : ℝ) :=
  density L K C (profile R t) (U.patch x t) t v j -
    density L K C (profile R t) (profile R t) t v j

theorem cancel (L : Lattices lam mu) (K : CylinderCurvatureKernelBounds F G R)
    (U : Mask R w) (hx : x ∈ Icc (1:ℝ) 5) (C : ℝ → LocalRows)
    {t : ℝ} (ht : t ∈ Ioc 0 (period R)) :
    (∑ j, difference L K U x C false j t) - (∑ j, difference L K U x C true j t) =
      U.curved (chartShift L K) x t := by
  have hr := zero_lt_one.trans_le K.hR
  have hp := zero_lt_one.trans_le (profile_mem hr (Ioc_subset_Icc_self ht)).1
  have ha := zero_lt_one.trans_le (U.patch_mem hr hx (Ioc_subset_Icc_self ht)).1
  simp only [difference,density,Bool.false_eq_true,ite_false,ite_true,Finset.sum_sub_distrib,
    ← Finset.mul_sum,channel_sum,Mask.curved]
  rw [← common_cancel L K (C t) hp ha,← common_cancel L K (C t) hp hp]
  ring

/-- Input on each graph is a sequence of ordinary cell extensions for
each of the four weighted rows, with a small integrated cutoff error.
The test minus base is taken before removing any cutoff. -/
def ScalarRows (L : Lattices lam mu) (K : CylinderCurvatureKernelBounds F G R)
    (U : Mask R w) (x : ℝ) (X Y : ℕ → Bool → Law) : Prop :=
  ∃ C : ℝ → LocalRows, ∀ v : Bool, ∀ j : Fin 4,
    Nonempty (Cutoff R (fun i =>
      partialShift ((if v then Y else X) i true) j -
        partialShift ((if v then Y else X) i false) j)
      (difference L K U x C v j))

theorem scalar_limit {L : Lattices lam mu} {K : CylinderCurvatureKernelBounds F G R}
    {U : Mask R w} {X Y : ℕ → Bool → Law} (hx : x ∈ Icc (1:ℝ) 5)
    (P : ScalarRows L K U x X Y) :
    Tendsto (fun i => ((X i true).shift - (X i false).shift) -
      ((Y i true).shift - (Y i false).shift)) atTop
      (𝓝 (∫ t in Ioc 0 (period R), U.curved (chartShift L K) x t)) := by
  obtain ⟨C,h⟩ := P
  have ht (v : Bool) :
      Tendsto (fun i => (((if v then Y else X) i true).shift -
        ((if v then Y else X) i false).shift)) atTop
        (𝓝 (∫ t in Ioc 0 (period R), ∑ j, difference L K U x C v j t)) := by
    rw [integral_finsetSum _ (fun j _ => (h v j).some.target)]
    have hs := tendsto_finsetSum Finset.univ (fun j _ => (h v j).some.converges)
    simpa only [Finset.sum_sub_distrib,shift_sum] using hs
  have hc := integral_congr_ae (μ := volume.restrict (Ioc 0 (period R)))
    (f := fun t => (∑ j, difference L K U x C false j t) -
      (∑ j, difference L K U x C true j t))
    (g := U.curved (chartShift L K) x)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact cancel L K U hx C ht)
  have hi (v) : IntegrableOn (fun t => ∑ j, difference L K U x C v j t) (Ioc 0 (period R)) :=
    integrable_finsetSum _ (fun j _ => (h v j).some.target)
  rw [← hc,integral_sub (hi false) (hi true)]
  exact (ht false).sub (ht true)

end Ordered.Profile
