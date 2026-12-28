-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarFold
public import Ordered.Proofs.ProfileBuiltRingScalar
public import Ordered.Proofs.ProfileBuiltScalarValues
public import Ordered.Proofs.ProfileBuiltRows

/-! The difference of the scalar shifts of test and base converges on each of the two graphs, with regular values of one common resolvent. The limits differ by the chart shift. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField FiniteParts.Flux Charts Annular

variable {lam mu : ℝ} {R b : ℝ} {B : Budget} (hB : withConstants B = B) (cylinder : Cylinder R)
    (hl : 0 < lam) {v : E} (e : Motion.Axes v) (hb : 0 < b) (hb' : 4 ≤ b) (hR : 8 ≤ R)
    {n m : ℕ → ℕ} (hn : ∀ i, 2 ≤ n i) (hn' : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 5)
    (hax : Tendsto a atTop (𝓝 x))
    (Z : Grids B R lam hb a)
    (hZ : ∀ i, Z.P i = graph (cylinder.forBudget B hB) (hn i) hl mu (m i))
    (hZ' : ∀ i, RingLaw (P := ⟨R,lam,mu,(cylinder.forBudget B hB).K.BR1,
      (cylinder.forBudget B hB).K.JR1,(cylinder.forBudget B hB).K.hR,hl⟩) (Z.Q i))
    (S : (metric (cylinder.forBudget B hB) hl mu).HeatFamily
      (factor (metric (cylinder.forBudget B hB) hl mu)))
    (hS : (metric (cylinder.forBudget B hB) hl mu).RingLimit width_pos (width_small _) S)

section Ring
include hb' hR hn' hm hx hax hZ hZ' hS

/-- The ring graph. The line rows are converted to the common volume, and the odd
part of the conversion cancels in pairs. -/
theorem scalar_ring : ∃ d H T : Coordinates → ℝ,
    RingValues (metric (cylinder.forBudget B hB) hl mu) e S cylinder.K
      (busy (metric (cylinder.forBudget B hB) hl mu) hb) d H T ∧
    Integrable (ringDensity (cylinder.forBudget B hB) hl hb x mu d H T)
      ((metric (cylinder.forBudget B hB) hl mu).coordMeasure (factor _)) ∧
    Tendsto (fun i => (Z.KLaw ha i true).shift - (Z.KLaw ha i false).shift) atTop
      (𝓝 (∫ y, ringDensity (cylinder.forBudget B hB) hl hb x mu d H T y
        ∂(metric (cylinder.forBudget B hB) hl mu).coordMeasure (factor _))) := by
  exact ring_scalar hB cylinder hl e hb hb' hn hn' hm ha hx hax Z hZ hZ' S hS

end Ring

section Folded
variable {n₀ : ℕ} {c : ℝ}
    (Y : ∀ i, (metric (cylinder.forBudget B hB) hl mu).Folded e
      (factor (metric (cylinder.forBudget B hB) hl mu)) (i+n₀+1) c)
    (C : ℕ → Cartesian R lam mu)
    (hC : ∀ i, FoldedLaw (metric (cylinder.forBudget B hB) hl mu) e (Y i) (C i))
include hb' hR hx hax hS hC

/-- The folded graph. The factor is exact near the changed points, so there is no
conversion. -/
theorem scalar_folded : ∃ d H T : Coordinates → ℝ,
    FlatValues (metric (cylinder.forBudget B hB) hl mu) e S
      (busy (metric (cylinder.forBudget B hB) hl mu) hb) d H T ∧
    Integrable (flatDensity (cylinder.forBudget B hB) hl hb x mu d H T)
      ((metric (cylinder.forBudget B hB) hl mu).coordMeasure (factor _)) ∧
    Tendsto (fun i => ((C i).law (ramp R hb) (ha i) true).shift -
        ((C i).law (ramp R hb) (ha i) false).shift) atTop
      (𝓝 (∫ y, flatDensity (cylinder.forBudget B hB) hl hb x mu d H T y
        ∂(metric (cylinder.forBudget B hB) hl mu).coordMeasure (factor _))) := by
  exact scalarFold_main hB cylinder hl e hb hb' hR ha hx hax S hS Y C hC

omit hS in
include hn' hm hZ hZ' in
/-- The scalar shifts of the two graphs differ in the limit by the chart shift. This combines the two graph limits and the identity of their densities. -/
theorem scalar_shift (L : Lattices lam mu) (hL : FlatRows L.h L.tri) :
    Tendsto (fun i => ((Z.KLaw ha i true).shift - (Z.KLaw ha i false).shift) -
      (((C i).law (ramp R hb) (ha i) true).shift - ((C i).law (ramp R hb) (ha i) false).shift))
    atTop (𝓝 (∫ t in Ioc 0 (period R),
      (ramp R hb).curved (chartShift L (cylinder.forBudget B hB).K) x t)) := by
  let J := cylinder.forBudget B hB
  let P := metric J hl mu
  have hJ : ScalarBase J.K cylinder.K := scalar_base hB cylinder
  obtain ⟨S,hS⟩ := P.exists_heat width_pos (width_small P)
  obtain ⟨d,H,T,h,hi,hs⟩ := scalar_ring hB cylinder hl e hb hb' hR hn hn' hm ha hx hax Z hZ hZ' S hS
  obtain ⟨d',H',T',h',hi',hs'⟩ := scalar_folded hB cylinder hl e hb hb' hR ha hx hax S hS Y C hC
  have hd := scalar_identity J hl hb hb' hR hx hJ e hL hS h h'
  have hr : 0 < R := P.radius_pos
  let F := factor P
  let φ : ℝ → ℝ := fun t => chartShift L J.K (profile R t) ((ramp R hb).patch x t) -
    chartShift L J.K (profile R t) (profile R t)
  have hq : ∀ t ∈ Ioc 0 (period R), area R * (F.f t^3 * φ t) =
      (ramp R hb).curved (chartShift L J.K) x t := by
    intro t ht
    by_cases hc : (ramp R hb).χ t = 0
    · have he : (ramp R hb).patch x t = profile R t := by rw [Mask.patch,hc,zero_mul,add_zero]
      simp only [φ,Mask.curved,he,sub_self,mul_zero]
    · have hf' : F.f t = profile R t := busy_factor P hb hb' (Ioc_subset_Icc_self ht) hc
      rw [hf',Mask.curved,mul_assoc]
  have hφ : IntegrableOn (fun t => F.f t^3 * φ t) (Ioc 0 (period R)) := by
    have hI : IntegrableOn (fun t => (area R)⁻¹ * (ramp R hb).curved (chartShift L J.K) x t)
        (Ioc 0 (period R)) := (shift_integrable L J.K (ramp R hb) hx).const_mul (area R)⁻¹
    refine IntegrableOn.congr_fun hI (fun t ht => ?_) measurableSet_Ioc
    have hA : area R ≠ 0 := by unfold area; positivity
    rw [← hq t ht,inv_mul_cancel_left₀ hA]
  have hv := scalar_clock J hl e hφ
  have he : (∫ y, ringDensity J hl hb x mu d H T y ∂P.coordMeasure F) -
      ∫ y, flatDensity J hl hb x mu d' H' T' y ∂P.coordMeasure F =
      ∫ t in Ioc 0 (period R), (ramp R hb).curved (chartShift L J.K) x t := by
    rw [← integral_sub hi hi',← setIntegral_congr_fun measurableSet_Ioc hq]
    exact (integral_congr_ae hd).trans hv
  rw [← he]
  exact hs.sub hs'

end Folded

end Ordered.Profile.Built
end
