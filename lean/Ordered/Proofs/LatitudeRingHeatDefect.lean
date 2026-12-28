-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatSites
public import Ordered.Proofs.LatitudeRingHeatFlow
public import Mathlib.CategoryTheory.Countable

/-! Coarse step functions on the coordinate box and the vanishing defect between coarse and fine labels. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace Ordered.Charts.RingHeat
open Latitude AxisCells

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

abbrev ringMesh (p : Counts) : Mesh (Ring p.1.1 p.1.2.1 p.1.2.2) :=
  (P.ringModel (P.smoothFactor ℓ hℓ hT) p.1.1 p.1.2.1 p.1.2.2).mesh

abbrev ringCells (p : Counts) : Cells (vol P hℓ hT) (ringMesh P hℓ hT p) :=
  P.partition hℓ hT p.1.1 p.1.2.1 p.1.2.2

theorem ringValid (p : Counts) : (ringMesh P hℓ hT p).Valid :=
  (P.ringModel (P.smoothFactor ℓ hℓ hT) p.1.1 p.1.2.1 p.1.2.2).ok

theorem mesh_sq (p : Counts) (u : Ring p.1.1 p.1.2.1 p.1.2.2 → ℝ) :
    (ringMesh P hℓ hT p).L2sq u ≤ 25^3 * (P.ring p.1.1 p.1.2.1 p.1.2.2).L2sq u :=
  ((P.ring_valid p.1.1 p.1.2.1 p.1.2.2).mass_change zero_le_one
    (f := fun x => (P.smoothFactor ℓ hℓ hT).f (P.instant x.1))
    (fun _ => P.smooth_bounds hℓ hT _) (fun _ => sq_nonneg _)).2

theorem mesh_energy (p : Counts) (u : Ring p.1.1 p.1.2.1 p.1.2.2 → ℝ) :
    (P.ring p.1.1 p.1.2.1 p.1.2.2).energy u ≤ (ringMesh P hℓ hT p).energy u := by
  have h := ((P.ring_valid p.1.1 p.1.2.1 p.1.2.2).energy_change zero_le_one
    (show (0:ℝ) ≤ 25 by norm_num) (f := fun x => (P.smoothFactor ℓ hℓ hT).f (P.instant x.1))
    (fun _ => P.smooth_bounds hℓ hT _) u).1
  rwa [one_mul] at h

theorem discrete_meas {β : Type*} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X} {G : Mesh ι} (Q : Cells μ G)
    (f : ι → β) : Measurable fun x => f (Q.site x) := by
  apply measurable_to_countable'
  intro z
  have he : (fun x => f (Q.site x)) ⁻¹' {z} = ⋃ i ∈ {i : ι | f i = z}, {x | Q.site x = i} := by
    ext x; simp
  rw [he]
  exact MeasurableSet.biUnion (Set.to_countable _) fun i _ => Q.measurable i

/-- Defect of the coarse label and of the density factor at one point. -/
def defect (η : ℝ) (p : Counts) (x : Coordinates) : ℝ :=
  |√((ringCells P hℓ hT p).density (siteAt P p x)) - 1| +
    2 * {x | cell P η (siteAt P p x) ≠ coarse P η x}.indicator (fun _ => 1) x

theorem defect_nn (η : ℝ) (p : Counts) (x : Coordinates) : 0 ≤ defect P hℓ hT η p x :=
  add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (indicator_nonneg (fun _ _ => zero_le_one) _))

theorem defect_le (η : ℝ) (p : Counts) (x : Coordinates) : defect P hℓ hT η p x ≤ 25^3 + 3 := by
  have h1 := (P.partition_bounds hℓ hT (n := p.1.1) (m := p.1.2.1) (N := p.1.2.2) (siteAt P p x)).2
  have h2 : √((ringCells P hℓ hT p).density (siteAt P p x)) ≤ 25^3 :=
    (sqrt_le_sqrt h1).trans (sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have h3 : {x | cell P η (siteAt P p x) ≠ coarse P η x}.indicator (fun _ => (1:ℝ)) x ≤ 1 :=
    indicator_le_self' (fun _ _ => zero_le_one) x
  have h4 := sqrt_nonneg ((ringCells P hℓ hT p).density (siteAt P p x))
  have h5 : |√((ringCells P hℓ hT p).density (siteAt P p x)) - 1| ≤ 25^3 + 1 := by
    rw [abs_le]; constructor <;> linarith
  unfold defect
  linarith

theorem defect_meas (η : ℝ) (p : Counts) : Measurable (defect P hℓ hT η p) := by
  have h1 := (ringCells P hℓ hT p).step
    (fun i => |√((ringCells P hℓ hT p).density i) - 1|)
  have h2 : MeasurableSet {x | cell P η (siteAt P p x) ≠ coarse P η x} :=
    (measurableSet_eq_fun (discrete_meas (ringCells P hℓ hT p) (cell P η))
      (coarse_meas P η)).compl
  exact h1.add ((measurable_const.indicator h2).const_mul 2)

theorem defect_limit {η : ℝ} (hη : 0 < η) :
    Tendsto (fun p => ∫ x, defect P hℓ hT η p x ^ 2 ∂vol P hℓ hT) fine (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := vol P hℓ hT)
    (l := fine) (F := fun p x => defect P hℓ hT η p x ^ 2) (f := fun _ => 0)
    (fun _ => (25^3+3)^2)
    (Eventually.of_forall fun p => ((defect_meas P hℓ hT η p).pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun p => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (defect_nn P hℓ hT η p x) (defect_le P hℓ hT η p x) 2)
    (integrable_const _) (by
      filter_upwards [cell_eventually P hℓ hT hη] with x hx
      have h1 : Tendsto (fun p => |√((ringCells P hℓ hT p).density (siteAt P p x)) - 1|)
          fine (𝓝 0) := by
        have := (((density_tendsto P hℓ hT x).sqrt).sub_const 1).abs
        simpa using this
      have h2 := h1.pow 2
      rw [zero_pow two_ne_zero] at h2
      refine h2.congr' ?_
      filter_upwards [hx] with p hp
      simp [defect, hp])
  simpa using h

section Coarse
variable (η : ℝ)

/-- The finitely many coarse labels. -/
def labels : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (⌊P.period/η⌋₊+1) ×ˢ (Finset.range (⌊P.latLength/η⌋₊+1) ×ˢ
    Finset.range (⌊2*π/η⌋₊+1))

variable {η}

theorem coarse_mem (hη : 0 < η) (x : Coordinates) : coarse P η x ∈ labels P η := by
  have h {T : ℝ} (hT : 0 < T) (t : ℝ) : ⌊rep T t/η⌋₊ ∈ Finset.range (⌊T/η⌋₊+1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right (rep_mem hT t).2.le hη.le)
  exact Finset.mem_product.mpr ⟨h P.period_pos _, Finset.mem_product.mpr
    ⟨h P.latLength_pos _, h (by positivity) _⟩⟩

theorem step_coarse_mem (v : ℕ × ℕ × ℕ → ℝ) (hη : 0 < η) :
    MemLp (fun x => v (coarse P η x)) 2 (vol P hℓ hT) := by
  refine MemLp.of_bound ((measurable_of_countable v).comp (coarse_meas P η)).aestronglyMeasurable
    (∑ z ∈ labels P η, ‖v z‖) (ae_of_all _ fun x => ?_)
  exact Finset.single_le_sum (f := fun z => ‖v z‖) (fun _ _ => norm_nonneg _) (coarse_mem P hη x)

def tile (hη : 0 < η) (z : labels P η) : Space (vol P hℓ hT) :=
  (step_coarse_mem P hℓ hT (fun y => if y = z.1 then 1 else 0) hη).toLp _

def tiles (hη : 0 < η) : Submodule ℝ (Space (vol P hℓ hT)) :=
  Submodule.span ℝ (range (tile P hℓ hT hη))

instance (hη : 0 < η) : FiniteDimensional ℝ (tiles P hℓ hT hη) :=
  FiniteDimensional.span_of_finite ℝ (finite_range _)

theorem step_tiles (hη : 0 < η) (v : ℕ × ℕ × ℕ → ℝ) :
    (step_coarse_mem P hℓ hT v hη).toLp _ ∈ tiles P hℓ hT hη := by
  have he : (step_coarse_mem P hℓ hT v hη).toLp _ =
      ∑ z : labels P η, v z.1 • tile P hℓ hT hη z := by
    apply Lp.ext
    have h1 : ⇑(∑ z : labels P η, v z.1 • tile P hℓ hT hη z) =ᵐ[vol P hℓ hT]
        fun x => ∑ z : labels P η, (v z.1 • tile P hℓ hT hη z) x := by
      have := Lp.coeFn_finsetSum (Finset.univ) (fun z : labels P η => v z.1 • tile P hℓ hT hη z)
      filter_upwards [this] with x hx
      rw [hx, Finset.sum_apply]
    have h2 : ∀ᵐ x ∂vol P hℓ hT, ∀ z : labels P η, (v z.1 • tile P hℓ hT hη z) x =
        v z.1 * (if coarse P η x = z.1 then 1 else 0) := by
      rw [ae_all_iff]
      intro z
      filter_upwards [Lp.coeFn_smul (v z.1) (tile P hℓ hT hη z),
        (step_coarse_mem P hℓ hT (fun y => if y = z.1 then 1 else 0) hη).coeFn_toLp] with x a b
      rw [a, Pi.smul_apply, smul_eq_mul]
      congr 1
    filter_upwards [(step_coarse_mem P hℓ hT v hη).coeFn_toLp, h1, h2] with x a b c
    rw [a, b]
    simp only [c]
    rw [Finset.sum_eq_single ⟨coarse P η x, coarse_mem P hη x⟩]
    · simp
    · intro z _ hz
      have : coarse P η x ≠ z.1 := fun e => hz (Subtype.ext e.symm)
      simp [this]
    · simp
  rw [he]
  exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z,rfl⟩)

end Coarse

end Ordered.Charts.RingHeat
end
