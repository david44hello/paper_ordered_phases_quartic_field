-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatAverage
public import Ordered.Proofs.LatitudeRingHeatNorm

/-! The directed family of ring meshes and the limits of the cell centers on the coordinate box. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace Ordered.Charts.RingHeat
open Latitude AxisCells

/-- Counts of latitudes, longitudes and time steps. -/
abbrev Counts := {p : ℕ × ℕ × ℕ // 2 ≤ p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2}

instance (p : Counts) : NeZero p.1.1 := ⟨by have := p.2.1; omega⟩
instance (p : Counts) : NeZero p.1.2.1 := ⟨p.2.2.1.ne'⟩
instance (p : Counts) : NeZero p.1.2.2 := ⟨p.2.2.2.ne'⟩

/-- All three counts go to infinity. -/
def fine : Filter Counts := comap Subtype.val atTop

instance : fine.IsCountablyGenerated := by unfold fine; infer_instance

theorem fine_iff {β : Type*} {l : Filter β} {p : β → Counts} :
    Tendsto p l fine ↔ Tendsto (fun r => (p r).1.1) l atTop ∧
      Tendsto (fun r => (p r).1.2.1) l atTop ∧ Tendsto (fun r => (p r).1.2.2) l atTop := by
  unfold fine
  rw [tendsto_comap_iff, ← prod_atTop_atTop_eq, tendsto_prod_iff', ← prod_atTop_atTop_eq,
    tendsto_prod_iff']
  rfl

def diagonal (r : ℕ) : Counts := ⟨(r+2,r+2,r+2), by constructor <;> [skip; constructor] <;> simp⟩

theorem diagonal_fine : Tendsto diagonal atTop fine :=
  fine_iff.mpr ⟨tendsto_add_atTop_nat 2, tendsto_add_atTop_nat 2, tendsto_add_atTop_nat 2⟩

instance : fine.NeBot := diagonal_fine.neBot

variable (P : Physical)

/-- Physical coordinates of the center of a cell. -/
def center {n m N : ℕ} (x : Ring n m N) : Coordinates :=
  (P.instant x.1, x.2.1.val * width P.R n + width P.R n / 2, x.2.2.val * longitude m)

def base (x : Coordinates) : Coordinates :=
  (rep P.period x.1, rep P.latLength x.2.1, rep (2*π) x.2.2)

abbrev siteAt (p : Counts) (x : Coordinates) : Ring p.1.1 p.1.2.1 p.1.2.2 :=
  P.label p.1.1 p.1.2.1 p.1.2.2 x

theorem band_close {T : ℝ} (hT : 0 < T) (n : ℕ) [NeZero n] (x : ℝ) :
    |((band T n x).val * (T/n) + T/n/2) - rep T x| ≤ T/n := by
  have hr := rep_mem hT x
  have he : band T n (rep T x) = band T n x := by
    unfold band
    rw [rep_eq hr]
  have h := (band_cell (N := n) hT (band T n x)).subset ⟨he, hr⟩
  have hd := (AxisCells.step hT n).1
  rw [abs_le]
  constructor <;> nlinarith [h.1, h.2]

theorem center_tendsto (x : Coordinates) :
    Tendsto (fun p => center P (siteAt P p x)) fine (𝓝 (base P x)) := by
  apply tendsto_of_seq_tendsto
  intro p hp
  obtain ⟨hn,hm,hN⟩ := fine_iff.mp hp
  refine (center_limit P.period_pos hN x.1).prodMk_nhds (Tendsto.prodMk_nhds ?_
    (center_limit (T := 2*π) (by positivity) hm x.2.2))
  have hw : Tendsto (fun r => P.latLength / ((p r).1.1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat P.latLength).comp hn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun r => band_close P.latLength_pos _ _) hw

theorem steps_small {η : ℝ} (hη : 0 < η) : ∀ᶠ p : Counts in fine,
    P.dt p.1.2.2 ≤ η ∧ width P.R p.1.1 ≤ η ∧ longitude p.1.2.1 ≤ η := by
  have h := fine_iff.mp (tendsto_id (α := Counts) (x := fine))
  have h1 := (tendsto_const_div_atTop_nhds_zero_nat P.period).comp h.2.2
  have h2 := (tendsto_const_div_atTop_nhds_zero_nat P.latLength).comp h.1
  have h3 := (tendsto_const_div_atTop_nhds_zero_nat (2*π)).comp h.2.1
  filter_upwards [h1.eventually (ge_mem_nhds hη), h2.eventually (ge_mem_nhds hη),
    h3.eventually (ge_mem_nhds hη)] with p a b c
  exact ⟨a,b,c⟩

/-- The fixed coarse partition of the box. -/
def coarse (η : ℝ) (x : Coordinates) : ℕ × ℕ × ℕ :=
  (⌊(base P x).1/η⌋₊, ⌊(base P x).2.1/η⌋₊, ⌊(base P x).2.2/η⌋₊)

theorem base_meas : Measurable (base P) :=
  ((rep_measurable _).comp measurable_fst).prodMk
    (((rep_measurable _).comp measurable_snd.fst).prodMk
      ((rep_measurable _).comp measurable_snd.snd))

theorem coarse_meas (η : ℝ) : Measurable (coarse P η) := by
  have h := base_meas P
  exact (Nat.measurable_floor.comp (h.fst.div_const η)).prodMk
    ((Nat.measurable_floor.comp (h.snd.fst.div_const η)).prodMk
      (Nat.measurable_floor.comp (h.snd.snd.div_const η)))

theorem floor_stable {β : Type*} {l : Filter β} {y : β → ℝ} {z η : ℝ} (hη : 0 < η) (hz : 0 ≤ z)
    (hy : Tendsto y l (𝓝 z)) (hn : ∀ k : ℕ, z/η ≠ k) : ∀ᶠ r in l, ⌊y r/η⌋₊ = ⌊z/η⌋₊ := by
  have h1 : (⌊z/η⌋₊ : ℝ) < z/η :=
    lt_of_le_of_ne (Nat.floor_le (div_nonneg hz hη.le)) (hn _).symm
  have h2 := Nat.lt_floor_add_one (z/η)
  filter_upwards [(hy.div_const η).eventually (Ioo_mem_nhds h1 h2)] with r hr
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hr.1.le)).mpr ⟨hr.1.le,hr.2⟩

theorem weighted_generic (T : ℝ) (f : ℝ → ℝ) (η : ℝ) (hη : 0 < η) :
    ∀ᵐ t ∂weighted T f, ∀ k : ℕ, rep T t/η ≠ k := by
  unfold weighted
  rw [ae_restrict_iff' measurableSet_Ico]
  apply (withDensity_absolutelyContinuous volume _).ae_le
  have hc : (range fun k : ℕ => (k : ℝ) * η).Countable := countable_range _
  filter_upwards [hc.ae_notMem volume] with t ht hm k hk
  rw [rep_eq hm, div_eq_iff hη.ne'] at hk
  exact ht ⟨k, hk.symm⟩

variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

abbrev vol := P.coordMeasure (P.smoothFactor ℓ hℓ hT)

theorem ae_axes {p q r : ℝ → Prop} (h1 : ∀ᵐ t ∂P.clockMeasure (P.smoothFactor ℓ hℓ hT), p t)
    (h2 : ∀ᵐ t ∂P.latMeasure, q t) (h3 : ∀ᵐ t ∂Physical.lonMeasure, r t) :
    ∀ᵐ x ∂vol P hℓ hT, p x.1 ∧ q x.2.1 ∧ r x.2.2 := by
  have a1 := Measure.quasiMeasurePreserving_fst (μ := P.clockMeasure (P.smoothFactor ℓ hℓ hT))
    (ν := P.latMeasure.prod Physical.lonMeasure) |>.ae h1
  have a2 := Measure.quasiMeasurePreserving_snd (μ := P.clockMeasure (P.smoothFactor ℓ hℓ hT))
    (ν := P.latMeasure.prod Physical.lonMeasure) |>.ae
      ((Measure.quasiMeasurePreserving_fst (μ := P.latMeasure) (ν := Physical.lonMeasure)).ae h2)
  have a3 := Measure.quasiMeasurePreserving_snd (μ := P.clockMeasure (P.smoothFactor ℓ hℓ hT))
    (ν := P.latMeasure.prod Physical.lonMeasure) |>.ae
      ((Measure.quasiMeasurePreserving_snd (μ := P.latMeasure) (ν := Physical.lonMeasure)).ae h3)
  filter_upwards [a1,a2,a3] with x b1 b2 b3
  exact ⟨b1,b2,b3⟩

/-- Off the block boundaries a fine cell center lies in the coarse block of the point. -/
theorem cell_eventually {η : ℝ} (hη : 0 < η) : ∀ᵐ x ∂vol P hℓ hT, ∀ᶠ p in fine,
    cell P η (siteAt P p x) = coarse P η x := by
  filter_upwards [ae_axes P hℓ hT (weighted_generic _ _ η hη) (weighted_generic _ _ η hη)
    (weighted_generic _ _ η hη)] with x hx
  have hc := center_tendsto P x
  have h1 := floor_stable hη (rep_mem P.period_pos x.1).1
    ((continuous_fst.tendsto _).comp hc) hx.1
  have h2 := floor_stable hη (rep_mem P.latLength_pos x.2.1).1
    (((continuous_fst.comp continuous_snd).tendsto _).comp hc) hx.2.1
  have h3 := floor_stable hη (rep_mem (T := 2*π) (by positivity) x.2.2).1
    (((continuous_snd.comp continuous_snd).tendsto _).comp hc) hx.2.2
  filter_upwards [h1,h2,h3] with p e1 e2 e3
  simp only [cell, coarse, tickBlock, rowBlock, lonBlock, add_zero, Prod.mk.injEq]
  exact ⟨e1,e2,e3⟩

theorem density_tendsto (x : Coordinates) : Tendsto (fun p : Counts =>
    (P.partition hℓ hT p.1.1 p.1.2.1 p.1.2.2).density (siteAt P p x)) fine (𝓝 1) := by
  apply tendsto_of_seq_tendsto
  intro p hp
  exact P.partition_density hℓ hT (n' := fun r => (p r).1.1) (m' := fun r => (p r).1.2.1)
    (N' := fun r => (p r).1.2.2) (fine_iff.mp hp).2.2 x

end Ordered.Charts.RingHeat
end
