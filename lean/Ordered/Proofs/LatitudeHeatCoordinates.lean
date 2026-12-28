-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatMass
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Common coordinate space for the physical product mesh
The measure on
time, meridian distance and longitude is supported on the half-open
coordinate box. The two poles and the cuts carry zero measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Topology

namespace Ordered.Charts

abbrev Coordinates := ℝ × ℝ × ℝ

namespace Factor

variable {P : Physical} (F : Factor P)

def volumeFactor (t : ℝ) := F.f t ^ 3

theorem volume_continuous : Continuous F.volumeFactor :=
  (F.continuous.pow 2).pow 3

theorem volume_periodic : Function.Periodic F.volumeFactor P.period := by
  intro t
  simp only [volumeFactor, f]
  rw [F.periodic t]

end Factor

namespace Physical

open AxisCells

variable (P : Physical)

def latLength := π * P.R
def meridianDensity (x : ℝ) := P.R * sin (x / P.R)

theorem latLength_pos : 0 < P.latLength := mul_pos pi_pos P.radius_pos
theorem meridian_cont : Continuous P.meridianDensity := by unfold meridianDensity; fun_prop

theorem meridian_nn (x : ℝ) (hx : x ∈ Ico 0 P.latLength) : 0 ≤ P.meridianDensity x := by
  have hr := P.radius_pos
  exact mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi (div_nonneg hx.1 hr.le)
    ((div_le_iff₀ hr).mpr hx.2.le))

def latMeasure := weighted P.latLength P.meridianDensity
def lonMeasure := weighted (2*π) (fun _ => 1)
def clockMeasure (F : Factor P) := weighted P.period F.volumeFactor
def coordMeasure (F : Factor P) := (P.clockMeasure F).prod (P.latMeasure.prod lonMeasure)

instance lat_finite : IsFiniteMeasure P.latMeasure := weighted_finite P.meridian_cont _
instance lon_finite : IsFiniteMeasure lonMeasure := weighted_finite continuous_const _
instance clock_finite (F : Factor P) : IsFiniteMeasure (P.clockMeasure F) :=
  weighted_finite F.volume_continuous _
instance coord_finite (F : Factor P) : IsFiniteMeasure (P.coordMeasure F) := by
  unfold coordMeasure
  infer_instance

def label (n m N : ℕ) [NeZero n] (x : Coordinates) : ZMod N × Latitude.Sites n m :=
  (tick P.period N x.1,band P.latLength n x.2.1,tick (2*π) m x.2.2)

def clock (x : Coordinates) := rep P.period x.1

variable {n m N : ℕ} [NeZero n] [NeZero m] [NeZero N]

theorem lat_mass (i : Fin n) :
    P.latMeasure.real {x | band P.latLength n x = i} = Latitude.weight P.R i := by
  rw [latMeasure, weighted_mass P.meridian_cont P.meridian_nn (band_measurable ..),
    band_cell P.latLength_pos, integral_Ico_eq_integral_Ioc,
    ← Latitude.weight_integral P.radius_pos]
  have hp : 0 < Latitude.width P.R n := div_pos P.latLength_pos (Nat.cast_pos.mpr (NeZero.pos n))
  rw [intervalIntegral.integral_of_le (by linarith)]
  rfl

theorem lon_mass (j : ZMod m) :
    lonMeasure.real {x | tick (2*π) m x = j} = Latitude.longitude m :=
  uniform_mass (by positivity) j

omit [NeZero m] [NeZero N] in
theorem label_set (i : ZMod N × Latitude.Sites n m) :
    {x | P.label n m N x = i} =
      {t | tick P.period N t = i.1} ×ˢ
        ({s | band P.latLength n s = i.2.1} ×ˢ {θ | tick (2*π) m θ = i.2.2}) := by
  rcases i with ⟨a,b,c⟩
  ext x
  simp only [label, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_prod]

omit [NeZero m] [NeZero N] in
theorem label_meas (i : ZMod N × Latitude.Sites n m) :
    MeasurableSet {x | P.label n m N x = i} := by
  rw [P.label_set]
  exact (tick_measurable ..).prod ((band_measurable ..).prod (tick_measurable ..))

theorem coord_mass (F : Factor P) (i : ZMod N × Latitude.Sites n m) :
    (P.coordMeasure F).real {x | P.label n m N x = i} =
      mass P.period F.volumeFactor i.1 * (Latitude.sphere P.R n m).w i.2 := by
  rw [P.label_set, coordMeasure, measureReal_prod_prod, measureReal_prod_prod, P.lat_mass, lon_mass,
    mul_comm (Latitude.weight ..)]
  rfl

variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem volume_bounds (x : ℝ) :
    1 ≤ (P.smoothFactor ℓ hℓ hT).volumeFactor x ∧
      (P.smoothFactor ℓ hℓ hT).volumeFactor x ≤ (25:ℝ)^3 :=
  ⟨one_le_pow₀ (P.smooth_bounds hℓ hT x).1, pow_le_pow_left₀
    ((P.smoothFactor ℓ hℓ hT).positive x).le (P.smooth_bounds hℓ hT x).2 3⟩

/-- The exact cell partition used by the heat embeddings. -/
def partition (n m N : ℕ) [NeZero n] [NeZero m] [NeZero N] :
    Cells (P.coordMeasure (P.smoothFactor ℓ hℓ hT))
      (P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).mesh where
  site := P.label n m N
  measurable := P.label_meas
  density i := ratio P.period (P.smoothFactor ℓ hℓ hT).volumeFactor i.1
  mass i := by
    let F := P.smoothFactor ℓ hℓ hT
    rw [P.coord_mass, ← mul_assoc, ratio_mass P.period_pos F.volume_continuous (P.volume_bounds hℓ hT)]
    change F.volumeFactor (P.instant i.1) * (P.dt N * _) =
      (P.dt N * F.volumeFactor (P.instant i.1)) * _
    ring

theorem partition_bounds (i : ZMod N × Latitude.Sites n m) :
    1 ≤ 25^3 * (P.partition hℓ hT n m N).density i ∧
      (P.partition hℓ hT n m N).density i ≤ 25^3 :=
  ratio_bounds P.period_pos (P.smoothFactor ℓ hℓ hT).volume_continuous
    (P.volume_bounds hℓ hT) i.1

omit [NeZero n] [NeZero m] [NeZero N] in
theorem density_uniform {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ (n m : ℕ) [NeZero n] [NeZero m] [NeZero k],
      ∀ i, |(P.partition hℓ hT n m k).density i - 1| < δ := by
  let F := P.smoothFactor ℓ hℓ hT
  filter_upwards [ratio_limit P.period_pos F.volume_continuous (P.volume_bounds hℓ hT)
    F.volume_periodic hδ] with k hk
  intro n m _ _ _ i
  exact hk _ i.1

theorem partition_density {n' m' N' : ℕ → ℕ} [∀ r, NeZero (n' r)] [∀ r, NeZero (m' r)]
    [∀ r, NeZero (N' r)] (hN : Tendsto N' atTop atTop) (x : Coordinates) :
    Tendsto (fun r => (P.partition hℓ hT (n' r) (m' r) (N' r)).density
      (P.label (n' r) (m' r) (N' r) x)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [hN.eventually (P.density_uniform hℓ hT hδ)] with r hr
  rw [Real.dist_eq]
  exact hr _ _ _

theorem sampled_time {n' m' N' : ℕ → ℕ} [∀ r, NeZero (n' r)] [∀ r, NeZero (N' r)]
    (hN : Tendsto N' atTop atTop) (x : Coordinates) :
    Tendsto (fun r => P.instant (P.label (n' r) (m' r) (N' r) x).1)
      atTop (𝓝 (P.clock x)) :=
  center_limit P.period_pos hN x.1

end Physical

end Ordered.Charts
