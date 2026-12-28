-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesVaryingGas
public import Ordered.Proofs.RingModesObservations
public import Ordered.Proofs.TruePairSmear

/-! Read the full finite longitude field against a bounded label probe. Cell integrals give the graph-volume test without point sampling the probe. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal) (w : Bool)
    {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N)

variable (g : Grid b R) [NeZero g.N] (p : Probe (Labels n b))

def probeVector (i : IndexAt n g) :=
  (P.volumeCell g i)⁻¹ * ∫ y in cellSet g i, p.read y ∂P.labels

theorem probe_sum (x : IndexAt n g → ℝ) :
    (∫ y, p.read y * x (label g g.N y) ∂P.labels) =
      TruePair.smear (P.volumeCell g) (P.probeVector g p) x := by
  have hi : Integrable p.read P.labels := Integrable.of_bound p.meas.aestronglyMeasurable
    p.cap (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact p.bound y)
  have he (y : Labels n b) :
      p.read y * x (label g g.N y) = ∑ i, (cellSet g i).indicator p.read y * x i := by
    rw [Finset.sum_eq_single (label g g.N y)]
    · rw [Set.indicator_of_mem (show y ∈ cellSet g (label g g.N y) from rfl)]
    · intro i _ hi'
      rw [Set.indicator_of_notMem (show y ∉ cellSet g i from Ne.symm hi'),zero_mul]
    · simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (hi.indicator (P.cellSet_meas g i)).mul_const (x i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const,integral_indicator (P.cellSet_meas g i),probeVector,
    mul_inv_cancel_left₀ (P.volume_positive g i).ne']

theorem grid_read (i : ℕ) (X : Field (u i) n (u i).N) :
    let g := u i
    let _ : NeZero g.N := ⟨g.hN.ne'⟩
    (GaussianSites.field P.labels (fun l => (P.changing V w hu hn).grid l i) p).V X =
      TruePair.smear (P.volumeCell g) (P.probeVector g p) (samples n g X) := by
  intro g inst
  rw [← P.probe_sum]
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop g.m] with l hl
  have hs : basic g.m ⊆ low l := by
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_basic.mp hk
    have hh : l < 16^l := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by norm_num : 2 ≤ 16) l)
    rw [mem_low, abs_le]
    omega
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [samples_apply (n := n) g X]
  let z := label g g.N y
  exact congrArg (p.read y * ·) (congrFun (congrFun (P.cut_full g hs X) z.1) z.2).symm

end Ordered.RingModes.Model
end
