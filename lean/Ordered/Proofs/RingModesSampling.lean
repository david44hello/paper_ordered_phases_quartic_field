-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesLabels
public import Ordered.Proofs.RingModesCovariance

/-!
# The exact probability of each longitude and time sample
Samples use the
left endpoint convention of Longitude.Cube.cell. Both periods use the
same labels and the same time step.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Finset Thermal MeasureTheory
open scoped ENNReal

namespace Sample

variable {b : ℝ} {N : ℕ}

def bin (N : ℕ) (hN : 0 < N) (t : Set.Ico (0:ℝ) b) : Fin N :=
  ⟨⌊t.val/(b/N)⌋₊, by
    have hb := t.property.1.trans_lt t.property.2
    have hp : 0 < b / N := by positivity
    rw [Nat.floor_lt (div_nonneg t.property.1 hp.le),div_lt_iff₀ hp,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr hN : (0:ℝ)<N).ne']
    exact t.property.2⟩

theorem time_cell {s e : ℝ} (hN : 0 < N) (_hs : 0 < s) (he : 0 < e)
    (h : N * e = s*b) (t : Set.Ico (0:ℝ) b) :
    Cube.cell e (s * t.val) = (bin N hN t).val * e := by
  have hb := t.property.1.trans_lt t.property.2
  have eq : s * t.val / e = t.val / (b/N) := by
    field_simp
    linarith [congrArg (fun r => r * t.val) h]
  rw [Cube.cell,eq]
  exact congrArg (· * e) (natCast_floor_eq_intCast_floor
    (show 0 ≤ t.val / (b/N) from div_nonneg t.property.1 (by positivity))).symm

def window (b : ℝ) (i : Fin N) :=
  Set.Ico ((i.val : ℝ) * (b/N)) (((i.val:ℝ)+1) * (b/N))

theorem window_subset (hb : 0 < b) (i : Fin N) :
    window b i ⊆ Set.Icc 0 b := by
  have hN : 0 < N := Nat.zero_le _ |>.trans_lt i.isLt
  have ht : (i.val:ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  refine Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc (by positivity) ?_)
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ b/N)).trans_eq
    (mul_div_cancel₀ _ (Nat.cast_pos.mpr hN : (0:ℝ)<N).ne')

theorem bin_preimage (hb : 0 < b) (hN : 0 < N) (i : Fin N) :
    {t : Set.Ico (0:ℝ) b | bin N hN t = i} = Subtype.val ⁻¹' window b i := by
  ext t
  have hp : 0 < b/N := by positivity
  simp only [Set.mem_ofPred_eq,Set.mem_preimage,Fin.ext_iff,bin,window,
    Nat.floor_eq_iff (div_nonneg t.property.1 hp.le),le_div_iff₀ hp,div_lt_iff₀ hp,Set.mem_Ico]

theorem measurable_bin (hb : 0 < b) (hN : 0 < N) (i : Fin N) :
    MeasurableSet {t : Set.Ico (0:ℝ) b | bin N hN t = i} := by
  rw [bin_preimage hb]
  exact measurableSet_Ico.preimage measurable_subtypeVal

theorem bin_mass (hb : 0 < b) (hN : 0 < N) (i : Fin N) :
    (uniform b).real {t | bin N hN t = i} = 1 / N := by
  have hm : MeasurableSet (window b i) := measurableSet_Ico
  have hp : 0 < b/N := by positivity
  rw [measureReal_def,bin_preimage hb, ← Measure.map_apply measurable_subtypeVal hm,
    uniform_map, smul_apply,smul_eq_mul,Measure.restrict_apply hm,
    Set.inter_eq_self_of_subset_left (window_subset hb i), window, Real.volume_Ico,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by linarith)]
  field_simp
  ring

end Sample

namespace Model

variable {n N : ℕ} {R b : ℝ} (P : Model n R b) (g : Grid b R) [NeZero N]

abbrev Cell (n m N : ℕ) := Fin N × Site n m

def label (g : Grid b R) (N : ℕ) [NeZero N] (x : Labels n b) : Cell n g.m N :=
  (Sample.bin N (NeZero.pos _) x.2.1,x.1,Sample.bin g.m g.hm x.2.2)

def cellSet (c : Cell n g.m N) := {x : Labels n b | label g N x = c}

theorem cellSet_eq (c : Cell n g.m N) :
    cellSet g c = {c.2.1} ×ˢ
      ({t | Sample.bin N (NeZero.pos N) t = c.1} ×ˢ
        {θ | Sample.bin g.m g.hm θ = c.2.2}) := by
  rcases c with ⟨j,i,k⟩
  ext x
  simp only [cellSet,label,Set.mem_ofPred_eq,Set.mem_prod,Prod.mk.injEq,Set.mem_singleton_iff]
  tauto

include P in
theorem cellSet_meas (c : Cell n g.m N) :
    MeasurableSet (cellSet g c) := by
  rw [cellSet_eq]
  exact (measurableSet_singleton _).prod
    ((Sample.measurable_bin P.period _ _).prod
      (Sample.measurable_bin (by positivity) _ _))

theorem cell_volume (c : Cell n g.m N) : P.labels.real (cellSet g c) =
    weight R c.2.1 / (2*R^2) * (1/N * (1/g.m)) := by
  let _ := uniform_prob P.period
  let _ := uniform_prob (by positivity : 0 < 2*π)
  rw [labels,cellSet_eq,measureReal_prod_prod,measureReal_prod_prod,
    P.ring_value,Sample.bin_mass P.period,Sample.bin_mass (by positivity)]

theorem quadrature (F : Cell n g.m N → ℝ) :
    (∫ x, F (label g N x) ∂P.labels) =
      ∑ c, P.labels.real (cellSet g c) * F c := by
  classical
  have he : (fun x => F (label g N x)) = fun x =>
      ∑ c, (cellSet g c).indicator (fun _ => F c) x := by
    funext x
    rw [sum_eq_single_of_mem (label g N x) (mem_univ _)]
    · rw [Set.indicator_of_mem (show x ∈ cellSet g (label g N x) from rfl)]
    · intro j _ hne
      exact Set.indicator_of_notMem (show x ∉ cellSet g j from Ne.symm hne) _
  rw [he,integral_finsetSum _
    (fun c _ => (integrable_const (F c)).indicator (P.cellSet_meas g c))]
  refine sum_congr rfl fun c _ => ?_
  rw [integral_indicator (P.cellSet_meas g c),setIntegral_const,smul_eq_mul]

def scaled (s : ℝ) (hs : 0 < s) : Rings (Labels n b) (Fin n) (Radial n) where
  x := P.data.x
  w := P.data.w
  L := P.data.L
  d := P.data.d
  ring := P.data.ring
  time t := s * P.data.time t
  angle := P.data.angle
  vol := s * P.data.vol
  a := s * P.data.a
  A := s * P.data.A
  ha := mul_pos hs P.data.ha
  coeff i := by
    rw [mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (P.data.coeff i).1 hs.le,
      mul_le_mul_of_nonneg_left (P.data.coeff i).2 hs.le⟩

theorem scaled_one : P.scaled 1 one_pos = P.data := by
  simp [scaled]

theorem scaled_two : P.scaled 2 two_pos = P.data.double := rfl

theorem scaled_mass {s : ℝ} (hs : 0 < s) (he : N * g.e = s*b) (c : Cell n g.m N) :
    P.labels.real (cellSet g c) * (P.scaled s hs).vol = g.e * (P.S g).weight c.2 := by
  rw [P.cell_volume]
  change _ * (s * (b * (4*π*R^2))) = g.e * (weight R c.2.1 * (2*π/g.m))
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hm := g.hm
  have hr := P.pos
  rw [← mul_assoc s, ← he]
  field_simp
  ring

end Model

end Ordered.RingModes
