-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatTail

/-!
# Uniform weighted cube costs for the transformed ring mesh
A single displacement
buys a square root of the discarded heat time. Control the long-time part
by the row mass of the resolvent.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology Ordered.Thermal

namespace Ordered.Charts

namespace Mesh

variable {ι : Type*} [Fintype ι] {G : Mesh ι} {A : ℝ}

theorem Valid.test_domination (h : G.Valid) {i : ι} {t : ℝ} (ht : 0 < t)
    {d b : ι → ℝ} {D M : ℝ} (hD : 0 ≤ D) (hb : ∀ j, |b j| ≤ D*d j)
    (hd : kAct G.w (G.kernel t) d i ≤ M) :
    kAct G.w (G.kernel t) (fun j => |b j|) i ≤ D*M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hD)
  rw [kAct, kAct, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (hb j) (mul_nonneg (h.pos _).le (h.kernel_nn ht.le ..))

theorem Valid.long_cube [DecidableEq ι] (h : G.Valid)
    (hp : MarkovHeatSemigroup G.w G.matrix G.kernel A) {B : ℝ} {b : ι → ℝ}
    (hb : ∀ j, |b j| ≤ B) (i : ι) :
    ∑ j, |G.w j * b j * G.cut 1 i j ^ 3| ≤ B * (3*A)^2 := by
  have hs : ∑ j, G.w j * freeResolvent G.kernel 1 i j = 1 := by
    simpa using freeResolvent_row_sum hp zero_lt_one i
  calc
    _ ≤ ∑ j, B * (3*A)^2 * (G.w j * freeResolvent G.kernel 1 i j) := by
      apply Finset.sum_le_sum
      intro j _
      have hu : G.cut 1 i j ≤ 3*A := by simpa using cut_bound hp zero_lt_one le_rfl i j
      have hl := cut_nonneg hp (s := 1) zero_le_one i j
      have hn := h.pos j
      have hB := (abs_nonneg _).trans (hb j)
      rw [abs_mul, abs_mul, abs_of_pos hn, abs_of_nonneg (pow_nonneg hl 3)]
      calc
        _ = |b j| * G.cut 1 i j ^ 2 * (G.w j * G.cut 1 i j) := by ring
        _ ≤ _ := by gcongr; exact hb j; exact cut_le hp zero_le_one i j
    _ = _ := by rw [← Finset.mul_sum, hs, mul_one]

theorem Valid.weighted_cube [DecidableEq ι] (h : G.Valid)
    (hp : MarkovHeatSemigroup G.w G.matrix G.kernel A) {b : ι → ℝ} (i : ι)
    {B M : ℝ} (hb : ∀ j, |b j| ≤ B)
    (hm : ∀ t > 0, kAct G.w (G.kernel t) (fun j => |b j|) i ≤ M * sqrt t) :
    ∑ j, |G.w j * b j * h.C i j ^ 3| ≤ 54*A^2*M + B*(3*A)^2 := by
  have hs := h.sqrt_tail hp b i hm zero_lt_one le_rfl
  rw [sqrt_one, mul_one] at hs
  refine le_trans ?_ (add_le_add hs (h.long_cube hp hb i))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_sub]
  simpa only [sub_zero] using abs_sub_le (G.w j * b j * h.C i j ^ 3)
    (G.w j * b j * G.cut 1 i j ^ 3) 0

end Mesh

namespace Physical

variable (P : Physical)

def heatConstant := 8 * sqrt chartNash

theorem heatConstant_pos : 0 < heatConstant := by
  have hp := Latitude.product_pos
  unfold heatConstant chartNash
  positivity

/-- Both constants are independent of the three mesh sizes. The estimate
is for the actual inverse in mesh volumes, including the diagonal. -/
theorem weighted_rows {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) :
    ∃ C > (0:ℝ), ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n →
    let R := P.ringModel (P.smoothFactor ℓ hℓ hT) n m N
    ∀ (i : ZMod N × Latitude.Sites n m) (b : ZMod N × Latitude.Sites n m → ℝ)
      (D : ℝ), 0 ≤ D → (∀ j, |b j| ≤ D * CircleHeat.distance (P.dt N) i.1 j.1) →
      (∑ j, |R.mesh.w j * b j * R.C i j ^ 3|) ≤ C*D ∧
      ∀ s ∈ Ioc (0:ℝ) 1, (∑ j, |R.mesh.w j * b j *
        (R.C i j ^ 3 - R.mesh.cut s i j ^ 3)|) ≤ C*D*sqrt s := by
  obtain ⟨M,hM,hm⟩ := P.changed_displacement hℓ hT
  let C := 54 * heatConstant^2 * M + P.period/2 * (3*heatConstant)^2
  have hp := P.period_pos
  have hA := heatConstant_pos
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro n m N _ _ hn R i b D hD hb
  have hG : MarkovHeatSemigroup R.mesh.w R.mesh.matrix R.mesh.kernel heatConstant :=
    P.chart_heat hℓ hT hn m N
  have h1 (t : ℝ) (ht : 0 < t) :
      kAct R.mesh.w (R.mesh.kernel t) (fun j => |b j|) i ≤ D*M * sqrt t := by
    rw [mul_assoc]
    exact R.ok.test_domination ht (d := fun j => CircleHeat.distance (P.dt N) i.1 j.1)
      hD hb (hm n m N i t ht)
  constructor
  · have h2 (j) : |b j| ≤ D * (P.period / 2) :=
      (hb j).trans (mul_le_mul_of_nonneg_left (P.distance_bound _ _) hD)
    exact (R.ok.weighted_cube hG i h2 h1).trans_eq (by unfold C; ring)
  · intro s hs
    refine (R.ok.sqrt_tail hG b i h1 hs.1 hs.2).trans ?_
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    unfold C
    linarith [show 0 ≤ P.period * heatConstant ^ 2 * D by positivity]

end Physical

end Ordered.Charts
