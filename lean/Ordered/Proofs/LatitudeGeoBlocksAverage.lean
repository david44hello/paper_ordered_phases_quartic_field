-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsRows
public import Ordered.Proofs.ChartsEnergy
public import Mathlib.Analysis.Convex.Integral

/-! Averages of a mesh function over a finite measurable partition. The mean square distance to the
block averages is bounded by a sum over pairs of labels which meet a common block. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Ordered.Charts.Cells

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [Fintype ι]
  {G : Mesh ι} (Q : Cells μ G)

/-- Any function of the label is integrable. -/
theorem label_integrable (F : ι → ℝ) : Integrable (fun x => F (Q.site x)) μ := by
  rw [Q.expansion F]
  exact integrable_finsetSum _ fun i _ => (integrable_const (F i)).indicator (Q.measurable i)

theorem unit_sum (hd : ∀ i, Q.density i = 1) (F : ι → ℝ) :
    (∫ x, F (Q.site x) ∂μ) = ∑ i, G.w i * F i := by
  rw [← Q.sum_eq F]
  simp only [hd, one_mul]

variable {m : ℕ} {b : X → Fin m} (hb : Measurable b)

/-- The partition itself, as cells of a mesh without edges. -/
def blocks (μ : Measure X) (hb : Measurable b) :
    Cells μ (⟨fun j => μ.real {x | b x = j},0⟩ : Mesh (Fin m)) where
  site := b
  density _ := 1
  measurable j := hb (measurableSet_singleton j)
  mass _ := (one_mul _).symm

omit [IsFiniteMeasure μ] in
include hb in
theorem block_sum {f : X → ℝ} (hf : Integrable f μ) :
    ∑ j, ∫ x in {x | b x = j}, f x ∂μ = ∫ x, f x ∂μ := by
  have hu := integral_iUnion_fintype (μ := μ) (f := f) (s := fun j => {x | b x = j})
    (fun j => hb (measurableSet_singleton j))
    (fun i j hij => disjoint_left.mpr fun x (hx : b x = i) (hy : b x = j) => hij (hx.symm.trans hy))
    (fun _ => hf.integrableOn)
  rw [← hu, show (⋃ j, {x | b x = j}) = univ from eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨b x,rfl⟩, Measure.restrict_univ]

variable {K r : ℝ} (hr : 0 < r) (hv : ∀ j, r^3 ≤ K * μ.real {x | b x = j})
include hr hv

omit [IsFiniteMeasure μ] in
theorem block_inv (hK : 0 ≤ K) (j : Fin m) :
    0 < μ.real {x | b x = j} ∧ (μ.real {x | b x = j})⁻¹ ≤ K / r^3 := by
  have h3 : 0 < r^3 := by positivity
  have hp : 0 < μ.real {x | b x = j} :=
    (pos_iff_pos_of_mul_pos (h3.trans_le (hv j))).mp
      (hK.lt_of_ne fun h => by have := hv j; rw [← h, zero_mul] at this; linarith)
  refine ⟨hp, ?_⟩
  rw [inv_le_comm₀ hp (by
    have := hv j
    have hk : 0 < K := by
      by_contra! h
      nlinarith
    positivity), inv_div, div_le_iff₀ (by
    by_contra! h
    nlinarith [hv j])]
  linarith [hv j]

include hb in
/-- Jensen on each block, then the sum over labels. -/
theorem block_pairs (hd : ∀ i, Q.density i = 1) (hK : 0 ≤ K) (u : ι → ℝ) (rel : ι → ι → Prop)
    (hrel : ∀ x y, b x = b y → rel (Q.site x) (Q.site y)) :
    ∫ x, (u (Q.site x) - ⨍ y in {y | b y = b x}, u (Q.site y) ∂μ)^2 ∂μ ≤
      K / r^3 * ∑ i, G.w i * ∑ j, G.w j * if rel i j then (u i - u j)^2 else 0 := by
  let T := fun i => ∑ j, G.w j * if rel i j then (u i - u j)^2 else 0
  have hpt : ∀ x, (u (Q.site x) - ⨍ y in {y | b y = b x}, u (Q.site y) ∂μ)^2 ≤
      K / r^3 * T (Q.site x) := by
    intro x
    obtain ⟨hp,hi⟩ := block_inv hr hv hK (b x)
    have hc : 0 ≤ K / r^3 := by positivity
    have hm : μ {y | b y = b x} ≠ 0 := fun h => by simp [measureReal_def, h] at hp
    have hint := Q.label_integrable u
    have hint' := Q.label_integrable (fun j => (u (Q.site x) - u j)^2)
    have he : u (Q.site x) - ⨍ y in {y | b y = b x}, u (Q.site y) ∂μ =
        ⨍ y in {y | b y = b x}, (u (Q.site x) - u (Q.site y)) ∂μ := by
      rw [setAverage_eq, setAverage_eq, integral_sub (integrable_const _) hint.integrableOn,
        setIntegral_const, smul_sub, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    rw [he]
    have hj := (even_two.convexOn_pow (𝕜 := ℝ)).map_set_average_le (continuous_pow 2).continuousOn
      isClosed_univ hm (measure_ne_top _ _) (ae_of_all _ fun _ => mem_univ _)
      ((integrable_const (u (Q.site x))).sub hint).integrableOn hint'.integrableOn
    refine hj.trans ?_
    rw [setAverage_eq, smul_eq_mul]
    refine mul_le_mul hi ?_ (integral_nonneg fun _ => sq_nonneg _) hc
    have hgi := Q.label_integrable (fun j => if rel (Q.site x) j then (u (Q.site x) - u j)^2 else 0)
    have hn : ∀ y, 0 ≤ if rel (Q.site x) (Q.site y) then (u (Q.site x) - u (Q.site y))^2 else 0 :=
      fun y => by split_ifs <;> positivity
    calc
      _ = ∫ y in {y | b y = b x},
          (if rel (Q.site x) (Q.site y) then (u (Q.site x) - u (Q.site y))^2 else 0) ∂μ := by
        refine setIntegral_congr_fun (hb (measurableSet_singleton _)) fun y hy => ?_
        exact (ite_eq_left (hrel x y (Eq.symm hy))).symm
      _ ≤ ∫ y, (if rel (Q.site x) (Q.site y) then (u (Q.site x) - u (Q.site y))^2 else 0) ∂μ :=
        setIntegral_le_integral hgi (ae_of_all _ hn)
      _ = T (Q.site x) := Q.unit_sum hd
        (fun j => if rel (Q.site x) j then (u (Q.site x) - u j)^2 else 0)
  calc
    _ ≤ ∫ x, K / r^3 * T (Q.site x) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        ((Q.label_integrable T).const_mul _) (ae_of_all _ hpt)
    _ = _ := by rw [integral_const_mul, Q.unit_sum hd T]

include hb in
/-- L² mass from the block inequality at one scale. -/
theorem block_split (hd : ∀ i, Q.density i = 1) (hK : 0 ≤ K) (h : G.Valid) (u : ι → ℝ) {A : ℝ}
    (hu : ∫ x, (u (Q.site x) - ⨍ y in {y | b y = b x}, u (Q.site y) ∂μ)^2 ∂μ ≤ A) :
    G.L2sq u ≤ 2*A + 2*K / r^3 * G.L1 u ^ 2 := by
  let avg := fun j => ⨍ y in {y | b y = j}, u (Q.site y) ∂μ
  have habs := Q.label_integrable (fun i => |u i|)
  have hL : (∫ x, |u (Q.site x)| ∂μ) = G.L1 u := Q.unit_sum hd (fun i => |u i|)
  have hL0 : 0 ≤ G.L1 u := h.mass_nn fun _ => abs_nonneg _
  have hc : 0 ≤ K / r^3 := by positivity
  have h1 : ∀ j, |avg j| ≤ (μ.real {x | b x = j})⁻¹ * ∫ x in {x | b x = j}, |u (Q.site x)| ∂μ := by
    intro j
    simp only [avg, setAverage_eq, smul_eq_mul]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_nonneg.mpr measureReal_nonneg)
  have h2 : ∀ j, |avg j| ≤ K / r^3 * G.L1 u := fun j => (h1 j).trans (by
    rw [← hL]
    exact mul_le_mul (block_inv hr hv hK j).2
      (setIntegral_le_integral habs (ae_of_all _ fun _ => abs_nonneg _))
      (integral_nonneg fun _ => abs_nonneg _) hc)
  let B := blocks μ hb
  have hB : ∀ F : Fin m → ℝ, (∫ x, F (b x) ∂μ) = ∑ j, μ.real {x | b x = j} * F j :=
    fun F => B.unit_sum (fun _ => rfl) F
  have hBi : ∀ F : Fin m → ℝ, Integrable (fun x => F (b x)) μ := fun F => B.label_integrable F
  have h3 : (∫ x, |avg (b x)| ∂μ) ≤ G.L1 u := by
    rw [hB (fun j => |avg j|), ← hL, ← block_sum hb habs]
    refine Finset.sum_le_sum fun j _ => ?_
    have hp := (block_inv hr hv hK j).1
    refine (mul_le_mul_of_nonneg_left (h1 j) hp.le).trans_eq ?_
    rw [mul_inv_cancel_left₀ hp.ne']
  have h4 : (∫ x, avg (b x) ^ 2 ∂μ) ≤ K / r^3 * G.L1 u ^ 2 := by
    calc
      _ ≤ ∫ x, K / r^3 * G.L1 u * |avg (b x)| ∂μ :=
        integral_mono (hBi fun j => avg j ^ 2) ((hBi fun j => |avg j|).const_mul _) fun x => by
          change avg (b x) ^ 2 ≤ K / r^3 * G.L1 u * |avg (b x)|
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right (h2 _) (abs_nonneg _)
      _ ≤ K / r^3 * G.L1 u * G.L1 u := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left h3 (mul_nonneg hc hL0)
      _ = _ := by ring
  have hdiff : Integrable (fun x => (u (Q.site x) - avg (b x))^2) μ := by
    have hm : Measurable fun x => u (Q.site x) - avg (b x) :=
      (Q.step u).sub (B.step avg)
    obtain ⟨M,hM⟩ := (Finite.bddAbove_range (fun p : ι × Fin m => |u p.1 - avg p.2|))
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (M^2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM ⟨(Q.site x,b x),rfl⟩) 2
  calc
    G.L2sq u = ∫ x, u (Q.site x) ^ 2 ∂μ := (Q.unit_sum hd fun i => u i ^ 2).symm
    _ ≤ ∫ x, (2 * (u (Q.site x) - avg (b x))^2 + 2 * avg (b x) ^ 2) ∂μ :=
      integral_mono (Q.label_integrable fun i => u i ^ 2)
        ((hdiff.const_mul 2).add ((hBi fun j => avg j ^ 2).const_mul 2)) fun x => by
          change u (Q.site x) ^ 2 ≤ _
          nlinarith [sq_nonneg (u (Q.site x) - avg (b x) - avg (b x))]
    _ = 2 * (∫ x, (u (Q.site x) - avg (b x))^2 ∂μ) + 2 * ∫ x, avg (b x) ^ 2 ∂μ := by
      rw [integral_add (hdiff.const_mul 2) ((hBi fun j => avg j ^ 2).const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      rw [show 2*K / r^3 * G.L1 u ^ 2 = 2 * (K / r^3 * G.L1 u ^ 2) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num))
        (mul_le_mul_of_nonneg_left h4 (by norm_num))

end Ordered.Charts.Cells
end
