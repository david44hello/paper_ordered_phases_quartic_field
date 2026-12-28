-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatResolvent

/-!
# Weighted cube convergence by uniform integrability
Uniform absolute tails
on the graph rows suffice. No convergence hypothesis about the weighted
row or the limiting short-time error is used.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Topology Ordered.Thermal
open scoped ENNReal NNReal

namespace Ordered.Charts

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem Converges.strong_of_approx {u : ℕ → X → ℝ} {v : X → ℝ} (h : Converges μ u v)
    (hi : ∀ n, Integrable (u n) μ)
    (ha : ∀ δ > (0:ℝ), ∃ (M : ℝ) (g : ℕ → X → ℝ), 0 ≤ M ∧
      ∀ n, (∀ x, ‖g n x‖ ≤ M) ∧ Integrable (g n) μ ∧ (∫ x, ‖u n x - g n x‖ ∂μ) ≤ δ) :
    Strong μ 1 u v := by
  have hu : UniformIntegrable u 1 μ := by
    apply uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hi n).aestronglyMeasurable)
    intro ε he
    by_cases ht : ε = ∞
    · exact ⟨0,fun _ => ht.symm ▸ le_top⟩
    obtain ⟨M,g,hM,hg⟩ := ha (ε.toReal / 2) (half_pos (ENNReal.toReal_pos he.ne' ht))
    let C : ℝ≥0 := ⟨2*M, by positivity⟩
    refine ⟨C,fun n => ?_⟩
    let S := {x | C ≤ ‖u n x‖₊}
    have hs : MeasurableSet S := measurableSet_le measurable_const (h.meas n).nnNorm
    have hI := (hi n).indicator hs
    have hi' := (hi n).sub (hg n).2.1
    rw [eLpNorm_one_eq_lintegral_eNorm hI.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hI]
    apply ENNReal.ofReal_le_of_le_toReal
    calc
      _ ≤ ∫ x, 2 * ‖u n x - g n x‖ ∂μ := by
        apply integral_mono hI.norm (hi'.norm.const_mul 2)
        intro x
        simp only [Pi.sub_apply]
        by_cases hx : x ∈ S
        · have hx' : 2*M ≤ ‖u n x‖ := hx
          rw [indicator_of_mem hx]
          linarith [norm_le_norm_sub_add (u n x) (g n x), (hg n).1 x]
        · rw [indicator_of_notMem hx, norm_zero]; positivity
      _ ≤ _ := by rw [integral_const_mul]; linarith [(hg n).2.2]
  have hv := hu.memLp_of_tendstoInMeasure h.lim one_ne_zero
  exact ⟨h.meas,fun n => memLp_one_iff_integrable.mpr (hi n),hv,
    tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
      (fun n => (hi n).aestronglyMeasurable) hv hu.unifIntegrable h.lim⟩

namespace Cells

variable {ι : Type*} [Fintype ι] {G : Mesh ι} (Q : Cells μ G)

/-- The second vertex carries the cell density, the first one is the argument. -/
def integrand (F : ι → ι → ℝ) (p : X × X) :=
  Q.density (Q.site p.2) * F (Q.site p.1) (Q.site p.2)

theorem integrand_int (F : ι → ι → ℝ) : Integrable (Q.integrand F) (μ.prod μ) :=
  memLp_one_iff_integrable.mp (Q.pair_mem (fun i j => Q.density j * F i j) _)

theorem integrand_bound (h : G.Valid) (F : ι → ι → ℝ) {B : ℝ}
    (hb : ∀ i, (∑ j, |G.w j * F i j|) ≤ B) :
    (∫ p, ‖Q.integrand F p‖ ∂μ.prod μ) ≤ μ.real univ * B := by
  rw [integral_prod _ (Q.integrand_int F).norm]
  have he : μ.real univ * B = ∫ _x : X, B ∂μ := by simp [smul_eq_mul]
  rw [he]
  apply integral_mono (Q.integrand_int F).norm.integral_prod_left (integrable_const _)
  intro x
  refine le_trans (le_of_eq ?_) (hb (Q.site x))
  simp only [integrand, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Q.density_pos h _), abs_of_pos (h.pos _)]
  exact Q.sum_eq (fun j => |F (Q.site x) j|)

theorem integrate_row (F : ι → ι → ℝ) (x : X) :
    (∫ y, Q.integrand F (x,y) ∂μ) = ∑ j, G.w j * F (Q.site x) j :=
  Q.sum_eq (F (Q.site x))

end Cells

namespace Cells

variable {I : ℕ → Type*} [∀ n, Fintype (I n)]
  {G : ∀ n, Mesh (I n)} (Q : ∀ n, Cells μ (G n))

/-- The full cube term, integrated over the second site. For the
coefficient increment take a(i,j) = k(i) − k(j). -/
theorem weighted_limit (hv : ∀ n, (G n).Valid)
    (a U : ∀ n, I n → I n → ℝ) {b K : X × X → ℝ}
    (ha : Converges (μ.prod μ) (fun n => (Q n).integrand (a n)) b)
    (hK : Strong (μ.prod μ) 2 (kernel Q U) K)
    (hcut : ∀ δ > (0:ℝ), ∃ (T : ∀ n, I n → I n → ℝ) (M : ℝ), 0 ≤ M ∧
      ∀ n, (∀ i j, |(Q n).density j * a n i j * T n i j ^ 3| ≤ M) ∧
      ∀ i, (∑ j, |(G n).w j * a n i j * (U n i j ^ 3 - T n i j ^ 3)|) ≤ δ) :
    Strong μ 1 (fun n x => ∑ j, (G n).w j * a n ((Q n).site x) j *
      U n ((Q n).site x) j ^ 3) (fun x => ∫ y, b (x,y) * K (x,y)^3 ∂μ) := by
  let W (T : ∀ n, I n → I n → ℝ) (n : ℕ) (i j : I n) := a n i j * T n i j ^ 3
  let F (T : ∀ n, I n → I n → ℝ) (n : ℕ) := (Q n).integrand (W T n)
  have hs := hK.conv (by norm_num)
  have hu : Converges (μ.prod μ) (F U) (fun p => b p * K p^3) := by
    refine (ha.mul (hs.sq.mul hs)).congr ?_ (by intros; ring)
    intro n x
    unfold F W integrand kernel
    ring
  have hl : Strong (μ.prod μ) 1 (F U) (fun p => b p * K p^3) := by
    apply hu.strong_of_approx (fun n => (Q n).integrand_int _)
    intro δ hδ
    have hm : 0 ≤ μ.real univ := measureReal_nonneg
    let ε := δ / (μ.real univ + 1)
    have hε : 0 < ε := by unfold ε; positivity
    obtain ⟨T,M,hM,ht⟩ := hcut ε hε
    refine ⟨M, F T, hM, fun n => ⟨?_, (Q n).integrand_int _, ?_⟩⟩
    · intro x
      unfold F integrand W
      rw [Real.norm_eq_abs, ← mul_assoc]
      exact (ht n).1 _ _
    · let V (i j : I n) := a n i j * (U n i j ^ 3 - T n i j ^ 3)
      have he : (fun x => F U n x - F T n x) = (Q n).integrand V := by
        funext x
        simp only [F,W,V,integrand,mul_sub]
      have hb (i : I n) : (∑ j, |(G n).w j * V i j|) ≤ ε := by
        simpa only [V,mul_assoc] using (ht n).2 i
      have hm' : μ.real univ * ε ≤ δ := by
        unfold ε
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      have hh := ((Q n).integrand_bound (hv n) V hb).trans hm'
      rw [← he] at hh
      exact hh
  have he : (fun n x => ∑ j, (G n).w j * a n ((Q n).site x) j * U n ((Q n).site x) j ^ 3) =
      (fun n x => ∫ y, F U n (x,y) ∂μ) := by
    funext n x
    rw [show F U n = (Q n).integrand (W U n) from rfl, integrate_row]
    simp only [W,mul_assoc]
  rw [he]
  exact hl.rows

end Cells

namespace Cells

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
  {G : ∀ n, Mesh (I n)} (Q : ∀ n, Cells μ (G n))

/-- Apply the weighted convergence theorem using the actual heat cutoffs.
No limit of any weighted cube is assumed. -/
theorem heat_cube_limit (hv : ∀ n, (G n).Valid)
    {A B C : ℝ} (hA : 0 < A)
    (hp : ∀ n, MarkovHeatSemigroup (G n).w (G n).matrix (G n).kernel A)
    (a : ∀ n, I n → I n → ℝ) {b K : X × X → ℝ}
    (ha : Converges (μ.prod μ) (fun n => (Q n).integrand (a n)) b)
    (hB : 0 ≤ B) (hb : ∀ n i j, |(Q n).density j * a n i j| ≤ B)
    (hK : Strong (μ.prod μ) 2 (kernel Q fun n => (hv n).C) K)
    (hC : 0 < C) (ht : ∀ n i, ∀ s ∈ Ioc (0:ℝ) 1,
      ∑ j, |(G n).w j * a n i j * ((hv n).C i j ^ 3 - (G n).cut s i j ^ 3)| ≤ C * sqrt s) :
    Strong μ 1 (fun n x => ∑ j, (G n).w j * a n ((Q n).site x) j *
      (hv n).C ((Q n).site x) j ^ 3) (fun x => ∫ y, b (x,y) * K (x,y)^3 ∂μ) := by
  apply weighted_limit Q hv a _ ha hK
  intro δ hδ
  let s := min (1:ℝ) ((δ/C)^2)
  have hs := lt_min (show (0:ℝ) < 1 from zero_lt_one) (sq_pos_of_pos (div_pos hδ hC))
  have hs' : s ≤ 1 := min_le_left (1:ℝ) ((δ/C)^2)
  have he : C * sqrt s ≤ δ := by
    rw [mul_comm, ← le_div_iff₀ hC]
    exact sqrt_le_iff.mpr ⟨(div_pos hδ hC).le,min_le_right (1:ℝ) ((δ/C)^2)⟩
  refine ⟨fun n => (G n).cut s, B * (3*A/sqrt s)^3, by unfold s; positivity, fun n => ?_⟩
  refine ⟨?_,fun i => (ht n i s ⟨hs,hs'⟩).trans he⟩
  intro i j
  have h0 := Mesh.cut_nonneg (hp n) (show 0 ≤ s from hs.le) i j
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 3)]
  exact mul_le_mul (hb n i j) (pow_le_pow_left₀ h0 (Mesh.cut_bound (hp n) hs hs' i j) 3)
    (pow_nonneg h0 _) hB

theorem increment_limit (hv : ∀ n, (G n).Valid)
    {A B C D : ℝ} (hA : 0 < A)
    (hp : ∀ n, MarkovHeatSemigroup (G n).w (G n).matrix (G n).kernel A)
    (k : ∀ n, I n → ℝ) {a : X → ℝ} {K : X × X → ℝ}
    (hd : ∀ x, Tendsto (fun n => (Q n).density ((Q n).site x)) atTop (𝓝 1))
    (hk : ∀ x, Tendsto (fun n => k n ((Q n).site x)) atTop (𝓝 (a x)))
    (hD : 0 ≤ D) (hd' : ∀ n j, (Q n).density j ≤ D)
    (hB : 0 ≤ B) (hb : ∀ n i, |k n i| ≤ B)
    (hK : Strong (μ.prod μ) 2 (kernel Q fun n => (hv n).C) K)
    (hC : 0 < C) (ht : ∀ n i, ∀ s ∈ Ioc (0:ℝ) 1,
      ∑ j, |(G n).w j * (k n i - k n j) *
        ((hv n).C i j ^ 3 - (G n).cut s i j ^ 3)| ≤ C * sqrt s) :
    Strong μ 1 (fun n x => (G n).increment (hv n).C (k n) ((Q n).site x))
      (fun x => ∫ y, (a x - a y) * K (x,y)^3 ∂μ) := by
  let v := fun (n : ℕ) (i j : I n) => k n i - k n j
  have ha : Converges (μ.prod μ) (fun n => (Q n).integrand (v n)) (fun p => a p.1 - a p.2) := by
    apply Converges.ae (fun n => (Q n).measurable_pair
      (fun i j => (Q n).density j * v n i j))
    filter_upwards with p
    simpa only [one_mul] using! (hd p.2).mul ((hk p.1).sub (hk p.2))
  have hu (n : ℕ) (i j : I n) : |(Q n).density j * v n i j| ≤ D*(B+B) := by
    rw [abs_mul, abs_of_pos ((Q n).density_pos (hv n) _)]
    exact mul_le_mul (hd' n j) ((abs_sub _ _).trans (add_le_add (hb n i) (hb n j)))
      (abs_nonneg _) hD
  exact heat_cube_limit Q hv hA hp v ha (by positivity) hu hK hC ht

end Cells

end Ordered.Charts
