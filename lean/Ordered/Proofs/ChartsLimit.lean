-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsMass

/-!
# Coefficient convergence on the common finite measure space
Extract subsequences
for the scalar operations and remove uniform tails after taking fixed cuts.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set

namespace Ordered.Charts

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Use ordinary cell extensions, with no square root of the volume density. -/
structure Converges (μ : Measure X) (u : ℕ → X → ℝ) (v : X → ℝ) : Prop where
  meas : ∀ n, Measurable (u n)
  lim : TendstoInMeasure μ u atTop v

namespace Converges

variable {u v : ℕ → X → ℝ} {f g : X → ℝ}

theorem congr (hu : Converges μ u f) (he : ∀ n x, u n x = v n x) (hf : ∀ x, f x = g x) :
    Converges μ v g := by
  rwa [← funext (fun n => funext (he n)), ← funext hf]

/-- A uniform small tail on both sides of the limit. The approximations
may use a different cutoff for each tolerance. -/
theorem remove_tail (hm : ∀ n, Measurable (u n))
    (h : ∀ η > (0 : ℝ), ∃ (a : ℕ → X → ℝ) (b : X → ℝ),
      TendstoInMeasure μ a atTop b ∧ (∀ᶠ n in atTop, ∀ x, |u n x - a n x| ≤ η) ∧
        (∀ x, |f x - b x| ≤ η)) :
    Converges μ u f := by
  refine ⟨hm, tendstoInMeasure_iff_dist.mpr fun ε he => ?_⟩
  obtain ⟨a,b,hc,ha,hb⟩ := h (ε/4) (by positivity)
  have ht := tendstoInMeasure_iff_dist.mp hc (ε/2) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => bot_le) ?_
  filter_upwards [ha] with n hn
  apply measure_mono
  intro x hx
  have h1 := hn x
  have h2 := hb x
  rw [← Real.dist_eq] at h1 h2
  change ε ≤ dist (u n x) (f x) at hx
  change ε / 2 ≤ dist (a n x) (b x)
  linarith [dist_triangle (u n x) (a n x) (f x),
    dist_triangle (a n x) (b x) (f x), dist_comm (f x) (b x)]

variable [IsFiniteMeasure μ]

theorem ae (hm : ∀ n, Measurable (u n))
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : Converges μ u f :=
  ⟨hm, tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable) h⟩

theorem const (μ : Measure X) [IsFiniteMeasure μ] (c : ℝ) :
    Converges μ (fun _ _ => c) (fun _ => c) :=
  ae (fun _ => measurable_const) (ae_of_all _ fun _ => tendsto_const_nhds)

theorem combine (hu : Converges μ u f) (hv : Converges μ v g) (op : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry op))
    (hc : ∀ᵐ x ∂μ, ContinuousAt (Function.uncurry op) (f x,g x)) :
    Converges μ (fun n x => op (u n x) (v n x)) (fun x => op (f x) (g x)) := by
  have hmeas : ∀ n, Measurable (fun x => op (u n x) (v n x)) :=
    fun n => hm.comp ((hu.meas n).prodMk (hv.meas n))
  refine ⟨hmeas, (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (hmeas n).aestronglyMeasurable)).mpr ?_⟩
  intro ns hns
  obtain ⟨s, hs, h1⟩ := (hu.lim.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨t, ht, h2⟩ :=
    ((hv.lim.comp hns.tendsto_atTop).comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨s ∘ t, hs.comp ht, ?_⟩
  filter_upwards [hc,h1,h2] with x hx h1x h2x
  exact hx.tendsto.comp (((h1x.comp ht.tendsto_atTop).prodMk_nhds h2x))

theorem add (hu : Converges μ u f) (hv : Converges μ v g) :
    Converges μ (fun n x => u n x + v n x) (fun x => f x + g x) :=
  hu.combine hv (· + ·) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun _ => by unfold Function.uncurry; fun_prop)

theorem sub (hu : Converges μ u f) (hv : Converges μ v g) :
    Converges μ (fun n x => u n x - v n x) (fun x => f x - g x) :=
  hu.combine hv (· - ·) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun _ => by unfold Function.uncurry; fun_prop)

theorem mul (hu : Converges μ u f) (hv : Converges μ v g) :
    Converges μ (fun n x => u n x * v n x) (fun x => f x * g x) :=
  hu.combine hv (· * ·) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun _ => by unfold Function.uncurry; fun_prop)

theorem sq (hu : Converges μ u f) :
    Converges μ (fun n x => (u n x)^2) (fun x => (f x)^2) := by
  simpa only [pow_two] using hu.mul hu

theorem div (hu : Converges μ u f) (hv : Converges μ v g) (hg : ∀ᵐ x ∂μ, g x ≠ 0) :
    Converges μ (fun n x => u n x / v n x) (fun x => f x / g x) := by
  apply hu.combine hv (· / ·) (by unfold Function.uncurry; fun_prop)
  filter_upwards [hg] with x hx
  exact continuousAt_fst.div continuousAt_snd hx

theorem log (hu : Converges μ u f) (hf : ∀ᵐ x ∂μ, f x ≠ 0) :
    Converges μ (fun n x => Real.log (u n x)) (fun x => Real.log (f x)) := by
  apply hu.combine hu (fun a _ => Real.log a) (by unfold Function.uncurry; fun_prop)
  filter_upwards [hf] with x hx
  exact continuousAt_fst.log hx

/-- The indicator of a prescribed annulus can also be sampled on the mesh.
Convergence at almost every point suffices, so boundaries may be discarded. -/
theorem paste {A : ℕ → Set X} {S : Set X}
    (hu : Converges μ u f) (hv : Converges μ v g) (hm : ∀ n, MeasurableSet (A n))
    (ha : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ S) :
    Converges μ (fun n => (A n).indicator (u n) + (A n)ᶜ.indicator (v n))
      (S.indicator f + Sᶜ.indicator g) := by
  have hi : Converges μ (fun n => (A n).indicator (fun _ => 1))
      (S.indicator fun _ => 1) := by
    apply ae (fun n => measurable_const.indicator (hm n))
    filter_upwards [ha] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with n hn
    by_cases h : x ∈ S
    · simp [h, hn.mpr h]
    · simp [h, mt hn.mp h]
  refine ((hi.mul hu).add (((const μ 1).sub hi).mul hv)).congr ?_ ?_
  · intro n x; by_cases h : x ∈ A n <;> simp [h]
  · intro x; by_cases h : x ∈ S <;> simp [h]

end Converges

/-- Cell centers can be irregular. Only convergence to the point of the cell
and uniform approximation of the varying continuous profiles are used. -/
theorem sampled [IsFiniteMeasure μ] {Y : Type*} [TopologicalSpace Y]
    {a : Y → ℝ} {aN : ℕ → Y → ℝ} {t : X → Y} {tN : ℕ → X → Y}
    (hm : ∀ n, Measurable (fun x => aN n (tN n x))) (hc : Continuous a)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => tN n x) atTop (𝓝 (t x)))
    (ha : TendstoUniformly aN a atTop) :
    Converges μ (fun n x => aN n (tN n x)) (fun x => a (t x)) := by
  apply Converges.ae hm
  filter_upwards [ht] with x hx
  exact ha.tendsto_comp hc.continuousAt hx

namespace Physical

variable (P : Physical) [IsFiniteMeasure μ] {a f d z w v : X → ℝ}
  {A F D Z W Vₙ : ℕ → X → ℝ}

theorem k_limit (ha : Converges μ A a) (hf : Converges μ F f) (hp : ∀ x, 0 < f x) :
    Converges μ (fun n x => P.k (A n x) (F n x)) (fun x => P.k (a x) (f x)) :=
  ((Converges.const μ P.lam).mul ha).div hf (ae_of_all μ fun x => (hp x).ne')

open Converges in
theorem dR_limit (ha : Converges μ A a) (hp : ∀ x, 0 < a x) :
    Converges μ (fun n x => P.dR (A n x)) (fun x => P.dR (a x)) := by
  have hl := ha.log (ae_of_all μ fun x => (hp x).ne')
  have hb := (const μ P.B₁).add (((const μ 1).sub ha).div (const μ (4*Real.pi))
    (ae_of_all μ fun _ => by positivity))
  have hj := (const μ P.J₁).sub (hl.div (const μ (16*Real.pi^2))
    (ae_of_all μ fun _ => by positivity))
  exact (((const μ (1 / (4*P.R^2) - 1)).add (ha.sq.mul (const μ (1+P.mu)))).sub
    (((const μ (12*P.lam)).mul ha).mul hb)).add (((const μ (96*P.lam^2)).mul ha.sq).mul hj)

open Converges in
theorem dInf_limit (ha : Converges μ A a) (hp : ∀ x, 0 < a x) :
    Converges μ (fun n x => P.dInf (A n x)) (fun x => P.dInf (a x)) := by
  have hl := ha.log (ae_of_all μ fun x => (hp x).ne')
  exact (((const μ (-1)).add (ha.sq.mul (const μ (1+P.mu)))).sub
    (((const μ (3*P.lam/Real.pi)).mul ha).mul ((const μ 1).sub ha))).sub
    (((const μ (6*P.lam^2/Real.pi^2)).mul ha.sq).mul hl)

/-- Split the bracket into the difference of the unweighted cubes and
the integral with a difference of quartic coefficients. -/
def bracket (k z w : ℝ) := k ^ 2 * z + k * w

theorem bracket_limit (hk : Converges μ A a) (hz : Converges μ Z z) (hw : Converges μ W w) :
    Converges μ (fun n x => bracket (A n x) (Z n x) (W n x))
      (fun x => bracket (a x) (z x) (w x)) :=
  (hk.sq.mul hz).add (hk.mul hw)

open Converges in
theorem ring_limit (ha : Converges μ A a) (hf : Converges μ F f) (hv : Converges μ Vₙ v)
    (hd : Converges μ D d) (hz : Converges μ Z z) (hw : Converges μ W w)
    (h₁ : ∀ x, 0 < a x) (h₂ : ∀ x, 0 < f x) :
    Converges μ (fun n x => P.ringE (A n x) (F n x) (Vₙ n x) (D n x)
      (bracket (P.k (A n x) (F n x)) (Z n x) (W n x)) / 2)
      (fun x => P.ringE (a x) (f x) (v x) (d x) (bracket (P.k (a x) (f x)) (z x) (w x)) / 2) := by
  have hk := P.k_limit ha hf h₂
  have hm := (P.dR_limit ha h₁).div hf.sq (ae_of_all μ fun x => (sq_pos_of_pos (h₂ x)).ne')
  exact ((((hv.sub (const μ 1)).add hm).add (((const μ 12).mul hk).mul hd)).add
    ((const μ 96).mul (bracket_limit hk hz hw))).div (const μ 2) (ae_of_all μ fun _ => by norm_num)

open Converges in
/-- Common limiting coefficient on a prescribed annulus. The unweighted
differences shift by B/p and J, the row with k_i − k_j stays unchanged. -/
theorem cubic_limit (ha : Converges μ A a) (hf : Converges μ F f)
    (hd : Converges μ D (fun x => d x - P.B (f x) / f x))
    (hz : Converges μ Z (fun x => z x + P.J (f x))) (hw : Converges μ W w)
    (h₁ : ∀ x, 0 < a x) (h₂ : ∀ x, 0 < f x) :
    Converges μ (fun n x => P.cubicE (A n x) (F n x) (D n x)
      (bracket (P.k (A n x) (F n x)) (Z n x) (W n x)) / 2)
      (fun x => P.ringE (a x) (f x) (P.V (f x)) (d x)
        (bracket (P.k (a x) (f x)) (z x) (w x)) / 2) := by
  have hk := P.k_limit ha hf h₂
  have hm := P.dInf_limit (ha.div hf (ae_of_all μ fun x => (h₂ x).ne'))
    (fun x => div_pos (h₁ x) (h₂ x))
  refine ((((hm.add (((const μ 12).mul hk).mul hd)).add
    ((const μ 96).mul (bracket_limit hk hz hw))).div (const μ 2)
    (ae_of_all μ fun _ => by norm_num))).congr (fun _ _ => rfl) ?_
  intro x
  rw [P.match_finite_parts (h₁ x) (h₂ x)]
  unfold cubicE bracket
  ring

end Physical

namespace Mesh

variable {ι : Type*} [Fintype ι] (G : Mesh ι) (C : ι → ι → ℝ) (k : ι → ℝ)

/-- One time displacement is gained here for Lipschitz k. -/
def increment (i : ι) := ∑ j, G.w j * (k i - k j) * C i j ^ 3

theorem increment_eq (i : ι) :
    G.increment C k i = k i * G.row C 1 i - G.row C k i := by
  simp only [increment, row, Pi.one_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem split_bracket (i : ι) (q : ℝ) :
    k i ^ 2 * q - k i * G.row C k i =
      Physical.bracket (k i) (q - G.row C 1 i) (G.increment C k i) := by
  rw [increment_eq, Physical.bracket]
  ring

end Mesh

end Ordered.Charts
