-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTransferEdge
public import Mathlib.MeasureTheory.Integral.Pi

/-! Section 24. Cancellation and the exact change of the joint mass. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SlabTransfer
open Angular PairEntropy

variable {X Y S T Ω : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure X} {ν : Measure Y} {σ : Measure S} {τ : Measure T}

namespace Bridge

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {R : SlabRotation μ} {U : SlabRotation ν} {B : Blocks R U} {n : ℕ}
  (d : Bridge σ B) (w : Scaling B n)

def factor (s : S) : ℝ :=
  ((q n)⁻¹ * weight w.a (d.i s) * weight w.b (d.j s)) / (d.scaled w).real univ

theorem factor_meas : Measurable (d.factor w) :=
  ((measurable_const.mul ((measurable_weight w.a).comp d.hi)).mul
    ((measurable_weight w.b).comp d.hj)).div measurable_const

theorem factor_pos (s : S) : 0 < d.factor w s :=
  div_pos (mul_pos (mul_pos (inv_pos.mpr (q_pos n)) (weight_pos _ _)) (weight_pos _ _))
    ((root_sq (d.scaled w)) ▸ sq_pos_of_pos (root_pos (d.scaled w)))

theorem factor_base : (base (d.scaled w)).toMeasure = density σ (d.factor w) := by
  change ((d.scaled w) univ)⁻¹ • σ.withDensity _ = σ.withDensity _
  rw [← withDensity_smul _ (measurable_slabDensity n d.hi d.hj w.a w.b)]
  congr 1
  funext s
  simp only [Pi.smul_apply, smul_eq_mul, factor, slabDensity,
    ENNReal.ofReal_div_of_pos (show 0 < (d.scaled w).real univ by
      rw [← root_sq]; exact sq_pos_of_pos (root_pos _)),
    ofReal_measureReal (measure_ne_top _ _)]
  rw [div_eq_mul_inv, mul_comm]

theorem balance (s : S) :
    (d.enter w).c s * (d.leave w).c s * d.factor w s = (q n)⁻¹ := by
  change (root (d.scaled w) / weight w.a (d.i s)) * (root (d.scaled w) / weight w.b (d.j s)) *
    (_ / (d.scaled w).real univ) = _
  rw [← root_sq]
  have h1 := (weight_pos w.a (d.i s)).ne'
  have h2 := (weight_pos w.b (d.j s)).ne'
  have h3 := (root_pos (d.scaled w)).ne'
  field_simp

end Bridge

section Products
variable {ι : Type} [Fintype ι] {Z : ι → Type} [∀ i, MeasurableSpace (Z i)]

private theorem prod_pos_ofReal (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∏ i, f i) = ∏ i, ENNReal.ofReal (f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi,
      ENNReal.ofReal_mul (h i), ih]

/-- Simultaneous change of finite base measures. No boundedness is required. -/
theorem pi_density (μ₀ μ₁ : ∀ i, Measure (Z i)) [∀ i, SigmaFinite (μ₀ i)]
    [∀ i, IsFiniteMeasure (μ₁ i)] (d : ∀ i, Z i → ℝ)
    (hd : ∀ i, Measurable (d i)) (hn : ∀ i x, 0 ≤ d i x)
    (he : ∀ i, μ₁ i = density (μ₀ i) (d i)) :
    Measure.pi μ₁ = density (Measure.pi μ₀) (fun z => ∏ i, d i (z i)) := by
  have hint (i) : Integrable (d i) (μ₀ i) := by
    refine ⟨(hd i).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (hn i))).mpr ?_⟩
    have ht := measure_lt_top (μ₁ i) univ
    rw [he i, density, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at ht
    exact ht
  apply Measure.pi_eq
  intro s hs
  have hi := Integrable.fintype_prod_dep (fun i => (hint i).restrict (s := s i))
  rw [density, withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun z => Finset.prod_nonneg (fun i _ => hn i (z i))),
    integral_fintype_prod_eq_prod d, prod_pos_ofReal _ (fun i =>
      integral_nonneg (fun _ => hn i _))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [he i, density, withDensity_apply _ (hs i),
    ofReal_integral_eq_lintegral_ofReal (hint i).restrict (ae_of_all _ (hn i))]

end Products

/-- Every site is used exactly twice, also when there is just one site. -/
theorem cancel {n : ℕ} (a b : ℝ) (L : Fin n → ℝ) (u v d : Fin (n+1) → ℝ)
    (hd : ∀ i, u i * v i * d i = (q n)⁻¹) :
    (∏ i, d i) * ((u 0 * a) * (∏ i : Fin n, v i.castSucc * L i * u i.succ) *
      (v (Fin.last n) * b)) = Real.exp (-1) * (a * (∏ i, L i) * b) := by
  have he : (∏ i, u i) * (∏ i, v i) * (∏ i, d i) = Real.exp (-1) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp only [hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin, q_cost]
  rw [← he, Fin.prod_univ_succ u, Fin.prod_univ_castSucc v,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

/-- The log budget is enlarged by exactly one, independent of subdivision. -/
theorem mass_bounds {z C : ℝ} (hz : z ∈ Icc (Real.exp (-C)) 1) :
    Real.exp (-1) * z ∈ Icc (Real.exp (-(C+1))) 1 ∧
    -Real.log (Real.exp (-1) * z) ≤ C + 1 := by
  have hp := (Real.exp_pos _).trans_le hz.1
  have hlo : Real.exp (-(C+1)) ≤ Real.exp (-1) * z := by
    rw [show -(C+1) = -1 + -C by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hz.1 (Real.exp_pos _).le
  have hhi := (mul_le_of_le_one_left hp.le (Real.exp_le_one_iff.mpr
    (by norm_num : (-1:ℝ) ≤ 0))).trans hz.2
  have h := Real.log_le_log (Real.exp_pos _) hlo
  rw [Real.log_exp] at h
  exact ⟨⟨hlo,hhi⟩,by linarith⟩

section Laws

variable {n : ℕ} {Z : Fin (n+1) → Type} [∀ i, MeasurableSpace (Z i)]

/-- Exact change of the measure and invariance after normalization. The input
joint density coordinates are relative to the original path measures. -/
theorem rescale (μ₀ μ₁ : ∀ i, Measure (Z i)) [∀ i, SigmaFinite (μ₀ i)]
    [∀ i, IsFiniteMeasure (μ₁ i)] (d : ∀ i, Z i → ℝ)
    (hd : ∀ i, Measurable (d i)) (hn : ∀ i x, 0 ≤ d i x)
    (he : ∀ i, μ₁ i = density (μ₀ i) (d i))
    (f g : (∀ i, Z i) → ℝ) (hg : Measurable g)
    (hcancel : ∀ z, (∏ i, d i (z i)) * g z = Real.exp (-1) * f z) (m : ℝ) :
    density (Measure.pi μ₁) g = ENNReal.ofReal (Real.exp (-1)) • density (Measure.pi μ₀) f ∧
    density (Measure.pi μ₁) (fun z => g z / (Real.exp (-1) * m)) =
      density (Measure.pi μ₀) (fun z => f z / m) := by
  let D := fun z : ∀ i, Z i => ∏ i, d i (z i)
  have hm : Measurable D := Finset.measurable_prod _ fun i _ =>
    (hd i).comp (measurable_pi_apply i)
  have hp (z) : 0 ≤ D z := Finset.prod_nonneg fun i _ => hn i _
  have eq (v) (hv : Measurable v) :
      density (Measure.pi μ₁) v = density (Measure.pi μ₀) (fun z => D z * v z) := by
    rw [pi_density μ₀ μ₁ d hd hn he]
    unfold density
    rw [← withDensity_mul _ hm.ennreal_ofReal hv.ennreal_ofReal]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (hp z)).symm
  constructor
  · rw [eq g hg, density, density, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext z
    rw [hcancel, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (Real.exp_pos _).le]
  · rw [eq (fun z => g z / (Real.exp (-1) * m)) (hg.div measurable_const)]
    congr 1
    funext z
    rw [← mul_div_assoc, hcancel, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Transfer the raw Section 23 mass certificate through the change of base. -/
theorem sewn_mass {Λ Λ' : Measure S} {z C : ℝ}
    (h : Λ' = ENNReal.ofReal (Real.exp (-1)) • Λ)
    (hz : Λ univ = ENNReal.ofReal z) (hb : z ∈ Icc (Real.exp (-C)) 1) :
    Λ' univ = ENNReal.ofReal (Real.exp (-1) * z) ∧
    0 < Real.exp (-1) * z ∧ Real.exp (-1) * z ∈ Icc (Real.exp (-(C+1))) 1 ∧
    -Real.log (Real.exp (-1) * z) ≤ C + 1 := by
  refine ⟨?_, mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le hb.1), mass_bounds hb⟩
  rw [h, smul_apply, hz, smul_eq_mul, ENNReal.ofReal_mul (Real.exp_pos _).le]

end Laws

namespace Leg

variable (l : Leg σ μ) (u : H μ)

/-- Positive exterior vector, expressed in terms of its modulus.
For a positive Section 23 collar, the modulus is the vector itself. -/
def endpoint (s : S) := l.c s * ‖u (l.π s)‖

theorem endpoint_meas : Measurable (l.endpoint u) :=
  l.mc.mul ((Lp.stronglyMeasurable u).measurable.norm.comp l.meas)

theorem endpoint_nonneg (s) : 0 ≤ l.endpoint u s := mul_nonneg (l.pos _).le (norm_nonneg _)

theorem endpoint_bounds (hu : ‖u‖ ≤ 1) :
    Integrable (fun s => l.endpoint u s ^ 2) σ ∧ (∫ s, l.endpoint u s ^ 2 ∂σ) ≤ 1 := by
  have en (s) : l.endpoint u s = ‖l.pull u s‖ := by
    rw [endpoint, pull, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (l.pos _)]
  simp_rw [en]
  refine ⟨(memLp_two_iff_integrable_sq_norm (l.pull_mem u).aestronglyMeasurable).mp
    (l.pull_mem u), ?_⟩
  have h : ‖l.lift u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ((l.contract u).trans hu)
  rw [l2_sq] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  exact (l.apply_ae u).symm.fun_comp (fun z => ‖z‖ ^ 2)

end Leg

end Ordered.SlabTransfer
end
