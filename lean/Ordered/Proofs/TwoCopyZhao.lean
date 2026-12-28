-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Threshold
public import Ordered.Proofs.TwoCopyGrid

/-! The published inputs at the start of §3. All field laws used here
are the periodic lattice laws of QuarticField. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical Topology ENNReal NNReal
namespace Ordered.TwoCopy

open Parity

/-- Zhao's separated-marks estimate in the specialization (T1) of §3.
For fixed R and γ the same θ works for large dyadic volumes. The
fine-mesh threshold may depend on the volume. The moment is the raw
even power under the product of the two actual lattice laws. -/
def ZhaoT1 (p : Parameters) : Prop :=
  ∀ n : ℕ, ∀ γ : ℝ, 0 < γ → ∃ θ : ℝ, 0 < θ ∧
    ∀ᶠ j : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ k : ℕ,
      Even k → 2 ≤ k → (k : ℝ) ≤ θ * length n j ^ 3 →
      fullMoment p m n j k ≤ (γ * length n j ^ 3) ^ k

variable {p : Parameters} {m n s j k : ℕ}

theorem flat_average (n : ℕ) (z : Space) (φ : Torus m s → ℝ) :
    (∑ i, weights m s n (flat n) z i * φ i) = average m s n z φ := by
  unfold weights average
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    flat, div_eq_mul_inv]

theorem mark_sym_uv {Λ : Type} [Fintype Λ] (a b : Λ → ℝ) (z : Config Λ) :
    mark (sym a b) z =
      (∑ i, a i * U i z) * (∑ i, b i * V i z) +
      (∑ i, b i * U i z) * (∑ i, a i * V i z) := by
  rw [mark, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold sym
  ring

theorem separatedMark_eq (z : Config (Torus m (index n j))) :
    separatedMark m n j z = mark (kernel m (index n j) n j (full j) (flat n)) z := by
  unfold mark kernel separatedMark
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  symm
  exact (mark_sym_uv _ _ z).trans (by simp only [flat_average])

theorem integral_pow_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (he : Even k) (hk : 2 ≤ k)
    {M : ℝ} (hm : 0 ≤ M) (h : eLpNorm f k μ ≤ ENNReal.ofReal M) :
    (∫ z, f z ^ k ∂μ) ≤ M ^ k := by
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (k : ℝ≥0))
    (by exact_mod_cast (show k ≠ 0 by omega)) (hf.aestronglyMeasurable (μ := μ))
  have hpow' : eLpNorm f k μ ^ k = ∫⁻ z, ENNReal.ofReal (f z ^ k) ∂μ := by
    simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast,
      Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), he.pow_abs] using hpow
  have hn : 0 ≤ᵐ[μ] fun z => f z ^ k := ae_of_all _ fun z => he.pow_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hn (hf.pow_const k).aestronglyMeasurable, ← hpow']
  have hle : eLpNorm f k μ ^ k ≤ ENNReal.ofReal (M ^ k) := by
    rw [ENNReal.ofReal_pow hm]
    exact pow_le_pow_left₀ (by positivity) h k
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (pow_nonneg hm _))

theorem fullMoment_le {M : ℝ} (hm : 0 ≤ M) (he : Even k) (hk : 2 ≤ k)
    (h : let μ := (periodic p m (index n j)).toMeasure
         eLpNorm (separatedMark m n j) k (μ.prod μ) ≤ ENNReal.ofReal M) :
    fullMoment p m n j k ≤ M^k := by
  have hmeas : Measurable (separatedMark m n j) := by
    unfold separatedMark average U V rot
    fun_prop
  have hle := integral_pow_le hmeas he hk hm h
  simp_rw [separatedMark_eq] at hle
  exact hle

/-! The hypotheses of the published separated-marks lemma. We give
their dyadic specializations at g = 4λ. No estimate on a smooth
localized test occurs in these inputs. -/

/-- The reference-mass-one Green function on the finite torus, with
the spatial (mesh cubed) convention of Zhao §2.1. -/
def periodicGreen (m s : ℕ) (x : Torus m s) : ℝ :=
  ((side s : ℝ)^3)⁻¹ * ∑ q : Torus m s,
    Real.cos (2 * Real.pi * (∑ i, (q i).val * ((x i).val : ℝ)) / period m s) /
      (1 + 4 / mesh m ^ 2 *
        ∑ i, Real.sin (Real.pi * (q i).val / period m s) ^ 2)

/-- The periodic version of (3.2) at g = 4λ. The corresponding
infinite-volume expression is QuarticField.counterterm. -/
def periodicCounterterm (p : Parameters) (m s : ℕ) : ℝ :=
  -12 * p.coupling * periodicGreen m s 0 +
    96 * p.coupling ^ 2 * mesh m ^ 3 * ∑ x, periodicGreen m s x ^ 3

/-- Free restriction with the original diagonal. Extend the pair by zero
outside the box, which has no effect on its fixed-site limit. -/
def freePair (p : Parameters) (m : ℕ) (b : ℝ) (r : ℕ) (x : Site) : ℝ :=
  let B := QuarticField.cube m r
  if h : (0 : Site) ∈ B ∧ x ∈ B then
    LatticeGibbs.Quartic.pairMean
      (interaction m (fun i l : ↥B => adj i.val l.val)) 0
      (fun _ => 6 * mesh m + mesh m ^ 3 * b)
      (fun _ => p.coupling * mesh m ^ 3) ⟨0, h.1⟩ ⟨x, h.2⟩
  else 0

def summableMasses (p : Parameters) (m : ℕ) : Set ℝ :=
  {b | ∃ G : Site → ℝ, Summable G ∧ ∀ x,
    Tendsto (fun r => freePair p m b r x) atTop (𝓝 (G x))}

def criticalBare (p : Parameters) (m : ℕ) := sInf (summableMasses p m)

/-- Mass identification of [G] §7 in the convention b = 1 + μ + a(1). -/
def MassIdentification (p : Parameters) : Prop :=
  Tendsto (fun m => criticalBare p m - 1 - counterterm m p.coupling)
    atTop (𝓝 (criticalMass p))

/-- The ordered-phase part of Zhao (3.1). The quantity here is χ/N,
equal to V_L in Zhao §2. -/
def Zhao31 (p : Parameters) : Prop :=
  ∀ D τ : ℝ, 0 < D → 0 < τ → ∃ v : ℝ, 0 < v ∧
    ∀ᶠ l : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      |p.bare m - criticalBare p m| ≤ D → p.bare m ≤ criticalBare p m - τ →
      v ≤ Threshold.spatialSecond p p.mass m (Threshold.refIndex l)

/-- Zhao (6.1) at reference mass one, restricted to dyadic sides. -/
def Zhao61 (p : Parameters) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
    ∀ᶠ l : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      let s := Threshold.refIndex l
      |periodicCounterterm p m s - counterterm m p.coupling| ≤
        C * Real.exp (-c * side s)

/-- Zhao Lemma 6, (5.1), restricted to the dyadic grids and bare masses
used in §3. We include even the lower bound on V_L from Proposition 5.
Since L itself is a power of two, the divisibility test is L ∣ L/a.
On this sequence L/R = 2^(j+1), so the partition side l equals R. -/
def ZhaoLemma6 (p : Parameters) : Prop :=
  ∀ D v : ℝ, 0 < D → 0 < v → ∀ n : ℕ, ∀ γ : ℝ, 0 < γ →
    ∃ θ : ℝ, θ ∈ Ioo (0:ℝ) 1 ∧
      ∀ᶠ j : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        let s := index n j
        let L := length n j
        let μ := (periodic p m s).toMeasure
        24 * width n < L → L / width n = 2^(j+1) →
        side s ∣ period m s →
        |p.bare m - periodicCounterterm p m s| ≤ D →
        v ≤ Threshold.spatialSecond p p.mass m s →
        ∀ k : ℕ, Even k → 2 ≤ k → (k : ℝ) ≤ θ * L ^ 3 →
          eLpNorm (Grid.I m n j) k (μ.prod μ) ≤ ENNReal.ofReal (γ * L ^ 3)

/-- The fixed shift 1 + μ must be included in the uniform bound. -/
theorem Zhao61.bare_bound (h : Zhao61 p) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ l : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      |p.bare m - periodicCounterterm p m (Threshold.refIndex l)| ≤ D := by
  obtain ⟨C, c, hC, hc, h⟩ := h
  refine ⟨|1 + p.mass| + C + 1, by positivity, ?_⟩
  filter_upwards [h] with l hl
  filter_upwards [hl] with m hm
  let s := Threshold.refIndex l
  have he : Real.exp (-c * side s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hdiff : |periodicCounterterm p m s - counterterm m p.coupling| ≤ C :=
    hm.trans (mul_le_of_le_one_right hC he)
  unfold Parameters.bare
  rw [add_sub_assoc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm]
  exact (add_le_add le_rfl hdiff).trans (le_add_of_nonneg_right zero_le_one)

theorem Zhao31.second (h : Zhao31 p) (hid : MassIdentification p) (hsub : p.mass < criticalMass p) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ l : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      v ≤ Threshold.spatialSecond p p.mass m (Threshold.refIndex l) := by
  let τ := (criticalMass p - p.mass) / 2
  let D := criticalMass p - p.mass + 1
  have hτ : 0 < τ := by unfold τ; linarith
  have hD : 0 < D := by unfold D; linarith
  obtain ⟨v, hv, h⟩ := h D τ hD hτ
  have hu := hid.eventually (gt_mem_nhds (show criticalMass p < p.mass + D by unfold D; linarith))
  have hl := hid.eventually (lt_mem_nhds (show p.mass + τ < criticalMass p by unfold τ; linarith))
  refine ⟨v, hv, ?_⟩
  filter_upwards [h] with l hlt
  filter_upwards [hlt, hu, hl] with m hm ha hb
  apply hm
  · rw [abs_le]
    unfold Parameters.bare
    constructor <;> linarith
  · unfold Parameters.bare
    linarith

theorem block_ratio (n j : ℕ) : length n j / width n = 2^(j+1) := by
  rw [length_eq, count, pow_succ]
  push_cast
  have hr := width_pos n
  field_simp

theorem ZhaoLemma6.t1 (hz : ZhaoLemma6 p) (h31 : Zhao31 p) (h61 : Zhao61 p)
    (hid : MassIdentification p) (hsub : p.mass < criticalMass p) : ZhaoT1 p := by
  obtain ⟨D, hD, hd⟩ := h61.bare_bound
  obtain ⟨v, hv, hsecond⟩ := h31.second hid hsub
  intro n γ hγ
  obtain ⟨θ, hθ, h⟩ := hz D v hD hv n γ hγ
  refine ⟨θ, hθ.1, ?_⟩
  have hl : Tendsto (fun j : ℕ => n + j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left j n) tendsto_id
  have hL : Tendsto (length n) atTop atTop := Threshold.ref_tendsto.comp hl
  filter_upwards [h, hl.eventually hd, hl.eventually hsecond,
    hL.eventually (eventually_gt_atTop (64 * width n)), eventually_ge_atTop 3]
      with j hj hdj hvj hlarge hj₀
  filter_upwards [hj, hdj, hvj] with m hm hdm hvm
  intro k he hk hvol
  have hr := width_pos n
  have hp : 0 < length n j := by linarith
  have hj' : 3 ≤ count j := hj₀.trans Nat.lt_two_pow_self.le
  have hb := hm (by linarith) (block_ratio n j) (dvd_mul_right _ _) hdm hvm k he hk hvol
  rw [show Grid.I m n j = separatedMark m n j from funext (Grid.I_eq (by omega))] at hb
  exact fullMoment_le (by positivity) he hk hb

end Ordered.TwoCopy
end
