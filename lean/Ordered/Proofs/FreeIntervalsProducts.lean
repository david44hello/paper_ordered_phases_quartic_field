-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsEndpoint

/-! §22. One or two ordinary midpoint partitions on the same free path. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings LineOperator

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}

namespace Profile
variable {v : ℝ → Λ → ℝ} (D : Profile ν v) {a b c : ℝ}

def exactWeight (h : a < b) : Weight ν where
  W := D.weight a b
  meas := (Lp.stronglyMeasurable (D.integral a b)).measurable.neg.exp
  nonneg := ae_of_all _ fun _ => (Real.exp_pos _).le
  int := (D.mem_weight h le_rfl (by norm_num)).integrable le_rfl

def approxWeight (h : a < b) (m : ℕ) : Weight ν where
  W := weights v a b m
  meas := (action_meas D.measurable _ _ _).neg.exp
  nonneg := ae_of_all _ fun _ => (Real.exp_pos _).le
  int := (D.mem_weights h le_rfl (by norm_num) m).integrable le_rfl

include D in
theorem mem_mul (h : a < b) (k : b < c) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) (i : ℕ) :
    MemLp (weights v a b i * weights v b c i) p ν := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let := twice p
  have hq := (two_fact p).out
  have hf : 2 * p ≠ ∞ := by finiteness
  exact (D.mem_weights h hq hf i).mul (D.mem_weights k hq hf i)

def twoWeights (h : a < b) (k : b < c) (i : ℕ) : Weight ν where
  W := weights v a b i * weights v b c i
  meas := (D.approxWeight h i).meas.mul (D.approxWeight k i).meas
  nonneg := ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  int := (D.mem_mul h k le_rfl (by norm_num) i).integrable le_rfl

/-- The limiting law is the same even if a fixed split is retained in every partition. -/
theorem converge_mul (h : a < b) (k : b < c) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) :
    Tendsto (fun i => eLpNorm ((D.twoWeights h k i).W - D.weight a c) p ν) atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let := twice p
  have hq := (two_fact p).out
  have hf : 2 * p ≠ ∞ := by finiteness
  let Q := 2*p
  let A := weights v a b
  let B := weights v b c
  let U := D.weight a b
  let T := D.weight b c
  let C := ⨆ i, eLpNorm (B i) Q ν
  have hC : C ≠ ∞ := (D.uniform k hq hf).iSup_eLpNorm_lt.ne
  have hU : eLpNorm U Q ν ≠ ∞ := (D.mem_weight h hq hf).eLpNorm_lt_top.ne
  have h₁ := ENNReal.Tendsto.mul_const (D.converge h hq hf) (Or.inr hC)
  have h₂ := ENNReal.Tendsto.const_mul (D.converge k hq hf) (Or.inr hU)
  rw [zero_mul] at h₁
  rw [mul_zero] at h₂
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  refine tendsto_nhds_bot_mono h₃ ?_
  filter_upwards with i
  have e : ((D.twoWeights h k i).W - D.weight a c) =ᵐ[ν]
      (A i - U) * B i + U * (B i - T) := by
    filter_upwards [D.multiplicative a b c] with x hx
    change A i x * B i x - D.weight a c x = _
    rw [hx]
    simp only [U,T,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
    ring
  rw [eLpNorm_congr_ae e]
  have bound (f g : Λ → ℝ) : eLpNorm (f*g) p ν ≤ eLpNorm f Q ν * eLpNorm g Q ν :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := g) (p := Q) (q := Q)
      (zero_lt_one.trans_le hp)
  exact (eLpNorm_add_le hp).trans (add_le_add
    ((bound _ _).trans (mul_le_mul' le_rfl (le_iSup (fun i => eLpNorm (B i) Q ν) i)))
    (bound _ _))

end Profile

namespace Flow
variable (F : Flow S ν) {V : ℝ → Energy S} (D : Profile ν (F.density V)) {a b c : ℝ}

def transfer (h : a < b) : Op μ :=
  F.weighted h (D.exactWeight h) (D.mem_weight h (one_le h) ENNReal.ofReal_ne_top)

def U (a b : ℝ) : Op μ := if h : a < b then F.transfer D h else 1

theorem diag (a : ℝ) : F.U D a a = 1 := by simp [U]

theorem eq_transfer (h : a < b) : F.U D a b = F.transfer D h := dite_eq_left h

/-- Feynman–Kac matrix element for all square-integrable tests. -/
theorem matrix (h : a < b) (u v : H μ) :
    ⟪u,F.U D a b v⟫_ℂ =
    ∫ ω, (D.weight a b ω : ℂ) * (conj (u (F.x a ω)) * v (F.x b ω)) ∂ν := by
  rw [F.eq_transfer D h]
  exact (F.law h).matrix (D.exactWeight h) (conjugate h) (F.free_moment h)
    (D.mem_weight h (one_le h) ENNReal.ofReal_ne_top) u v

def kernel (h : a < b) := (F.law h).kernel (D.exactWeight h)

theorem represents (h : a < b) : Represents (F.kernel D h) (F.U D a b) := by
  rw [F.eq_transfer D h]
  exact (F.law h).represents (D.exactWeight h) (conjugate h) (F.free_moment h)
    (D.mem_weight h (one_le h) ENNReal.ofReal_ne_top)

theorem kernel_mem (h : a < b) : MemLp (F.kernel D h) 2 (μ.prod μ) :=
  (F.law h).kernel_mem (D.exactWeight h) (conjugate h) (F.free_moment h)
    (D.mem_weight h (one_le h) ENNReal.ofReal_ne_top)

theorem joint (h : a < b) :
    Joint ((D.exactWeight h).weighted.map (F.pair a b)) (F.U D a b) := by
  rw [F.eq_transfer D h]
  exact (F.law h).joint (D.exactWeight h) (conjugate h) (F.free_moment h)
    (D.mem_weight h (one_le h) ENNReal.ofReal_ne_top)

def approxKernel (h : a < b) (i : ℕ) := (F.law h).kernel (D.approxWeight h i)

theorem product_eq (h : a < b) (i : ℕ) :
    Mesh.product V a (sub_pos.mpr h) i = F.weighted h (D.approxWeight h i)
      (D.mem_weights h (one_le h) ENNReal.ofReal_ne_top i) :=
  (F.sampled V h i).identify (W := D.approxWeight h i) h _

theorem approx_represents (h : a < b) (i : ℕ) :
    Represents (F.approxKernel D h i) (Mesh.product V a (sub_pos.mpr h) i) := by
  rw [F.product_eq D h]
  exact (F.law h).represents (D.approxWeight h i) (conjugate h) (F.free_moment h) _

theorem approx_mem (h : a < b) (i : ℕ) : MemLp (F.approxKernel D h i) 2 (μ.prod μ) :=
  (F.law h).kernel_mem (D.approxWeight h i) (conjugate h) (F.free_moment h)
    (D.mem_weights h (one_le h) ENNReal.ofReal_ne_top i)

/-- Hilbert–Schmidt convergence and the ordinary operator norm convergence
needed in ProcessLoop, for the very same ordered products. -/
theorem convergence (h : a < b) :
    Tendsto (fun i => HS.size μ (F.approxKernel D h i - F.kernel D h)) atTop (𝓝 0) ∧
    Tendsto (Mesh.product V a (sub_pos.mpr h)) atTop (𝓝 (F.U D a b)) := by
  rw [F.eq_transfer D h]
  have hc := (F.law h).convergence (D.exactWeight h) (conjugate h) (F.free_moment h)
    (D.mem_weight h (one_le h) ENNReal.ofReal_ne_top) (D.approxWeight h)
    (D.mem_weights h (one_le h) ENNReal.ofReal_ne_top)
    (D.converge h (one_le h) ENNReal.ofReal_ne_top)
  exact ⟨hc.1,hc.2.congr (fun i => (F.product_eq D h i).symm)⟩

theorem split_pos (h : a < b) (k : b < c) :
    F.U D a b * F.U D b c = F.U D a c := by
  have hc := (F.law (h.trans k)).convergence (D.exactWeight (h.trans k))
    (conjugate (h.trans k)) (F.free_moment (h.trans k))
    (D.mem_weight (h.trans k) (one_le (h.trans k)) ENNReal.ofReal_ne_top) (D.twoWeights h k)
    (D.mem_mul h k (one_le (h.trans k)) ENNReal.ofReal_ne_top)
    (D.converge_mul h k (one_le (h.trans k)) ENNReal.ofReal_ne_top)
  rw [F.eq_transfer D (h.trans k)]
  refine tendsto_nhds_unique
    (((F.convergence D h).2.mul (F.convergence D k).2).congr ?_) hc.2
  intro i
  exact ((F.sampled V h i).mul (F.sampled V k i)).identify
    (W := D.twoWeights h k i) (h.trans k)
      (D.mem_mul h k (one_le (h.trans k)) ENNReal.ofReal_ne_top i)

theorem split (h : a ≤ b) (k : b ≤ c) : F.U D a b * F.U D b c = F.U D a c := by
  rcases h.eq_or_lt with rfl|h
  · rw [F.diag,one_mul]
  rcases k.eq_or_lt with rfl|k
  · rw [F.diag,mul_one]
  exact F.split_pos D h k

theorem trace_finite (h : a < b) : HS.traceNorm (F.U D a b) < ∞ := by
  obtain ⟨c,hc,kc⟩ := exists_between h
  rw [← F.split_pos D hc kc]
  exact HS.trace_finite (F.represents D hc) (F.represents D kc)
    (F.kernel_mem D hc) (F.kernel_mem D kc)

theorem trace_convergence (h : a < b) (k : b < c) :
    Tendsto (fun i => HS.traceNorm (Mesh.product V a (sub_pos.mpr h) i *
      Mesh.product V b (sub_pos.mpr k) i - F.U D a c)) atTop (𝓝 0) := by
  rw [← F.split_pos D h k]
  exact HS.trace_convergence (F.represents D h) (F.represents D k)
    (F.kernel_mem D h) (F.kernel_mem D k)
    (F.approx_represents D h) (F.approx_represents D k)
    (F.approx_mem D h) (F.approx_mem D k)
    (F.convergence D h).1 (F.convergence D k).1

end Flow

end Ordered.MeridianApprox.FreeIntervals
end
