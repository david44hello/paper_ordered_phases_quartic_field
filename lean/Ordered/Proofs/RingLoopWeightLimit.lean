-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWeightSlice

/-! Sections 9 and 11. For every ensemble of oscillators and all bounded
coefficients the cutoffs of the loop interaction converge almost surely to
the full interaction. The deterministic row bounds suffice. No moment above
the second and no hypercontractivity is used. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal Real
namespace Ordered.RingLoop
open RingModes Longitude Thermal

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

/-- Grids with two time steps at least and with any number of longitudes. -/
def fineGrid (i : ℕ) : Grid b R :=
  let N := max 2 ⌈b*(i+1)/(R*(2*π))⌉₊
  { m := i+1
    N := N
    e := b/N
    hm := Nat.succ_pos i
    hN := two_pos.trans_le (le_max_left _ _)
    he := div_pos P.period (Nat.cast_pos.mpr (two_pos.trans_le (le_max_left _ _)))
    period := mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr (two_pos.trans_le (le_max_left _ _)).ne')
    aspect := by
      have hN : (0:ℝ) < N := Nat.cast_pos.mpr (two_pos.trans_le (le_max_left _ _))
      have hr : 0 < R*(2*π) := mul_pos P.pos (by positivity)
      have hc : b*(i+1)/(R*(2*π)) ≤ N :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      rw [div_le_iff₀ hr] at hc
      rw [← mul_div_assoc,div_le_div_iff₀ hN (by positivity)]
      push_cast
      linarith }

theorem fineGrid_limit : Tendsto (fun i => (fineGrid P i).m) atTop atTop :=
  tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id

theorem fineGrid_steps (i : ℕ) : 2 ≤ (fineGrid P i).N := le_max_left _ _

variable {P} (Z : Oscillators P (1*b))

/-- The circle data of an arbitrary ensemble. -/
def circleData : CircleData P.data P.M P.labels b where
  Y := Z.interaction
  sites := Z.sites one_pos
  data l := by
    have h := (Z.circle one_pos).data l
    change (P.scaled 1 one_pos).OnCircle P.M (1*b) l (Z.sites one_pos l) at h
    rw [P.scaled_one,one_mul] at h
    exact h
  action _ := ae_of_all _ fun _ => rfl
  increments _ _ _ h := (Z.blocks one_pos).increment h
  value := ae_of_all _ fun _ => rfl

variable {B : Coefficients (Labels n b)} {l A : ℝ} (hl : 0 < l) (hB : B.Bounded l A)
  (hm : ∀ m, Measurable (fun x : Labels n b => P.M.contVariance m (P.data.x x.1)))

/-- The same coefficients at every grid. -/
def steady : (P.firstW (fineGrid P) (circleData Z) (fineGrid_steps P)).Change where
  A _ := B
  B := B
  lower := l
  cap := A
  pos := hl
  grid_bound _ := hB
  limit_bound := hB
  grid_mv i k := by
    let W := P.firstW (fineGrid P) (circleData Z) (fineGrid_steps P)
    have e : (W.grid k i).v =
        fun t => P.M.gridVariance (fineGrid P i) k (P.data.x t.1) := funext (W.grid_data k i).v
    change Measurable (W.grid k i).v
    rw [e]
    exact (measurable_of_countable (fun j => P.M.gridVariance (fineGrid P i) k
      (P.data.x j))).comp measurable_fst
  limit_mv k := hm k
  leading _ := tendsto_const_nhds
  cubic _ := tendsto_const_nhds
  mass _ := tendsto_const_nhds

include hl hB hm

theorem cutoffs_converge :
    (∀ k, ∀ᵐ z : Z.Ω ∂Z.μ, Integrable (B.point (Z.sites one_pos) k z) P.labels) ∧
    ∀ᵐ z : Z.Ω ∂Z.μ, Tendsto (fun k => B.integral P.labels (Z.sites one_pos) k z) atTop
      (𝓝 ((B.law P.labels (Z.sites one_pos) hm).V z)) := by
  let Q := steady Z hl hB hm
  have hu := fineGrid_limit P
  have hb (k : ℕ) : ∃ a, (Q.limit k).dataBound a := by
    obtain ⟨a,_,h⟩ := (Q.fixed hu P.period k).bounded
    exact ⟨a,h⟩
  constructor
  · intro k
    obtain ⟨a,ha⟩ := hb k
    obtain ⟨D,hD⟩ := GaussianSites.uniform_second (T := Labels n b) a
    let F := (Q.limit k).process (hD _ ha)
    have hs := (F.joint_sq P.labels).prod_right_ae
    filter_upwards [hs] with z hz
    have hf : Measurable (B.point (Z.sites one_pos) k z) :=
      (B.joint (Z.sites one_pos) k (hm k)).comp (measurable_const.prodMk measurable_id)
    exact ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hz).integrable one_le_two
  · obtain ⟨D,H,_,hr⟩ := Q.rows hu P.period P.uniformTime.time (fun i k _ m hk => by
      let _ : NeZero (fineGrid P i).N := ⟨(fineGrid P i).hN.ne'⟩
      exact P.increment (fineGrid P i) (N := (fineGrid P i).N) hk 1) (circleData Z).increments
    let K := 1 + √|100 * D^2 * H|
    have hc : 0 < K := by unfold K; positivity
    have hk : 100 * D^2 * H ≤ K^2 := by
      unfold K
      nlinarith [Real.sq_sqrt (abs_nonneg (100 * D^2 * H)),Real.sqrt_nonneg |100 * D^2 * H|,
        le_abs_self (100 * D^2 * H)]
    have hq : Q.law.FiniteTail K := (hr.nested hb hk).finiteTail hb (fun _ => ae_of_all _ fun _ => rfl)
    exact hq.tendsto_ae hc

end Ordered.RingLoop
end
