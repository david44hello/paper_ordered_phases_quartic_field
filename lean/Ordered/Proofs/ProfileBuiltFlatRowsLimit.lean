-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlatRowsMajor

/-! Pointwise limits of the lattice Green functions, and of the cells of a fixed point, as the spacing goes to zero. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built.Flat
open LineWalk

/-! Cells. -/

theorem cell_error {ε : ℝ} (he : 0 < ε) (x : X) (d : Fin 3) :
    0 ≤ x d - (⌊x d/ε⌋:ℝ)*ε ∧ x d - (⌊x d/ε⌋:ℝ)*ε ≤ ε := by
  have h1 := (le_div_iff₀ he).mp (Int.floor_le (x d/ε))
  have h2 := (div_lt_iff₀ he).mp (Int.lt_floor_add_one (x d/ε))
  constructor <;> linarith

theorem cell_near {ε : ℝ} (he : 0 < ε) (x : X) : ‖x - pos ε (cell ε x)‖ ≤ ε := by
  refine (pi_norm_le_iff_of_nonneg he.le).mpr fun d => ?_
  obtain ⟨h1,h2⟩ := cell_error he x d
  change |x d - (⌊x d/ε⌋:ℝ)*ε| ≤ ε
  exact abs_le.mpr ⟨by linarith,h2⟩

theorem pair_near {ε : ℝ} (he : 0 < ε) (x y : X) :
    ‖(y - x) - pos ε (cell ε y - cell ε x)‖ ≤ ε := by
  refine (pi_norm_le_iff_of_nonneg he.le).mpr fun d => ?_
  obtain ⟨h1,h2⟩ := cell_error he x d
  obtain ⟨h3,h4⟩ := cell_error he y d
  change |y d - x d - ((⌊y d/ε⌋ - ⌊x d/ε⌋ : ℤ):ℝ)*ε| ≤ ε
  push_cast
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem radius_le {ε : ℝ} {x p : X} (h : ‖x - p‖ ≤ ε) : ‖x‖ ≤ ε + ‖p‖ := by
  have := norm_le_norm_add_norm_sub' x p
  linarith

section Limits
variable {ι : Type*} {l : Filter ι} {ε q : ι → ℝ} {q₀ : ℝ}

theorem near_limit {f : ι → X} {x : X} (h0 : Tendsto ε l (𝓝 0))
    (h : ∀ᶠ i in l, ‖x - f i‖ ≤ ε i) : Tendsto f l (𝓝 x) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (h.mono fun i hi => ?_) h0)
  rwa [norm_sub_rev]

/-- The continuum Green function and the diagonal limit, as Laplace integrals. -/
def field (q : ℝ) (x : X) : ℝ := ∫ s in Ioi (0:ℝ), exp (-q*s)*(gauss s (x 0)*gauss s (x 1)*gauss s (x 2))
def corner (q : ℝ) : ℝ := ∫ s in Ioi (0:ℝ), (exp (-1*s) - exp (-q*s))*(gauss s 0*gauss s 0*gauss s 0)

variable [l.IsCountablyGenerated] (he : ∀ᶠ i in l, 0 < ε i) (h0 : Tendsto ε l (𝓝 0))
    (hq₀ : 0 < q₀) (hq : Tendsto q l (𝓝 q₀))

include he h0 in
theorem box_limit {z : ι → Z} {x : X} (hz : Tendsto (fun i => pos (ε i) (z i)) l (𝓝 x)) {s : ℝ}
    (hs : 0 < s) : Tendsto (fun i => box (ε i) s (z i)) l
      (𝓝 (gauss s (x 0)*gauss s (x 1)*gauss s (x 2))) := by
  have h (d : Fin 3) : Tendsto (fun i => heat (ε i) s (z i d)) l (𝓝 (gauss s (x d))) :=
    heat_limit hs he h0 ((tendsto_pi_nhds.mp hz) d)
  exact ((h 0).mul (h 1)).mul (h 2)

include he h0 hq₀ hq in
theorem kernel_limit {z : ι → Z} {x : X} (hz : Tendsto (fun i => pos (ε i) (z i)) l (𝓝 x))
    (hx : x ≠ 0) : Tendsto (fun i => kernel (q i) (ε i) (z i)) l (𝓝 (field q₀ x)) := by
  have hr : 0 < ‖x‖/2 := half_pos (norm_pos_iff.mpr hx)
  have hk : 0 < q₀/2 := half_pos hq₀
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => 74*weight (q₀/2) s/(‖x‖/2)^2)
    (he.mono fun i hi => layer_measurable _ hi _) ?_
    (((weight_integrable hk).const_mul 74).div_const _)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_))
  · filter_upwards [he,hq.eventually (lt_mem_nhds (half_lt_self hq₀)),
      hz.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hx)))] with i h1 h2 h3
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
    have hs' : 0 < s := hs
    have h4 := layer_bound h1 h2.le hs' (z i)
    have h5 := layer_nonneg (q i) h1 hs' (z i)
    rw [Real.norm_of_nonneg h5,le_div_iff₀ (by positivity),mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h5) h4
    have h6 : (‖x‖/2)^2 ≤ ‖pos (ε i) (z i)‖^2 := by gcongr
    nlinarith [sq_nonneg (ε i)]
  · have hs' : 0 < s := hs
    exact ((continuous_exp.tendsto _).comp (hq.neg.mul_const s)).mul (box_limit he h0 hz hs')

include he h0 hq₀ hq in
theorem corner_limit : Tendsto (fun i => delta (q i) (ε i) 0) l (𝓝 (corner q₀)) := by
  let κ := min (q₀/2) 1
  have hk : 0 < κ := lt_min (half_pos hq₀) one_pos
  let K := |1-q₀|+1
  have hz : Tendsto (fun i => pos (ε i) (0:Z)) l (𝓝 0) :=
    tendsto_const_nhds.congr fun i => by funext d; simp [pos]
  have h : Tendsto (fun i => ∫ s in Ioi (0:ℝ), (exp (-1*s) - exp (-(q i)*s))*box (ε i) s 0) l
      (𝓝 (corner q₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => K*(s^(-(1/2):ℝ)*exp (-κ*s))) ?_ ?_
      ((power_integrable hk (by norm_num : (-1:ℝ) < -(1/2))).const_mul K)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_))
    · filter_upwards [he] with i hi
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (by fun_prop : Continuous fun s => exp (-1*s) - exp (-(q i)*s)).continuousOn.mul
        ((box_continuous hi 0).mono Ioi_subset_Ici_self)
    · have h1 : Tendsto (fun i => |1-q i|) l (𝓝 |1-q₀|) := (hq.const_sub 1).abs
      filter_upwards [he,hq.eventually (lt_mem_nhds (half_lt_self hq₀)),
        h1.eventually (gt_mem_nhds (lt_add_one _))] with i hi h2 h3
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
      have hs' : 0 < s := hs
      have h4 := exp_change hs' (min_le_right (q₀/2) 1) ((min_le_left (q₀/2) 1).trans h2.le)
      have h5 := box_root hi hs' 0
      have h6 := box_nonneg hi hs'.le 0
      rw [norm_mul,Real.norm_of_nonneg h6,← inv_root hs']
      calc
        _ ≤ |1-q i| * s*exp (-κ*s)*box (ε i) s 0 := by gcongr; exact h4
        _ = |1-q i| * (exp (-κ*s)*(s*box (ε i) s 0)) := by ring
        _ ≤ K*(exp (-κ*s)*(√s)⁻¹) := by gcongr
        _ = _ := by ring
    · have hs' : 0 < s := hs
      exact (tendsto_const_nhds.sub ((continuous_exp.tendsto _).comp (hq.neg.mul_const s))).mul
        (by simpa using box_limit he h0 hz hs')
  refine h.congr' ?_
  filter_upwards [he,hq.eventually (lt_mem_nhds hq₀)] with i hi hi'
  exact (delta_integral hi' hi 0).symm

end Limits

/-- A quantity with joint limits at zero spacing has a continuous limit. -/
theorem continuous_of_joint {F : ℝ → ℝ → ℝ} {h : ℝ → ℝ} (H : ∀ p, 0 < p →
    Tendsto (fun u : ℝ × ℝ => F u.1 u.2) (𝓝[>] 0 ×ˢ 𝓝 p) (𝓝 (h p))) : ContinuousOn h (Ioi 0) := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  refine (closed_nhds_basis (h p)).tendsto_right_iff.mpr fun V hV => ?_
  have h1 := (H p hp).eventually hV.1
  have h2 := (Filter.eventually_swap_iff.mp h1).curry
  filter_upwards [h2,lt_mem_nhds hp] with r hr hr'
  have h3 : Tendsto (fun e : ℝ => F e r) (𝓝[>] 0) (𝓝 (h r)) :=
    (H r hr').comp (tendsto_id.prodMk tendsto_const_nhds)
  exact hV.2.mem_of_tendsto h3 hr

end Ordered.Profile.Built.Flat
end
