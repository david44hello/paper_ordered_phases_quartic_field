-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingCubeBound
public import Ordered.Proofs.LatitudeGeoZoneFrame

/-! The ring residual for a general Lipschitz profile in place of the physical one. The bound is uniform in the profile, in the number of rings and in all sufficiently fine time grids. No data of an annulus enter. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal

namespace Ordered.Charts.Physical

namespace LipProfile
variable {Q : Physical} {Λ : ℝ} {a : ℝ → ℝ} (h : Q.LipProfile Λ a)
include h

theorem weaken : Q.LipProfile |Λ| a :=
  ⟨h.range,fun s hs t ht => (h.lip s hs t ht).trans
    (mul_le_mul_of_nonneg_right (le_abs_self Λ) (abs_nonneg _)),h.ends⟩

theorem continuousOn : ContinuousOn a (Icc 0 Q.period) := by
  refine LipschitzOnWith.continuousOn (K := Λ.toNNReal) (LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_)
  rw [Real.dist_eq,Real.dist_eq]
  exact (h.lip s hs t ht).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Λ) (abs_nonneg _))

/-- Across the cut the two ends of the period are joined. -/
theorem circle (hΛ : 0 ≤ Λ) {N : ℕ} [NeZero N] (i j : ZMod N) :
    |a (Q.instant i) - a (Q.instant j)| ≤ Λ * CircleHeat.distance (Q.dt N) i j := by
  have hp := Q.period_pos
  have hi := Q.instant_mem i
  have hj := Q.instant_mem j
  have h0 : (0:ℝ) ∈ Icc 0 Q.period := ⟨le_rfl,hp.le⟩
  have h1 : Q.period ∈ Icc 0 Q.period := ⟨hp.le,le_rfl⟩
  rw [Q.physical_distance]
  have hw : TimeLift.winding i j = 0 ∨ TimeLift.winding i j = 1 ∨ TimeLift.winding i j = -1 := by
    unfold TimeLift.winding
    split_ifs <;> simp
  rcases hw with hw | hw | hw <;> rw [hw]
  · have he := h.lip _ hi _ hj
    simpa [abs_sub_comm (Q.instant i)] using he
  · have e1 := h.lip _ hi _ h1
    have e2 := h.lip _ h0 _ hj
    have x1 : |Q.instant i - Q.period| = Q.period - Q.instant i := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hi.2)
    have x2 : |0 - Q.instant j| = Q.instant j := by
      rw [abs_sub_comm,sub_zero]
      exact abs_of_nonneg hj.1
    have x3 : |Q.instant j + ((1:ℤ):ℝ) * Q.period - Q.instant i| =
        Q.instant j + Q.period - Q.instant i := by
      rw [Int.cast_one,one_mul]
      exact abs_of_nonneg (by linarith [hi.2,hj.1])
    rw [← h.ends,x1] at e1
    rw [x2] at e2
    rw [x3]
    exact (abs_sub_le _ (a 0) _).trans ((add_le_add e1 e2).trans_eq (by ring))
  · have e1 := h.lip _ hi _ h0
    have e2 := h.lip _ h1 _ hj
    have x1 : |Q.instant i - 0| = Q.instant i := by
      rw [sub_zero]
      exact abs_of_nonneg hi.1
    have x2 : |Q.period - Q.instant j| = Q.period - Q.instant j :=
      abs_of_nonneg (sub_nonneg.mpr hj.2)
    have x3 : |Q.instant j + ((-1:ℤ):ℝ) * Q.period - Q.instant i| =
        Q.instant i + Q.period - Q.instant j := by
      rw [abs_sub_comm,Int.cast_neg,Int.cast_one,abs_of_nonneg (by linarith [hi.1,hj.2])]
      ring
    rw [x1] at e1
    rw [← h.ends,x2] at e2
    rw [x3]
    exact (abs_sub_le _ (a 0) _).trans ((add_le_add e1 e2).trans_eq (by ring))

theorem bounds (hΛ : 0 ≤ Λ) {N : ℕ} [NeZero N] :
    Q.ProfileBounds (N := N) 5 Λ (fun i => a (Q.instant i)) := by
  refine ⟨fun i => ?_,h.circle hΛ⟩
  have hr := h.range _ (Q.instant_mem i)
  rw [abs_of_nonneg (zero_le_one.trans hr.1)]
  exact hr.2

end LipProfile

theorem dR_bound (Q : Physical) : ∃ c : ℝ, ∀ x ∈ Icc (1:ℝ) 5, |Q.dR x| ≤ c := by
  have hc : ContinuousOn Q.dR (Icc 1 5) := by
    unfold dR B J
    have hl : ContinuousOn Real.log (Icc (1:ℝ) 5) :=
      continuousOn_log.mono fun x hx => (zero_lt_one.trans_le hx.1).ne'
    fun_prop
  obtain ⟨c,h⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨c,fun x hx => by simpa using h x hx⟩

end Ordered.Charts.Physical

namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying Charts Charts.Latitude

variable (Q : Charts.Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < Q.period)
    {n : ℕ} (H : Model n Q.R Q.period) (g : Grid Q.period Q.R) [NeZero g.N] [NeZero g.m]

/-- The smooth factor on the sites of one ring grid. -/
abbrev profileFactor : IndexAt n g → ℝ := (physicalClock Q g hℓ hT).factor

theorem profile_valid (hN : 2 ≤ g.N) :
    ((H.native g).change (profileFactor Q hℓ hT g)).Valid :=
  (H.native_valid g hN Q.period_lower).change (physicalClock Q g hℓ hT).pos

/-- The resolvent of the transformed ring grid. -/
abbrev profileC (hN : 2 ≤ g.N) := (profile_valid Q hℓ hT H g hN).C

/-- The quartic coefficient λa/f on the sites. -/
def profileK (a : ℝ → ℝ) (y : IndexAt n g) := Q.k (a (timeAt g y)) (profileFactor Q hℓ hT g y)

/-- The exact residual of the ring grid for the profile a. -/
def profileResidual (hN : 2 ≤ g.N) (a : ℝ → ℝ) (y : IndexAt n g) : ℝ :=
  let f := profileFactor Q hℓ hT g
  let C := profileC Q hℓ hT H g hN
  let k := profileK Q hℓ hT g a
  let G := (H.native g).change f
  Q.ringE (a (timeAt g y)) (f y) ((H.native g).pot f y) (C y y - (H.S g).v y.2 / f y)
    (Charts.Physical.bracket (k y) (H.Jg g unitWeight y.2.1 0 - G.row C 1 y) (G.increment C k y))

theorem profileFactor_range (y : IndexAt n g) :
    1 ≤ profileFactor Q hℓ hT g y ∧ profileFactor Q hℓ hT g y ≤ 25 :=
  (physicalClock Q g hℓ hT).range y.1

include H in
theorem profile_rings : 2 ≤ n := H.rings

theorem profileC_ring (hN : 2 ≤ g.N) (y z : IndexAt n g) : profileC Q hℓ hT H g hN y z =
    (Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N).C (position Q g n y) (position Q g n z) :=
  (changed_relabel Q H g hℓ hT).inverse _ (Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N).ok y z

theorem profile_time (y : IndexAt n g) : timeAt g y = Q.instant (position Q g n y).1 :=
  (instant_eq g Q rfl y.1).symm

/-- The nearest image and the resolvent differ by a bounded kernel, for all rings and grids. -/
theorem profile_near : ∃ c : ℝ, 0 ≤ c ∧ ∀ {n : ℕ} (H : Model n Q.R Q.period)
    (g : Grid Q.period Q.R) [NeZero g.N] [NeZero g.m] (hN : 2 ≤ g.N) (y z : IndexAt n g),
    |H.near g (profileFactor Q hℓ hT g) y z - profileC Q hℓ hT H g hN y z| ≤ c := by
  obtain ⟨c,hc⟩ := Q.ring_difference hℓ hT
  obtain ⟨S,hS,hr⟩ := (Q.smoothFactor ℓ hℓ hT).uniform_lipschitz
  refine ⟨|S*gapCost Q.period + imageCost + c|,abs_nonneg _,fun {n} H g _ _ hN y z => ?_⟩
  refine (H.near_bound g (profileFactor_range Q hℓ hT g) Q.period_lower hS (fun y z => ?_)
    (profileC Q hℓ hT H g hN) (c := c) (fun y z => ?_) y z).trans (le_abs_self _)
  · have hh := hr g.N (cyclicIndex g.N y.1) (cyclicIndex g.N z.1)
    rw [gap_distance Q g] at hh
    change |√((Q.smoothFactor ℓ hℓ hT).f _) - √((Q.smoothFactor ℓ hℓ hT).f _)| ≤ _
    rw [Charts.Factor.root,Charts.Factor.root,abs_sub_comm]
    exact hh
  · rw [profileC_ring,free_ring Q H g hN]
    exact hc n g.m g.N H.rings hN (position Q g n y) (position Q g n z)

def profileRow : ℝ := 7*(8 * √(ScaleEvolution.Conformal.costNash (4*16*spatialConstant)))

theorem profile_row (hN : 2 ≤ g.N) (y : IndexAt n g) :
    ∑ z, ((H.native g).change (profileFactor Q hℓ hT g)).w z * profileC Q hℓ hT H g hN y z ^ 2 ≤
      profileRow := by
  have hv := H.native_valid g hN Q.period_lower
  let _ : DecidableEq (IndexAt n g) := Classical.typeDecidableEq _
  have hp := ScaleEvolution.Conformal.changed_heat hv (H.native_markov Q.period_lower g hN)
    (profileFactor_range Q hℓ hT g) le_rfl
  have hr := freeResolvent_row_L2 hp (v := 1) le_rfl y
  rw [(hv.change (physicalClock Q g hℓ hT).pos).free_eq hp,Real.sqrt_one,inv_one,mul_one] at hr
  exact hr

/-- The line cube against the resolvent cube. The profile does not enter. -/
theorem profile_cube : ∃ c : ℝ, ∀ {n : ℕ} (H : Model n Q.R Q.period) (g : Grid Q.period Q.R)
    [NeZero g.N] [NeZero g.m] (hN : 2 ≤ g.N) (y : IndexAt n g),
    |H.Jg g unitWeight y.2.1 0 - ((H.native g).change (profileFactor Q hℓ hT g)).row
      (profileC Q hℓ hT H g hN) 1 y| ≤ c := by
  obtain ⟨c,-,hc⟩ := profile_near Q hℓ hT
  exact ⟨c*(2*(lineRow+profileRow)) + Q.period*(4*π*Q.R^2)*imageCost^3,
    fun {n} H g _ _ hN y => H.cube_bound g (profileFactor_range Q hℓ hT g) Q.period_lower y
      (hc H g hN y) (H.near_row g (profileFactor_range Q hℓ hT g) hN Q.period_lower y)
      (profile_row Q hℓ hT H g hN y)⟩

theorem profile_pot : ∃ (c : ℝ) (N₀ : ℕ), ∀ {n : ℕ} (H : Model n Q.R Q.period)
    (g : Grid Q.period Q.R) [NeZero g.N] [NeZero g.m], N₀ ≤ g.N → ∀ y : IndexAt n g,
    |(H.native g).pot (profileFactor Q hℓ hT g) y| ≤ c := by
  let F := Q.smoothFactor ℓ hℓ hT
  obtain ⟨N₀,hN⟩ := F.ring_uniform zero_lt_one
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 Q.period) F.potential_cont.continuousOn
  refine ⟨c+1,N₀,fun {n} H g _ _ hn y => ?_⟩
  have h := hN g.N hn n g.m (position Q g n y)
  have he : (H.native g).pot (profileFactor Q hℓ hT g) y =
      (Q.ring n g.m g.N).pot (fun x => F.f (Q.instant x.1)) (position Q g n y) :=
    (native_relabel Q H g).pot (Q.ringModel F n g.m g.N).f y
  have hb := hc _ (Q.instant_mem (position Q g n y).1)
  rw [Real.norm_eq_abs] at hb
  rw [he]
  rw [abs_lt] at h
  rw [abs_le] at *
  constructor <;> linarith [h.1,h.2,hb.1,hb.2]

theorem profileK_ring (a : ℝ → ℝ) : profileK Q hℓ hT g a =
    ((Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N).k Q (fun x => a (Q.instant x.1))) ∘
      position Q g n := by
  funext y
  rw [profileK,profile_time Q g y]
  rfl

theorem profile_increment {Λ : ℝ} (hΛ : 0 ≤ Λ) : ∃ c : ℝ, ∀ {n : ℕ} (H : Model n Q.R Q.period)
    (g : Grid Q.period Q.R) [NeZero g.N] [NeZero g.m] (hN : 2 ≤ g.N) (a : ℝ → ℝ),
    Q.LipProfile Λ a → ∀ y : IndexAt n g,
    |((H.native g).change (profileFactor Q hℓ hT g)).increment (profileC Q hℓ hT H g hN)
      (profileK Q hℓ hT g a) y| ≤ c := by
  obtain ⟨c,-,hc⟩ := Q.quartic_rows hℓ hT (B := 5) (L := Λ) (by norm_num) hΛ
  refine ⟨c,fun {n} H g _ _ hN a ha y => ?_⟩
  have h := (hc n g.m g.N H.rings _ (ha.bounds hΛ) (position Q g n y)).1
  have he := (changed_relabel Q H g hℓ hT).increment (profile_valid Q hℓ hT H g hN)
    (Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N).ok
    ((Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N).k Q (fun x => a (Q.instant x.1))) y
  rw [profileK_ring]
  exact (congrArg abs he).trans_le ((Finset.abs_sum_le_sum_abs _ _).trans h)

theorem profileK_range {Λ : ℝ} {a : ℝ → ℝ} (ha : Q.LipProfile Λ a) (y : IndexAt n g) :
    0 < profileK Q hℓ hT g a y ∧ profileK Q hℓ hT g a y ≤ Q.lam*5 := by
  have hf := (profileFactor_range Q hℓ hT g y).1
  have hr := ha.range _ (Q.instant_mem (position Q g n y).1)
  rw [← profile_time Q g y] at hr
  have hl := Q.hlam
  have h0 : 0 < Q.lam * a (timeAt g y) := mul_pos hl (zero_lt_one.trans_le hr.1)
  exact ⟨div_pos h0 (zero_lt_one.trans_le hf),(div_le_self h0.le hf).trans
    (mul_le_mul_of_nonneg_left hr.2 hl.le)⟩

/-- One bound for the ring residual for all profiles with a common Lipschitz constant,
all numbers of rings and all fine time grids. -/
theorem profile_bound (Λ : ℝ) : ∃ (d₀ : ℝ) (N₀ : ℕ), ∀ {n : ℕ}
    (H : Model n Q.R Q.period) (g : Grid Q.period Q.R) [NeZero g.N] [NeZero g.m]
    (hN : 2 ≤ g.N), N₀ ≤ g.N → ∀ a : ℝ → ℝ, Q.LipProfile Λ a → ∀ y : IndexAt n g,
      |profileResidual Q hℓ hT H g hN a y| ≤ d₀ := by
  obtain ⟨v,N₀,h₀⟩ := profile_pot Q hℓ hT
  obtain ⟨c₁,-,h₁⟩ := profile_near Q hℓ hT
  obtain ⟨c₂,h₂⟩ := profile_cube Q hℓ hT
  obtain ⟨c₃,h₃⟩ := profile_increment Q hℓ hT (abs_nonneg Λ)
  obtain ⟨c₄,h₄⟩ := Q.dR_bound
  refine ⟨v + 1 + c₄ + 12*(Q.lam*5)*c₁ + 96*((Q.lam*5)^2*c₂ + Q.lam*5*c₃),N₀,
    fun {n} H g _ _ hN hn a ha y => ?_⟩
  have e₀ := h₀ H g hn y
  have e₁ := h₁ H g hN y y
  have e₂ := h₂ H g hN y
  have e₃ := h₃ H g hN a ha.weaken y
  have hf := (profileFactor_range Q hℓ hT g y).1
  have hr := ha.range _ (Q.instant_mem (position Q g n y).1)
  rw [← profile_time Q g y] at hr
  have e₄ := h₄ _ hr
  obtain ⟨hk0,hk1⟩ := profileK_range Q hℓ hT g ha y
  have hl := Q.hlam
  rw [near,← H.variance_wrap g y,abs_sub_comm] at e₁
  unfold profileResidual Charts.Physical.ringE Charts.Physical.bracket
  dsimp only
  change |_ - 1 + _ + 12*profileK Q hℓ hT g a y*_ + _| ≤ _
  have hd : |Q.dR (a (timeAt g y)) / profileFactor Q hℓ hT g y ^ 2| ≤ c₄ := by
    rw [abs_div,abs_of_pos (pow_pos (zero_lt_one.trans_le hf) 2)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hf)).trans e₄
  generalize profileK Q hℓ hT g a y = k at *
  have u₁ := mul_le_mul (mul_le_mul_of_nonneg_left hk1 (by norm_num : (0:ℝ) ≤ 12)) e₁
    (abs_nonneg _) (by positivity)
  have u₂ := mul_le_mul (pow_le_pow_left₀ hk0.le hk1 2) e₂ (abs_nonneg _) (by positivity)
  have u₃ := mul_le_mul hk1 e₃ (abs_nonneg _) (by positivity)
  nth_rewrite 1 [← abs_of_pos (by positivity : 0 < 12*k)] at u₁
  rw [← abs_of_nonneg (sq_nonneg k)] at u₂
  nth_rewrite 1 [← abs_of_pos hk0] at u₃
  rw [← abs_mul] at u₁ u₂ u₃
  rw [abs_le] at *
  constructor <;> linarith [e₀.1,e₀.2,hd.1,hd.2,u₁.1,u₁.2,u₂.1,u₂.2,u₃.1,u₃.2]

end Ordered.RingModes.Model
end
