-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoChart

/-! The time images of the ring line kernel in raw displacement. They sum to the resolvent of the product graph. All of them except the nearest one have a bounded sum, and image l is at most B/l². The resolvent identity bounds the difference of the transformed resolvent and its product reference. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff

namespace Ordered.Thermal.Varying.Fold
open Ordered.FiniteParts
variable {I : Type} [Fintype I] {H : ProductHeatData I} {N : ℕ} {B u D : ℝ}
variable (W : Fold H N B)
include W

/-- The time density at distance at least D, by the second moment of one half step. -/
theorem time_far (hu : 0 < u) (hD : 0 < D) (n : ℤ) (hn : D ≤ |(n:ℝ) * H.ε|) :
    H.pTime u n ≤ (1/(4*D^2)) * (16*u*(B*(1+(√u)⁻¹))) := by
  have hh := half_pos hu
  let f (j : ℤ) := H.pTime (u/2) j * H.pTime (u/2) (n-j)
  let g := term H u n
  let e := Equiv.subLeft n
  have hg : Summable g := term_sum _ hu _
  have he : Summable (fun j => g (e j)) := e.summable_iff.mpr hg
  have hb (j) : f j ≤ (2/D^2) * (g j + g (e j)) := by
    have hsq : 1 ≤ (2/D^2) * (((j:ℝ)*H.ε)^2 + (((n-j:ℤ):ℝ)*H.ε)^2) := by
      rw [div_mul_eq_mul_div,one_le_div (by positivity)]
      push_cast
      have h₁ := pow_le_pow_left₀ hD.le hn 2
      rw [sq_abs] at h₁
      nlinarith [sq_nonneg ((2*(j:ℝ)-(n:ℝ))*H.ε)]
    have hnn : 0 ≤ f j := mul_nonneg (H.hpTime_nn _ hh _) (H.hpTime_nn _ hh _)
    calc
      f j ≤ (2/D^2) * (((j:ℝ)*H.ε)^2 + (((n-j:ℤ):ℝ)*H.ε)^2) * f j :=
        le_mul_of_one_le_left hnn hsq
      _ = _ := by
        simp only [f,g,e,term,Equiv.subLeft_apply,sub_sub_cancel]
        ring
  have hf : Summable f := Summable.of_nonneg_of_le (fun _ =>
    mul_nonneg (H.hpTime_nn _ hh _) (H.hpTime_nn _ hh _)) hb ((hg.add he).mul_left _)
  have ht := hf.tsum_le_tsum hb ((hg.add he).mul_left _)
  rw [tsum_mul_left,hg.tsum_add he,e.tsum_eq] at ht
  let q (j : ℤ) := ((j:ℝ)*H.ε)^2 * H.pTime (u/2) j
  let A := B * (1 + (√u)⁻¹)
  have hq : Summable q := H.hpTime_mom2_sum _ hh
  have hA : 0 ≤ A := by have := W.pos; unfold A; positivity
  have h1 : (∑' j, g j) ≤ ∑' j, q j * A := by
    refine hg.tsum_le_tsum (fun j => ?_) (hq.mul_right _)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (H.hpTime_nn _ hh _))
    simpa using W.bound u hu (n-j) {0}
  have hq' : H.ε * (∑' j, q j) ≤ u := (H.hpTime_mom2_le _ hh).trans_eq (by ring)
  rw [tsum_mul_right] at h1
  rw [W.split u hu]
  have hd : 0 < 2/D^2 := by positivity
  calc
    H.ε * ∑' j, f j ≤ H.ε * (2/D^2 * ((∑' j, g j) + ∑' j, g j)) :=
      mul_le_mul_of_nonneg_left ht H.hε_pos.le
    _ = (4/D^2) * (H.ε * ∑' j, g j) := by ring
    _ ≤ (4/D^2) * (H.ε * ((∑' j, q j) * A)) := by
      have := H.hε_pos
      gcongr
    _ = (4/D^2) * ((H.ε * ∑' j, q j) * A) := by ring
    _ ≤ (4/D^2) * (u * A) := by gcongr
    _ = _ := by unfold A; ring

theorem line_far (hD : 0 < D) (x y : I) (n : ℤ) (hn : D ≤ |(n:ℝ) * H.ε|) :
    H.lineGreen 1 x y n ≤ allowance B H.C_sp / (4*D^2) := by
  have hj := integral_Ioi_two_mul_add_one_exp.1
  have hk := integral_Ioi_two_mul_sqrt_add_inv_exp_sqrt.1.const_mul (Real.exp 1)
  have hc : 0 < 1/(4*D^2) := by positivity
  change ∫ u in Ioi (0:ℝ), Real.exp (-1*u) * H.pProd u x y n ≤ _
  refine le_trans (integral_mono_ae (H.integrableOn_lineGreen_integrand zero_lt_one x y n)
    (((hj.add hk).const_mul (8*B*H.C_sp)).const_mul (1/(4*D^2))) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h₀ : 0 < u := hu
    have h := scalar h₀ W.pos H.hC_sp_pos
    have h2 := mul_le_mul_of_nonneg_left h hc.le
    refine le_trans ?_ h2
    have h3 := mul_le_mul (W.time_far h₀ hD n hn) (H.hpSpace_le _ h₀ x y)
      (H.hpSpace_nn _ h₀ _ _) (by have := W.pos; positivity)
    refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-1*u)).le).trans_eq ?_
    ring
  · rw [integral_const_mul,integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add hj hk,integral_const_mul,
      integral_Ioi_two_mul_add_one_exp.2,integral_Ioi_two_mul_sqrt_add_inv_exp_sqrt.2]
    unfold allowance
    exact le_of_eq (by ring)

end Ordered.Thermal.Varying.Fold

namespace Ordered.Charts

open Ordered.Thermal in
/-- Every Markov semigroup of the graph has the graph resolvent. -/
theorem Mesh.Valid.resolvent_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Mesh ι} (h : G.Valid)
    {p : ℝ → ι → ι → ℝ} {A : ℝ} (hp : MarkovHeatSemigroup G.w G.matrix p A) :
    freeResolvent p 1 = h.C := by
  funext i j
  have he : G.op (fun k => freeResolvent p 1 k j) = G.delta j := by
    funext k
    have h1 := freeResolvent_eq hp zero_lt_one k j
    rw [G.matrix_action, one_mul, add_comm] at h1
    change freeResolvent p 1 k j + G.lap (fun x => freeResolvent p 1 x j) k = _
    rw [h1, delta]
    by_cases he : k = j <;> simp [he]
  exact congrFun (h.injective (he.trans (h.solve _).symm)) i

namespace Physical
open Ordered.Thermal

variable (P : Physical)

abbrev RingSites (n m N : ℕ) := ZMod N × Latitude.Sites n m

/-- Displacement in time steps of image l, from the first point to the second. -/
def raw {n m N : ℕ} (x y : RingSites n m N) (l : ℤ) : ℤ := (y.1.val:ℤ) - x.1.val + l*N

/-- Image l of the mass-one line kernel, in the product volume (no conformal factor). -/
def ringImage (n m N : ℕ) [NeZero m] [NeZero N] (l : ℤ) (x y : RingSites n m N) : ℝ :=
  ∫ u in Ioi (0:ℝ), exp (-1*u) * (LineWalk.heat (P.period/N) u (raw x y l) *
    (Latitude.sphere P.R n m).kernel u x.2 y.2)

theorem step_pos (N : ℕ) [NeZero N] : 0 < P.period/N :=
  div_pos P.period_pos (Nat.cast_pos.mpr (NeZero.pos N))

theorem step_total (N : ℕ) [NeZero N] : (N:ℝ)*(P.period/N) = P.period :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))

theorem step_one (N : ℕ) [NeZero N] : 1 ≤ (N:ℝ)*(P.period/N) :=
  P.period_lower.trans_eq (P.step_total N).symm

def lineData {n : ℕ} (hn : 2 ≤ n) (m N : ℕ) [NeZero m] [NeZero N] :
    FiniteParts.ProductHeatData (Latitude.Sites n m) :=
  LineWalk.productHeatData (P.step_pos N) (Latitude.spatial P.hR hn m)

/-- The same number in the notation of Winding and Fold. -/
theorem ringImage_eq {n : ℕ} (hn : 2 ≤ n) (m N : ℕ) [NeZero m] [NeZero N] (l : ℤ)
    (x y : RingSites n m N) :
    P.ringImage n m N l x y = (P.lineData hn m N).lineGreen 1 x.2 y.2 (raw x y l) := rfl

theorem image_nonneg {n : ℕ} (hn : 2 ≤ n) (m N : ℕ) [NeZero m] [NeZero N] (l : ℤ)
    (x y : RingSites n m N) : 0 ≤ P.ringImage n m N l x y :=
  Varying.Fold.line_nonneg (P.lineData hn m N) x.2 y.2 (raw x y l)

theorem line_fold {n : ℕ} (hn : 2 ≤ n) (m N : ℕ) [NeZero m] [NeZero N] :
    Varying.Fold (P.lineData hn m N) N 6 :=
  LineWalk.fold (P.step_pos N) (Latitude.spatial P.hR hn m) (P.step_one N)

/-- The product heat with the time factor of the walk. -/
theorem ring_markov {n N : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N) (m : ℕ) [NeZero m] [NeZero N] :
    MarkovHeatSemigroup (P.ring n m N).w (P.ring n m N).matrix
      (prodHeat (TimeWalk.heat (P.period/N)) (Latitude.sphere P.R n m).kernel)
      (4*16*Latitude.spatialConstant) := by
  have h := prodHeat_is_MarkovHeatSemigroup
    (Varying.long_heat hN (P.step_pos N) (P.step_one N)) (Latitude.spatial P.hR hn m)
  rw [← (Latitude.sphere_valid P.radius_pos n m).thermal_matrix N (P.step_pos N)] at h
  exact h

/-- The images sum to the resolvent of the product graph. -/
theorem image_periodic {n N : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N) (m : ℕ) [NeZero m] [NeZero N]
    (x y : RingSites n m N) :
    HasSum (fun l => P.ringImage n m N l x y) ((P.ring_valid n m N).C x y) := by
  let e := Varying.cyclicIndex N
  have h := LineWalk.green_sum (N := N) (P.step_pos N) (Latitude.spatial P.hR hn m)
    zero_lt_one (e.symm x.1,x.2) (e.symm y.1,y.2)
  rw [← (P.ring_valid n m N).resolvent_eq (P.ring_markov hn hN m)]
  let o := Varying.Winding.offset (e.symm x.1) (e.symm y.1)
  rw [← (Equiv.addLeft o).hasSum_iff]
  have hp : freeResolvent (LineWalk.periodHeat N (P.period/N) (Latitude.sphere P.R n m).kernel) 1
      (e.symm x.1,x.2) (e.symm y.1,y.2) =
      freeResolvent (prodHeat (TimeWalk.heat (P.period/N)) (Latitude.sphere P.R n m).kernel) 1 x y := by
    have hx (t : ZMod N) : (((e.symm t).val : ℕ) : ZMod N) = t := ZMod.natCast_zmod_val t
    unfold freeResolvent LineWalk.periodHeat prodHeat
    simp only [hx]
  rw [hp] at h
  refine h.congr_fun fun l => ?_
  change P.ringImage n m N (o+l) x y = _
  rw [P.ringImage_eq hn]
  change (P.lineData hn m N).lineGreen 1 x.2 y.2 _ = (P.lineData hn m N).lineGreen 1 x.2 y.2 _
  congr 1
  change (y.1.val:ℤ) - x.1.val + (o+l)*N = (y.1.val:ℤ) - x.1.val + o*N + l*N
  ring

/-- (iii) All images except one, which is a nearest one, have a bounded sum. -/
theorem image_bound : ∃ B : ℝ, ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    ∀ x y : RingSites n m N, ∃ l₀ : ℤ, |l₀| ≤ 1 ∧ 2 * |raw x y l₀| ≤ N ∧
      (x = y → l₀ = 0) ∧ (∑' l, if l = l₀ then 0 else P.ringImage n m N l x y) ≤ B := by
  refine ⟨Varying.Fold.allowance 6 Latitude.spatialConstant,?_⟩
  intro n m N _ _ hn hN x y
  let e := Varying.cyclicIndex N
  let o := Varying.Winding.offset (e.symm x.1) (e.symm y.1)
  have hv : raw x y o = Varying.Winding.delta (e.symm x.1) (e.symm y.1) := rfl
  refine ⟨o,?_,?_,?_,?_⟩
  · unfold o Varying.Winding.offset
    split_ifs <;> norm_num
  · rw [hv]
    exact Varying.Winding.nearest _ _
  · rintro rfl
    unfold o Varying.Winding.offset
    split_ifs <;> first | rfl | omega
  · have h := (P.line_fold hn m N).omitted (P.step_one N) x.2 y.2
      (Varying.Winding.nearest (e.symm x.1) (e.symm y.1))
    rw [← (Equiv.addLeft o).tsum_eq]
    refine le_trans (le_of_eq (tsum_congr fun l => ?_)) h
    simp only [Equiv.coe_addLeft,add_eq_left]
    by_cases hl : l = 0
    · simp [hl]
    rw [ite_eq_right hl,ite_eq_right hl,P.ringImage_eq hn]
    congr 1
    rw [← hv]
    unfold raw
    ring

/-- (iii) A summable bound for the far images. -/
theorem image_tail : ∃ B : ℝ, 0 ≤ B ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    ∀ (x y : RingSites n m N) (l : ℤ), 2 ≤ |l| → P.ringImage n m N l x y ≤ B / (l:ℝ)^2 := by
  have hs := Latitude.spatial_pos
  refine ⟨Varying.Fold.allowance 6 Latitude.spatialConstant,
    by unfold Varying.Fold.allowance; positivity,?_⟩
  intro n m N _ _ hn hN x y l hl
  have hl0 : 0 < |(l:ℝ)| := by
    have : (2:ℝ) ≤ |(l:ℝ)| := by exact_mod_cast hl
    linarith
  have hd : |(l:ℝ)|/2 ≤ |((raw x y l:ℤ):ℝ) * (P.period/N)| := by
    have hx := ZMod.val_lt x.1
    have hy := ZMod.val_lt y.1
    have h1 : |l| * N ≤ 2 * |raw x y l| := by
      have hN0 : (0:ℤ) ≤ N := Int.natCast_nonneg N
      have ha : |l*(N:ℤ)| = |l| * N := by rw [abs_mul,abs_of_nonneg hN0]
      have hb : |(y.1.val:ℤ) - x.1.val| ≤ N := by rw [abs_le]; omega
      have hc : |l*(N:ℤ)| ≤ |raw x y l| + |(y.1.val:ℤ) - x.1.val| := by
        have := abs_sub (raw x y l) ((y.1.val:ℤ) - x.1.val)
        rwa [show raw x y l - ((y.1.val:ℤ) - x.1.val) = l*N by unfold raw; ring] at this
      nlinarith
    have h2 : |(l:ℝ)| * N ≤ 2 * |((raw x y l:ℤ):ℝ)| := by exact_mod_cast h1
    have hp := P.step_pos N
    rw [abs_mul,abs_of_pos hp]
    have h3 := mul_le_mul_of_nonneg_right h2 hp.le
    rw [mul_assoc] at h3
    have h4 := le_mul_of_one_le_right hl0.le (P.step_one N)
    linarith
  rw [P.ringImage_eq hn]
  refine ((P.line_fold hn m N).line_far (half_pos hl0) x.2 y.2 _ hd).trans_eq ?_
  rw [div_pow,sq_abs]
  change Varying.Fold.allowance 6 Latitude.spatialConstant / _ = _
  congr 1
  ring

theorem factor_top (F : Factor P) : ∃ M : ℝ, ∀ t, |F.w t| ≤ M := by
  have hv : Function.Periodic F.v P.period := by
    intro t
    refine HasDerivAt.unique ?_ (F.first t)
    refine ((F.first (t+P.period)).comp_add_const t P.period).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun s => (F.periodic s).symm
  have hw : Function.Periodic F.w P.period := by
    intro t
    refine HasDerivAt.unique ?_ (F.second t)
    refine ((F.second (t+P.period)).comp_add_const t P.period).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun s => (hv s).symm
  obtain ⟨M,hM⟩ := (hw.isBounded_of_continuous P.period_pos.ne' F.cont).exists_norm_le
  exact ⟨M,fun t => hM _ (mem_range_self t)⟩

variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem potential_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N],
    ∀ i, |(P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).V i| ≤ M := by
  let F := P.smoothFactor ℓ hℓ hT
  obtain ⟨M,hM⟩ := P.factor_top F
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ⟨5+M,by linarith,?_⟩
  intro n m N _ _ i
  have he : (P.ringModel F n m N).V i = F.discrete (P.period/N) (P.instant i.1) :=
    F.ring_pot i.1 i.2
  rw [he,Factor.discrete]
  obtain ⟨y,-,hy⟩ := central_difference F.first F.second (P.instant i.1) (P.step_pos N)
  rw [hy]
  have hf := P.smooth_bounds hℓ hT (P.instant i.1)
  change 1 ≤ F.f _ ∧ F.f _ ≤ 25 at hf
  have hu := F.pos (P.instant i.1)
  have hu1 : 1 ≤ F.u (P.instant i.1) := by
    have h := hf.1; unfold Factor.f at h; nlinarith
  have hu5 : F.u (P.instant i.1) ≤ 5 := by
    have h := hf.2; unfold Factor.f at h; nlinarith
  have hd : 1 ≤ F.f (P.instant i.1)^2 * F.u (P.instant i.1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hf.1) hu1
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le hd)]
  refine (div_le_self (abs_nonneg _) hd).trans ((abs_add_le _ _).trans ?_)
  rw [abs_neg,abs_of_pos hu]
  exact add_le_add hu5 (hM _)

/-- Square rows of the two kernels. -/
theorem square_rows : ∃ M : ℝ, 0 ≤ M ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    let R := P.ringModel (P.smoothFactor ℓ hℓ hT) n m N
    ∀ x, (∑ y, R.mesh.w y * R.C x y ^ 2) ≤ M ∧ (∑ y, R.mesh.w y * R.KT y x ^ 2) ≤ M := by
  have hs := Latitude.spatial_pos
  let A := 7*(8*√chartNash)
  let B := 7*(4*16*Latitude.spatialConstant)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨A+25^3*B,by positivity,?_⟩
  intro n m N _ _ hn hN R x
  constructor
  · have hp := P.chart_heat hℓ hT hn m N
    have h := freeResolvent_row_L2 hp (v := 1) le_rfl x
    rw [Real.sqrt_one,inv_one,mul_one,R.ok.free_eq hp] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  · have h := freeResolvent_row_L2 (P.ring_markov hn hN m) (v := 1) le_rfl x
    rw [Real.sqrt_one,inv_one,mul_one,(P.ring_valid n m N).resolvent_eq (P.ring_markov hn hN m)] at h
    refine le_trans ?_ (le_add_of_nonneg_left hA)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
    unfold wL2Sq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [R.KT_symm]
    have hx := P.smooth_bounds hℓ hT (P.instant x.1)
    have hy := P.smooth_bounds hℓ hT (P.instant y.1)
    have hw := (P.ring_valid n m N).pos y
    change (P.smoothFactor ℓ hℓ hT).f (P.instant y.1)^3 * (P.ring n m N).w y *
      ((P.ring_valid n m N).C x y / √((P.smoothFactor ℓ hℓ hT).f (P.instant x.1) *
        (P.smoothFactor ℓ hℓ hT).f (P.instant y.1)))^2 ≤ _
    generalize (P.smoothFactor ℓ hℓ hT).f (P.instant x.1) = f at *
    generalize (P.smoothFactor ℓ hℓ hT).f (P.instant y.1) = g at *
    have hf0 : 0 < f := by linarith
    have hg0 : 0 < g := by linarith
    rw [div_pow,sq_sqrt (by positivity)]
    have h1 : g^3 / (f*g) ≤ 25^3 := by
      rw [div_le_iff₀ (by positivity)]
      have : g^3 ≤ 25^3 := pow_le_pow_left₀ hg0.le hy.2 3
      nlinarith [mul_le_mul hx.1 hy.1 zero_le_one hf0.le]
    calc
      _ = (g^3/(f*g)) * ((P.ring n m N).w y * (P.ring_valid n m N).C x y^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- (i) K is `RingModel.KT`, that is (∑ over all images) / √(f f'). -/
theorem ring_difference : ∃ B : ℝ, ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    ∀ x y, |(P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).C x y -
      (P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).KT x y| ≤ B := by
  obtain ⟨M,hM,hV⟩ := P.potential_bound hℓ hT
  obtain ⟨A,hA,hrow⟩ := P.square_rows hℓ hT
  refine ⟨(M+1)*A,?_⟩
  intro n m N _ _ hn hN x y
  let R := P.ringModel (P.smoothFactor ℓ hℓ hT) n m N
  have he : R.C x y - R.KT x y = ∑ r, R.mesh.w r * R.C x r * ((R.V r - 1) * R.KT r y) :=
    R.valid.resolvent_identity R.pos x y
  change |R.C x y - R.KT x y| ≤ _
  rw [he]
  have hw : ∀ r, 0 < R.mesh.w r := R.ok.pos
  have h1 := (hrow n m N hn hN x).1
  have h2 := (hrow n m N hn hN y).2
  have hb : ∑ r, R.mesh.w r * |R.C x r| * |R.KT r y| ≤ A := by
    have h : ∑ r, R.mesh.w r * |R.C x r| * |R.KT r y| ≤
        ∑ r, (R.mesh.w r * R.C x r^2 + R.mesh.w r * R.KT r y^2)/2 := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← sq_abs (R.C x r),← sq_abs (R.KT r y)]
      nlinarith [mul_nonneg (hw r).le (sq_nonneg (|R.C x r| - |R.KT r y|))]
    refine h.trans ?_
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ M+1))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (hw r)]
  have hv : |R.V r - 1| ≤ M+1 := (abs_sub _ _).trans (by simpa using hV n m N r)
  calc
    _ = |R.V r - 1| * (R.mesh.w r * |R.C x r| * |R.KT r y|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hv (by have := (hw r).le; positivity)

end Physical
end Ordered.Charts
end
