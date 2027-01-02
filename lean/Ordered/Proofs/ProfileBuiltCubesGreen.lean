-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFrame
public import Ordered.Proofs.ChartsUnique

/-! The infinite-lattice Green function of mass one exists, is unique, and equals the heat integral used for the rectangular boxes. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built
open Thermal

variable {ε : ℝ}

theorem cubes_step (z : QuarticField.Site) (d : Fin 3) :
    Charts.Grid.step z (d,true) = z + Pi.single d 1 ∧
      Charts.Grid.step z (d,false) = z - Pi.single d 1 := by
  constructor <;> funext i <;> by_cases h : i = d
  · subst h; simp [Charts.Grid.step]
  · simp [Charts.Grid.step,h]
  · subst h; simp [Charts.Grid.step,sub_eq_add_neg]
  · simp [Charts.Grid.step,h]

theorem cubes_sum (g : QuarticField.Site → ℝ) (ε : ℝ) (z : QuarticField.Site) :
    (∑ d : Charts.Cubic.Direction, (g z - g (Charts.Grid.step z d)) / ε^2) =
      ε^(-2:ℤ) * ∑ d : Fin 3, (2*g z - g (z + Pi.single d 1) - g (z - Pi.single d 1)) := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_bool,(cubes_step z d).1,(cubes_step z d).2,zpow_neg]
  norm_cast
  ring

theorem cubes_hit (z : QuarticField.Site) (ε : ℝ) :
    Charts.Walk.hit z 0 / ε^3 = if z = 0 then ε^(-3:ℤ) else 0 := by
  unfold Charts.Walk.hit
  rw [zpow_neg]
  norm_cast
  split_ifs <;> simp

/-- The lattice function of the exact charts is the one in `IsGreen`. -/
theorem cubes_isGreen (hε : 0 < ε) : IsGreen ε (Charts.Cubic.reference hε).E where
  summable := by
    have h := Charts.Cubic.mass hε
    have hs : Summable (fun z => ε^3 * (Charts.Cubic.reference hε).E z) := by
      by_contra hn
      rw [tsum_eq_zero_of_not_summable hn] at h
      exact zero_ne_one h
    exact (summable_mul_left_iff (pow_pos hε 3).ne').mp hs
  nonneg z := div_nonneg ((Charts.Cubic.walk ε).prob_nonneg _ _) (pow_pos hε 3).le
  equation z := by
    rw [one_mul,← cubes_sum,← cubes_hit]
    exact Charts.Cubic.green hε z

theorem cubes_unique (hε : 0 < ε) {g : QuarticField.Site → ℝ} (h : IsGreen ε g) :
    g = (Charts.Cubic.reference hε).E := by
  refine Charts.Cubic.unique hε ⟨∑' z, g z,fun z => ?_⟩ fun z => ?_
  · rw [abs_of_nonneg (h.nonneg z)]
    exact h.summable.le_tsum z fun _ _ => h.nonneg _
  · have he := h.equation z
    rw [one_mul] at he
    rw [cubes_sum,he,cubes_hit]

open Rectangular LineWalk in
theorem cubes_integrand (hε : 0 < ε) (v : Triple) :
    IntegrableOn (fun u => integrand ε u v) (Ioi (0:ℝ)) ∧
      ∀ u : ℝ, 0 ≤ u → 0 ≤ integrand ε u v ∧ integrand ε u v ≤ (ε⁻¹*(ε⁻¹*ε⁻¹)) * exp (-1*u) := by
  have hb (u : ℝ) (hu : 0 ≤ u) : 0 ≤ integrand ε u v ∧
      integrand ε u v ≤ (ε⁻¹*(ε⁻¹*ε⁻¹)) * exp (-1*u) := by
    have h0 (m : ℤ) := LineWalk.nonneg hε hu m
    have h1 (m : ℤ) := heat_le_inv hε hu m
    have hi := (inv_pos.mpr hε).le
    unfold integrand small
    refine ⟨mul_nonneg (exp_pos _).le (mul_nonneg (h0 _) (mul_nonneg (h0 _) (h0 _))),?_⟩
    rw [mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (h1 _) (mul_le_mul (h1 _) (h1 _) (h0 _) hi)
      (mul_nonneg (h0 _) (h0 _)) hi) (exp_pos _).le
  refine ⟨((exp_neg_integrableOn_Ioi 0 one_pos).const_mul (ε⁻¹*(ε⁻¹*ε⁻¹))).mono'
    (measurable_int hε v) ?_,hb⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (hb u (le_of_lt hu)).1]
  exact (hb u (le_of_lt hu)).2

open Rectangular LineWalk in
/-- The heat integral solves the lattice equation. -/
theorem cubes_heat_equation (hε : 0 < ε) (x y z : ℤ) :
    green ε (x,y,z) + ε^(-2:ℤ) *
      ((2*green ε (x,y,z) - green ε (x+1,y,z) - green ε (x-1,y,z)) +
       (2*green ε (x,y,z) - green ε (x,y+1,z) - green ε (x,y-1,z)) +
       (2*green ε (x,y,z) - green ε (x,y,z+1) - green ε (x,y,z-1))) =
      if x = 0 ∧ y = 0 ∧ z = 0 then ε^(-3:ℤ) else 0 := by
  let F := fun (v : Triple) (u : ℝ) => integrand ε u v
  have hF (v) : IntegrableOn (F v) (Ioi (0:ℝ)) := (cubes_integrand hε v).1
  let G := fun u => -F (x,y,z) u + ε^(-2:ℤ) *
      ((F (x+1,y,z) u + F (x-1,y,z) u - 2*F (x,y,z) u) +
       (F (x,y+1,z) u + F (x,y-1,z) u - 2*F (x,y,z) u) +
       (F (x,y,z+1) u + F (x,y,z-1) u - 2*F (x,y,z) u))
  have hd : ∀ u ∈ Ioi (0:ℝ), HasDerivAt (F (x,y,z)) (G u) u := by
    intro u hu
    have h1 := heat_deriv hε hu x
    have h2 := heat_deriv hε hu y
    have h3 := heat_deriv hε hu z
    have he : HasDerivAt (fun u : ℝ => exp (-1*u)) (-exp (-1*u)) u := by
      simpa using ((hasDerivAt_id u).const_mul (-1:ℝ)).exp
    refine (he.mul (h1.mul (h2.mul h3))).congr_deriv ?_
    have hz : ε^(-2:ℤ) = (ε^2)⁻¹ := by rw [zpow_neg]; norm_cast
    simp only [G,F,integrand,small,diffusion,hz,Pi.mul_apply]
    ring
  have hi : IntegrableOn G (Ioi (0:ℝ)) := by
    have h2 (v) := (hF v).const_mul 2
    exact (hF _).neg.add (((((hF _).add (hF _)).sub (h2 _)).add
      (((hF _).add (hF _)).sub (h2 _))).add (((hF _).add (hF _)).sub (h2 _)) |>.const_mul _)
  have hc : ContinuousWithinAt (F (x,y,z)) (Ici 0) 0 := by
    apply continuousWithinAt_Ioi_iff_Ici.mp
    exact (show Continuous (fun u : ℝ => exp (-1*u)) by fun_prop).continuousWithinAt.mul
      ((continuous_initial hε x).mul ((continuous_initial hε y).mul (continuous_initial hε z)))
  have ht : Tendsto (F (x,y,z)) atTop (𝓝 0) := by
    have he : Tendsto (fun u : ℝ => (ε⁻¹*(ε⁻¹*ε⁻¹)) * exp (-1*u)) atTop (𝓝 0) := by
      have h := (tendsto_exp_neg_atTop_nhds_zero).const_mul (ε⁻¹*(ε⁻¹*ε⁻¹))
      rw [mul_zero] at h
      exact h.congr fun u => by rw [neg_one_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
      exact ((cubes_integrand hε _).2 u hu).1
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
      exact ((cubes_integrand hε _).2 u hu).2
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi ht
  have h0 : F (x,y,z) 0 = if x = 0 ∧ y = 0 ∧ z = 0 then ε^(-3:ℤ) else 0 := by
    simp only [F,integrand,small,heat_zero hε,mul_zero,exp_zero,one_mul,zpow_neg]
    norm_cast
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
      simp [hx,hy,hz,pow_succ,mul_assoc]
  rw [h0,zero_sub] at h
  have hI : (∫ u in Ioi (0:ℝ), G u) = -green ε (x,y,z) + ε^(-2:ℤ) *
      ((green ε (x+1,y,z) + green ε (x-1,y,z) - 2*green ε (x,y,z)) +
       (green ε (x,y+1,z) + green ε (x,y-1,z) - 2*green ε (x,y,z)) +
       (green ε (x,y,z+1) + green ε (x,y,z-1) - 2*green ε (x,y,z))) := by
    have h2 (v) := (hF v).const_mul 2
    have c (u v) : Integrable (fun s => F u s + F v s) (volume.restrict (Ioi 0)) :=
      (hF u).add (hF v)
    have a (u v w) : Integrable (fun s => F u s + F v s - 2*F w s) (volume.restrict (Ioi 0)) :=
      (c u v).sub (h2 w)
    have n (u) : Integrable (fun s => -F u s) (volume.restrict (Ioi 0)) := (hF u).neg
    let S (u v w) := fun s => F u s + F v s - 2*F w s
    have e (u v w u' v' w') : Integrable (fun s => S u v w s + S u' v' w' s)
        (volume.restrict (Ioi 0)) := (a u v w).add (a u' v' w')
    have f (u v w u' v' w' u'' v'' w'') : Integrable (fun s =>
        S u v w s + S u' v' w' s + S u'' v'' w'' s)
        (volume.restrict (Ioi 0)) := (e u v w u' v' w').add (a u'' v'' w'')
    have b (u v w) : (∫ s in Ioi (0:ℝ), (F u s + F v s - 2*F w s)) =
        green ε u + green ε v - 2*green ε w := by
      rw [integral_sub (c u v) (h2 w),integral_add (hF u) (hF v),integral_const_mul]
      rfl
    change (∫ s in Ioi (0:ℝ), (-F (x,y,z) s + ε^(-2:ℤ) * (S (x+1,y,z) (x-1,y,z) (x,y,z) s +
      S (x,y+1,z) (x,y-1,z) (x,y,z) s + S (x,y,z+1) (x,y,z-1) (x,y,z) s))) = _
    rw [integral_add (n _) ((f _ _ _ _ _ _ _ _ _).const_mul _),
      integral_const_mul,integral_add (e _ _ _ _ _ _) (a _ _ _),
      integral_add (a _ _ _) (a _ _ _),b,b,b,integral_neg]
    rfl
  rw [hI] at h
  linarith

/-- The rectangular boxes and the exact charts use the same lattice function. -/
theorem cubes_rect (hε : 0 < ε) :
    IsGreen ε (fun z => Rectangular.green ε (z 0,z 1,z 2)) := by
  have he : (fun z : QuarticField.Site => Rectangular.green ε (z 0,z 1,z 2)) =
      (Charts.Cubic.reference hε).E := by
    refine Charts.Cubic.unique hε ⟨∫ u in Ioi (0:ℝ), (ε⁻¹*(ε⁻¹*ε⁻¹)) * exp (-1*u),fun z => ?_⟩
      fun z => ?_
    · rw [abs_of_nonneg (Rectangular.green_nn hε _)]
      refine setIntegral_mono_on (cubes_integrand hε _).1
        ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul _) measurableSet_Ioi fun u hu => ?_
      exact ((cubes_integrand hε _).2 u (le_of_lt hu)).2
    · rw [cubes_sum (fun z => Rectangular.green ε (z 0,z 1,z 2)),cubes_hit,Fin.sum_univ_three]
      have h := cubes_heat_equation hε (z 0) (z 1) (z 2)
      have hz : z = 0 ↔ z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 := by
        rw [funext_iff,Fin.forall_fin_succ,Fin.forall_fin_two]; rfl
      simp only [hz]
      rw [← h]
      simp [Pi.single_apply]
  rw [he]
  exact cubes_isGreen hε

/-- The points of the lattice as triples. -/
def cubesTriple : QuarticField.Site ≃ Rectangular.Triple where
  toFun z := (z 0,z 1,z 2)
  invFun v := ![v.1,v.2.1,v.2.2]
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem cubes_rows (hε : 0 < ε) :
    Rectangular.green ε 0 = (Charts.Cubic.reference hε).E 0 ∧
    (∑' v, Rectangular.green ε v^3) = ∑' z, (Charts.Cubic.reference hε).E z^3 := by
  have h := cubes_unique hε (cubes_rect hε)
  exact ⟨congrFun h 0,((cubesTriple.tsum_eq (fun v => Rectangular.green ε v^3)).symm).trans
    (tsum_congr fun z => congrArg (·^3) (congrFun h z))⟩

end Ordered.Profile.Built
end
