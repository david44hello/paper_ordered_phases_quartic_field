-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWienerRing

/-! Section 22. The chaos isometry on the Gaussian product space of one
slice, with its first-chaos smears equal to the smeared physical field. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate Real
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude Pressure

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

abbrev Transform :=
  letI := rank_ne P.rings
  OU.Transform (pencil P) (ringBasis n)

/-- The generators of the half algebra are the smears of the slice field. -/
def Physical (T : Transform P) : Prop :=
  letI := rank_ne P.rings
  ∀ (f : Smear) (i : Index (Ring n)),
    Tendsto (fun l => ∫ s, (T.smear (f,i) s - √(Charts.Latitude.weight R (site n i)) *
      ∫ θ in (0:ℝ)..π, f.f θ * field P l s (site n i) θ)^2 ∂OU.μ) atTop (𝓝 0)

theorem angular_continuous (k : ℤ) : Continuous (angular k) := by
  unfold angular
  split_ifs <;> fun_prop

/-- The chaos coefficient of a smeared site at one normal coordinate. -/
def smearCoeff (f : Smear) (i : Fin n) (m : ℕ) : ℝ :=
  √(Charts.Latitude.weight R i) * (amplitude P (channel P m) i *
    ∫ θ in (0:ℝ)..π, f.f θ * angular (channel P m).1 θ)

/-- The coordinates used by the slice field at the cutoff l. -/
def active (l : ℕ) : Finset ℕ := (support n l).map (channel P).symm.toEmbedding

theorem active_tendsto : Tendsto (active P) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun l r h => Finset.map_subset_map.mpr
    (support_mono n h)) (fun m => ?_)
  let N := (channel P m).1.natAbs
  refine ⟨N,Finset.mem_map.mpr ⟨channel P m,?_,(channel P).symm_apply_apply m⟩⟩
  refine Finset.mem_product.mpr ⟨mem_low.mpr ?_,Finset.mem_univ _⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 16)).le

theorem smear_field (f : Smear) (i : Fin n) (l : ℕ) (s : OU.State) :
    √(Charts.Latitude.weight R i) * ∫ θ in (0:ℝ)..π, f.f θ * field P l s i θ =
      ∑ m ∈ active P l, smearCoeff P f i m * s m := by
  have hc (c : Channel n) : IntervalIntegrable
      (fun θ => amplitude P c i * s ((channel P).symm c) * (f.f θ * angular c.1 θ)) volume 0 π :=
    (continuous_const.mul (f.smooth.continuous.mul (angular_continuous c.1))).intervalIntegrable _ _
  have he (θ : ℝ) : f.f θ * field P l s i θ = ∑ c ∈ support n l,
      amplitude P c i * s ((channel P).symm c) * (f.f θ * angular c.1 θ) := by
    rw [field,Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum fun c _ => hc c,Finset.mul_sum,active,Finset.sum_map]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [intervalIntegral.integral_const_mul,smearCoeff,Equiv.coe_toEmbedding,
    Equiv.apply_symm_apply]
  ring

theorem exists_transform : ∃ T : Transform P, Physical P T := by
  have := rank_ne P.rings
  obtain ⟨T,h⟩ := (eigenbasis P).axes.exists_transform
  refine ⟨T,fun f i => ?_⟩
  let u := (eigenbasis P).axes.u
  let v := OU.direction (pencil P) (ringBasis n) false (f,i)
  have hr (m : ℕ) : u.repr v m = (smearCoeff P f (site n i) m : ℂ) := by
    refine ((eigenbasis P).repr_apply v m).trans ?_
    exact axis_direction P f i _ _
  let Z (m : ℕ) := OU.field (ringBasis n) T.J (u m)
  let D (l : ℕ) := OU.field (ringBasis n) T.J v - ∑ m ∈ active P l, u.repr v m • Z m
  have hD : Tendsto D atTop (𝓝 0) := by
    have hs : Tendsto (fun l => ∑ m ∈ active P l, u.repr v m • Z m) atTop
        (𝓝 (OU.field (ringBasis n) T.J v)) :=
      (Wiener.field_sum (ringBasis n) u T.J v).comp (active_tendsto P)
    have := (tendsto_const_nhds (x := OU.field (ringBasis n) T.J v)).sub hs
    rwa [sub_self] at this
  let G (l : ℕ) := Complex.reCLM.compLpL 2 OU.μ (D l)
  have hG : Tendsto (fun l => ‖G l‖^2) atTop (𝓝 0) := by
    have := ((Complex.reCLM.compLpL 2 OU.μ).continuous.tendsto 0).comp hD
    rw [map_zero] at this
    simpa using (this.norm.pow 2)
  refine hG.congr fun l => ?_
  have hZ : ∀ᵐ s ∂OU.μ, ∀ m, Z m s = (s m : ℂ) := ae_all_iff.mpr fun m => Wiener.field_unit h m
  have hS : ∀ᵐ s ∂OU.μ, ∀ m, (u.repr v m • Z m) s = u.repr v m * Z m s :=
    ae_all_iff.mpr fun m => Lp.coeFn_smul _ _
  have hg : ⇑(G l) =ᵐ[OU.μ] fun s => T.smear (f,i) s - √(Charts.Latitude.weight R (site n i)) *
      ∫ θ in (0:ℝ)..π, f.f θ * field P l s (site n i) θ := by
    filter_upwards [Complex.reCLM.coeFn_compLpL (D l),hZ,hS,
      Lp.coeFn_sub (OU.field (ringBasis n) T.J v) (∑ m ∈ active P l, u.repr v m • Z m),
      Lp.coeFn_fun_finsetSum (active P l) (fun m => u.repr v m • Z m)] with s h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,Pi.sub_apply,h₅,smear_field]
    change (_ - _ : ℂ).re = _
    rw [Complex.sub_re]
    congr 1
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [h₃,h₂,hr,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg] with s hs
  rw [hs,Real.inner_apply,sq]

end Ordered.RingLoop
end
