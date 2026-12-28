-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWienerIsometry

/-! Section 22. The field of every first-chaos direction under the chaos
isometry: its expansion in the normal coordinates, its exponential, and
Wick products as polynomials in the fields. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.RingLoop.Wiener
open MeridianDensity MeridianDensity.Rings MeridianApprox.FreeIntervals
open OU (State μ)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (e : OrthonormalBasis (Index E) ℂ E) (u : HilbertBasis ℕ ℂ (First E))
  (J : Space E ≃ₗᵢ[ℂ] SlabTransfer.H μ)

theorem particle_eq (v : First E) : OU.particle e v = lp.single 2 1 (expo e v 1) := by
  rw [OU.particle]
  congr 1
  apply Subtype.ext
  apply lp.ext
  funext w
  rw [expo_at,wick]
  change _ * (orbitSum e (fun _ => v)) w = _
  rw [orbit_apply]
  simp [pure_apply,root]

theorem field_eq (v : First E) : OU.field e J v = sector e J v 1 := by
  change J (OU.particle e v) = _
  rw [particle_eq]
  rfl

theorem field_norm (v : First E) : ‖OU.field e J v‖ = ‖v‖ := by
  rw [field_eq,sector_norm,expo_norm]
  simp [root]

def fieldL : First E →ₗᵢ[ℂ] SlabTransfer.H μ := ⟨OU.field e J,field_norm e J⟩

theorem fieldL_apply (v : First E) : fieldL e J v = OU.field e J v := rfl

variable {e u J} (h : Chaotic e u J)
include h

/-- A finite direction is sent to the corresponding linear form. -/
theorem field_dir (g : Coef) : ⇑(OU.field e J (dir u g)) =ᵐ[μ] form g := by
  rw [field_eq]
  refine (extract e J (dir u g) (Y := form g) (β := square g) (fun j => ?_) 1).trans
    (ae_of_all _ fun s => wickCoeff_one _ _)
  rw [← map_smul,h]
  exact (coherent_ae _).trans (ae_of_all _ fun s => coherent_smul _ _ _)

theorem field_unit (i : ℕ) : ⇑(OU.field e J (u i)) =ᵐ[μ] fun s => (s i : ℂ) := by
  rw [← dir_single]
  exact (field_dir h _).trans (ae_of_all _ fun s => by rw [form_single,one_mul])

omit h in
variable (e u J) in
theorem field_sum (v : First E) :
    HasSum (fun i => u.repr v i • OU.field e J (u i)) (OU.field e J v) := by
  have hs := (fieldL e J).toContinuousLinearMap.hasSum (u.hasSum_repr v)
  have he : (fun i => u.repr v i • OU.field e J (u i)) =
      fun i => (fieldL e J).toContinuousLinearMap (u.repr v i • u i) :=
    funext fun i => ((OU.field e J).map_smul _ _).symm
  rw [he]
  exact hs

omit h in
variable (u) in
/-- The bilinear square of a direction in the real basis. -/
def bilinear (v : First E) : ℂ := ∑' i, (u.repr v i)^2

omit h in
theorem bilinear_hasSum (v : First E) :
    HasSum (fun i => (u.repr v i)^2) (bilinear u v) := by
  refine (Summable.of_norm ?_).hasSum
  have hs := (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mp (lp.memℓp (u.repr v))
  simpa only [norm_pow,ENNReal.toReal_ofNat,Real.rpow_ofNat] using hs

omit h in
theorem bilinear_smul (t : ℂ) (v : First E) : bilinear u (t • v) = t^2 * bilinear u v := by
  rw [bilinear,bilinear,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [map_smul,← mul_pow]
  rfl

omit h in
variable (u) in
def truncate (v : First E) (m : ℕ) : Coef :=
  Finsupp.onFinset (Finset.range m) (fun i => if i < m then u.repr v i else 0) (fun i hi =>
    Finset.mem_range.mpr (by by_contra hn; exact hi (ite_eq_right hn)))

omit h in
theorem truncate_on (v : First E) (m : ℕ) : (truncate u v m).support ⊆ Finset.range m :=
  Finsupp.support_onFinset_subset

omit h in
theorem truncate_dir (v : First E) (m : ℕ) :
    dir u (truncate u v m) = ∑ i ∈ Finset.range m, u.repr v i • u i := by
  rw [dir,Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ (truncate_on v m) _ (by simp)]
  exact Finset.sum_congr rfl fun i hi => by
    rw [truncate,Finsupp.onFinset_apply,ite_eq_left (Finset.mem_range.mp hi)]

omit h in
theorem truncate_square (v : First E) (m : ℕ) :
    square (truncate u v m) = ∑ i ∈ Finset.range m, (u.repr v i)^2 := by
  rw [square_on _ (truncate_on v m)]
  exact Finset.sum_congr rfl fun i hi => by
    rw [truncate,Finsupp.onFinset_apply,ite_eq_left (Finset.mem_range.mp hi)]

/-- The exponential vector of an arbitrary direction. -/
theorem expo_field (v : First E) : ⇑(J (expo e v)) =ᵐ[μ]
    fun s => Complex.exp (OU.field e J v s - bilinear u v / 2) := by
  let g := truncate u v
  have hv : Tendsto (fun m => dir u (g m)) atTop (𝓝 v) := by
    simp_rw [g,truncate_dir]
    exact (u.hasSum_repr v).tendsto_sum_nat
  have hb : Tendsto (fun m => square (g m)) atTop (𝓝 (bilinear u v)) := by
    simp_rw [g,truncate_square]
    exact (bilinear_hasSum v).tendsto_sum_nat
  have hj : Tendsto (fun m => J (expo e (dir u (g m)))) atTop (𝓝 (J (expo e v))) :=
    ((J.continuous.comp (expo_continuous e)).tendsto v).comp hv
  have hf : Tendsto (fun m => fieldL e J (dir u (g m))) atTop (𝓝 (fieldL e J v)) :=
    ((fieldL e J).continuous.tendsto v).comp hv
  obtain ⟨n,hn,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hj).exists_seq_tendsto_ae
  obtain ⟨k,hk,hc⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hf.comp hn.tendsto_atTop)).exists_seq_tendsto_ae
  have he : ∀ᵐ s ∂μ, ∀ m, J (expo e (dir u (g m))) s = coherent (g m) s :=
    ae_all_iff.mpr fun m => by rw [h]; exact coherent_ae _
  have hd : ∀ᵐ s ∂μ, ∀ m, fieldL e J (dir u (g m)) s = form (g m) s :=
    ae_all_iff.mpr fun m => field_dir h _
  filter_upwards [ha,hc,he,hd] with s h₁ h₂ h₃ h₄
  refine tendsto_nhds_unique (h₁.comp hk.tendsto_atTop) ?_
  have ht := (h₂.sub ((hb.comp (hn.tendsto_atTop.comp hk.tendsto_atTop)).div_const 2)).cexp
  refine ht.congr fun i => ?_
  simp only [Function.comp_apply,h₃,h₄]
  rfl

theorem sector_field (v : First E) (m : ℕ) :
    ⇑(sector e J v m) =ᵐ[μ] fun s => wickCoeff (bilinear u v) m (OU.field e J v s) := by
  refine extract e J v (fun j => ?_) m
  refine (expo_field h _).trans ?_
  have hs : ⇑(OU.field e J ((node j : ℂ) • v)) =ᵐ[μ]
      (node j : ℂ) • ⇑(OU.field e J v) := by
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  filter_upwards [hs] with s hs
  rw [hs,bilinear_smul]
  rfl

omit h in
theorem wick_expo {m : ℕ} (v : Fin m → First E) :
    wick e v = ∑ ε : Fin m → Fin 2, sign ε • expo e (mixture v ε) m := by
  rw [wick_polar,Finset.smul_sum]
  exact Finset.sum_congr rfl fun ε _ => smul_comm _ _ _

/-- Wick products of first-chaos directions are polynomials in their fields. -/
theorem wick_polynomial {m : ℕ} (v : Fin m → First E) :
    ∃ f ∈ Algebra.adjoin ℂ (range (fun i => ⇑(OU.field e J (v i)))),
      ⇑(J (lp.single 2 m (wick e v))) =ᵐ[μ] f := by
  let A := Algebra.adjoin ℂ (range (fun i => ⇑(OU.field e J (v i))))
  let Y (ε : Fin m → Fin 2) : State → ℂ :=
    ∑ j, ((ε j).val : ℂ) • ⇑(OU.field e J (v j))
  have hY (ε) : Y ε ∈ A := Subalgebra.sum_mem _ fun j _ =>
    A.smul_mem (Algebra.subset_adjoin ⟨j,rfl⟩) _
  have hf (ε) : ⇑(OU.field e J (mixture v ε)) =ᵐ[μ] Y ε := by
    rw [mixture,map_sum]
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    refine eventuallyEq_sum fun j _ => ?_
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  refine ⟨∑ ε, sign ε • fun s => wickCoeff (bilinear u (mixture v ε)) m (Y ε s),
    Subalgebra.sum_mem _ fun ε _ => A.smul_mem (wickCoeff_mem A (hY ε) _ _) _,?_⟩
  have he : J (lp.single 2 m (wick e v)) = ∑ ε, sign ε • sector e J (mixture v ε) m := by
    rw [wick_expo]
    change J (lp.lsingle (𝕜 := ℂ) 2 m (∑ ε, sign ε • expo e (mixture v ε) m)) = _
    rw [map_sum,map_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [map_smul,map_smul]
    rfl
  rw [he]
  refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun ε _ => ?_)
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [sector_field h (mixture v ε) m,hf ε] with s h₁ h₂
  rw [Pi.smul_apply,Pi.smul_apply,h₁,h₂]

end Ordered.RingLoop.Wiener
end
