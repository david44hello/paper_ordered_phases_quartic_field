-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWienerFock
public import Ordered.Proofs.RingLoopWienerTotal
public import Ordered.Proofs.FreeIntervalsFock
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Section 22. The Wiener–Itô isometry of an orthonormal basis of the
first chaos. It is fixed by its values on exponential vectors, and it
sends each tensor power of a direction to a polynomial in one field. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.RingLoop.Wiener
open MeridianDensity MeridianApprox.FreeIntervals
open OU (State μ)

section
variable {I A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]

theorem combination_dense {a : I → A} (ha : ∀ x, (∀ i, ⟪a i,x⟫_ℂ = 0) → x = 0) :
    DenseRange (Finsupp.linearCombination ℂ a) := by
  change Dense ((LinearMap.range (Finsupp.linearCombination ℂ a)) : Set A)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro x hx
  refine ha x fun i => ?_
  refine Submodule.inner_right_of_mem_orthogonal
    ((LinearMap.range (Finsupp.linearCombination ℂ a)).le_topologicalClosure ?_) hx
  exact ⟨Finsupp.single i 1,by rw [Finsupp.linearCombination_single,one_smul]⟩

omit [CompleteSpace A] in
theorem combination_inner (a : I → A) (c : I →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ a c,Finsupp.linearCombination ℂ a c⟫_ℂ =
      ∑ i ∈ c.support, ∑ j ∈ c.support, conj (c i) * (c j * ⟪a i,a j⟫_ℂ) := by
  rw [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_left,inner_smul_right]

/-- Two total families with the same Gram matrix are unitarily equivalent. -/
theorem gram_isometry {a : I → A} {b : I → B} (h : ∀ i j, ⟪b i,b j⟫_ℂ = ⟪a i,a j⟫_ℂ)
    (ha : ∀ x, (∀ i, ⟪a i,x⟫_ℂ = 0) → x = 0) (hb : ∀ x, (∀ i, ⟪b i,x⟫_ℂ = 0) → x = 0) :
    ∃ J : A ≃ₗᵢ[ℂ] B, ∀ i, J (a i) = b i := by
  have hn (c : I →₀ ℂ) : ‖Finsupp.linearCombination ℂ b (LinearEquiv.refl ℂ (I →₀ ℂ) c)‖ =
      ‖Finsupp.linearCombination ℂ a c‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
      LinearEquiv.refl_apply,combination_inner,combination_inner]
    simp_rw [h]
  let J := (LinearEquiv.refl ℂ (I →₀ ℂ)).extendOfIsometry (Finsupp.linearCombination ℂ a)
    (Finsupp.linearCombination ℂ b) (combination_dense ha) (combination_dense hb) hn
  refine ⟨J,fun i => ?_⟩
  have he := (LinearEquiv.refl ℂ (I →₀ ℂ)).extendOfIsometry_eq (Finsupp.linearCombination ℂ a)
    (Finsupp.linearCombination ℂ b) (combination_dense ha) (combination_dense hb) hn
    (Finsupp.single i 1)
  rw [LinearEquiv.refl_apply,Finsupp.linearCombination_single,Finsupp.linearCombination_single,
    one_smul,one_smul] at he
  exact he
end

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (e : OrthonormalBasis ι ℂ E) (u : HilbertBasis ℕ ℂ (First E))

/-- The first-chaos direction with given coefficients. -/
def dir : Coef →ₗ[ℂ] First E := Finsupp.linearCombination ℂ u

theorem dir_single (i : ℕ) : dir u (Finsupp.single i 1) = u i := by
  rw [dir,Finsupp.linearCombination_single,one_smul]

theorem dir_inner (f g : Coef) : ⟪dir u f,dir u g⟫_ℂ = overlap f g :=
  u.orthonormal.inner_finsupp_eq_sum_left f g

theorem dir_dense : Dense ((LinearMap.range (dir u)) : Set (First E)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,dir,Finsupp.range_linearCombination]
  exact u.dense_span

/-- The defining property of the isometry on exponential vectors. -/
def Chaotic (J : Fock ι ≃ₗᵢ[ℂ] SlabTransfer.H μ) : Prop :=
  ∀ g, J (expo e (dir u g)) = coherentLp g

theorem exists_isometry : ∃ J : Fock ι ≃ₗᵢ[ℂ] SlabTransfer.H μ, Chaotic e u J := by
  refine gram_isometry (a := fun g => expo e (dir u g)) (b := coherentLp) (fun f g => ?_)
    (fun x hx => ?_) coherent_total
  · rw [coherent_inner,expo_inner,dir_inner]
  · refine expo_total e _ (dir_dense u) x ?_
    rintro _ ⟨g,rfl⟩
    exact hx g

variable {e u} {J : Fock ι ≃ₗᵢ[ℂ] SlabTransfer.H μ}

theorem Chaotic.vacuum (h : Chaotic e u J) :
    J (MeridianDensity.vacuum ι) = MeridianApprox.Slice.one (μ := μ) := by
  rw [← expo_zero e,← map_zero (dir u),h]
  apply Lp.ext
  refine (coherent_ae 0).trans ?_
  have h₁ : ⇑(MeridianApprox.Slice.one (μ := μ)) =ᵐ[μ] fun _ => (1:ℂ) := MemLp.coeFn_toLp _
  refine EventuallyEq.trans (ae_of_all _ fun s => ?_) h₁.symm
  simp [coherent,square]

variable (e J)

def sector (v : First E) (m : ℕ) : SlabTransfer.H μ := J (lp.single 2 m (expo e v m))

theorem sector_norm (v : First E) (m : ℕ) : ‖sector e J v m‖ = ‖expo e v m‖ := by
  rw [sector,J.norm_map,lp.norm_single (by norm_num)]

theorem sector_sum (v : First E) (t : ℂ) :
    HasSum (fun m => t^m • sector e J v m) (J (expo e (t • v))) := by
  have h := (J.toContinuousLinearEquiv : Fock ι →L[ℂ] SlabTransfer.H μ).hasSum
    (lp.hasSum_single (p := 2) (by norm_num) (expo e (t • v)))
  have he : (fun m => t^m • sector e J v m) =
      fun m => J (lp.single 2 m (expo e (t • v) m)) := by
    funext m
    rw [expo_scale,lp.single_smul,map_smul]
    rfl
  rw [he]
  exact h

/-- Read the chaos components off the exponentials along a sequence. -/
theorem extract (v : First E) {Y : State → ℂ} {β : ℂ}
    (h : ∀ j : ℕ, ⇑(J (expo e ((node j : ℂ) • v))) =ᵐ[μ]
      fun s => Complex.exp ((node j : ℂ) * Y s - (node j : ℂ)^2*β/2)) (m : ℕ) :
    ⇑(sector e J v m) =ᵐ[μ] fun s => wickCoeff β m (Y s) := by
  have hn : Summable (fun m => ‖sector e J v m‖) := by
    simp_rw [sector_norm]
    exact expo_summable e v
  have hp : ∀ᵐ s ∂μ, Summable (fun m => ‖sector e J v m s‖) := by
    refine summable_norm_of_tsum_eLpNorm_ne_top (p := 2) (by norm_num) ?_
    have := tsum_eNorm_ne_top_iff_summable_norm.mpr hn
    simpa only [Lp.eNorm_def] using this
  have hs (j : ℕ) : Summable (fun m => ‖(node j : ℂ)^m • sector e J v m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hn
    rw [norm_smul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (node_norm j))
  have hq : ∀ᵐ s ∂μ, ∀ j, HasSum (fun m => ((node j : ℂ)^m • sector e J v m) s)
      (J (expo e ((node j : ℂ) • v)) s) := by
    refine ae_all_iff.mpr fun j => ?_
    have := Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr (hs j))
    rwa [(sector_sum e J v (node j)).tsum_eq] at this
  have hc : ∀ᵐ s ∂μ, ∀ j m, ((node j : ℂ)^m • sector e J v m) s =
      (node j : ℂ)^m * sector e J v m s :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun m => Lp.coeFn_smul _ _
  filter_upwards [hp,hq,hc,ae_all_iff.mpr h] with s h₁ h₂ h₃ h₄
  refine wick_unique h₁ (fun j => ?_) m
  rw [← h₄ j,← (h₂ j).tsum_eq]
  exact tsum_congr fun k => by rw [h₃,mul_comm]

end Ordered.RingLoop.Wiener
end
