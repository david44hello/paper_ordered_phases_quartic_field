-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWienerSeries
public import Ordered.Proofs.FreeIntervalsStationary

/-! Section 22. Normalized exponentials of finite complex combinations of
independent standard normals. Their inner products are exponentials. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.RingLoop.Wiener
open ProbabilityTheory MeridianApprox.FreeIntervals
open OU (State μ)

/-- Complex coefficients on finitely many normal coordinates. -/
abbrev Coef := ℕ →₀ ℂ

def form : Coef →ₗ[ℂ] (State → ℂ) :=
  Finsupp.linearCombination ℂ (fun (i : ℕ) (s : State) => (s i : ℂ))

theorem form_on (g : Coef) {I : Finset ℕ} (h : g.support ⊆ I) (s : State) :
    form g s = ∑ i ∈ I, g i * (s i : ℂ) := by
  rw [form,Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset g h _ (by simp),
    Finset.sum_apply]
  rfl

theorem form_single (i : ℕ) (c : ℂ) (s : State) : form (Finsupp.single i c) s = c * (s i : ℂ) := by
  rw [form,Finsupp.linearCombination_single]
  rfl

theorem form_measurable (g : Coef) : Measurable (form g) := by
  have h : form g = fun s => ∑ i ∈ g.support, g i * (s i : ℂ) :=
    funext fun s => form_on g (Finset.Subset.refl _) s
  rw [h]
  fun_prop

def square (g : Coef) : ℂ := g.sum fun _ c => c^2

theorem square_on (g : Coef) {I : Finset ℕ} (h : g.support ⊆ I) :
    square g = ∑ i ∈ I, g i ^ 2 := Finsupp.sum_of_support_subset g h _ (by simp)

theorem square_smul (t : ℂ) (g : Coef) : square (t • g) = t^2 * square g := by
  rw [square_on (t • g) (Finsupp.support_smul (b := t) (g := g)),
    square_on g (Finset.Subset.refl _),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_apply,smul_eq_mul,mul_pow]

theorem factor_integrable (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (z * x)) (gaussianReal 0 1) := by
  have hm : AEStronglyMeasurable (fun x : ℝ => Complex.exp (z * x)) (gaussianReal 0 1) := by
    fun_prop
  rw [← integrable_norm_iff hm]
  refine (integrable_exp_mul_gaussianReal z.re).congr (ae_of_all _ fun x => ?_)
  simp [Complex.norm_exp]

theorem factor_integral (z : ℂ) :
    (∫ x : ℝ, Complex.exp (z * x) ∂gaussianReal 0 1) = Complex.exp (z^2/2) := by
  have h := complexMGF_id_gaussianReal (μ := 0) (v := 1) z
  simp only [complexMGF,id,Complex.ofReal_zero,mul_zero,NNReal.coe_one,Complex.ofReal_one,
    one_mul,zero_add] at h
  exact h

theorem restrict_law (I : Finset ℕ) :
    μ.map I.restrict = Measure.pi fun _ : I => gaussianReal 0 1 :=
  Measure.infinitePi_map_restrict (fun _ : ℕ => gaussianReal 0 1)

theorem exp_factor (g : Coef) (s : State) : Complex.exp (form g s) =
    ∏ i : g.support, Complex.exp (g i * (g.support.restrict s i : ℝ)) := by
  rw [form_on g (Finset.Subset.refl _),← Complex.exp_sum,← Finset.sum_coe_sort]
  rfl

theorem exp_integrable (g : Coef) : Integrable (fun s => Complex.exp (form g s)) μ := by
  have h : Integrable (fun y : g.support → ℝ => ∏ i : g.support, Complex.exp (g i * (y i : ℝ)))
      (μ.map g.support.restrict) := by
    rw [restrict_law]
    exact Integrable.fintype_prod (f := fun (i : g.support) (x : ℝ) => Complex.exp (g i * x))
      (fun i => factor_integrable _)
  have hh := h.comp_measurable (Finset.measurable_restrict g.support)
  exact hh.congr (ae_of_all _ fun s => (exp_factor g s).symm)

theorem exp_integral (g : Coef) : (∫ s, Complex.exp (form g s) ∂μ) = Complex.exp (square g / 2) := by
  have hm : Measurable
      (fun y : g.support → ℝ => ∏ i : g.support, Complex.exp (g i * (y i : ℝ))) := by fun_prop
  have h := integral_map (μ := μ) (Finset.measurable_restrict g.support).aemeasurable
    hm.aestronglyMeasurable
  rw [integral_congr_ae (ae_of_all _ fun s => exp_factor g s)]
  refine h.symm.trans ?_
  rw [restrict_law,integral_fintype_prod_eq_prod
    (f := fun (i : g.support) (x : ℝ) => Complex.exp (g i * x))]
  simp_rw [factor_integral]
  rw [← Complex.exp_sum,square_on g (Finset.Subset.refl _),Finset.sum_div]
  exact congrArg Complex.exp (Finset.sum_coe_sort g.support (fun i => g i ^ 2 / 2))

/-- The normalized exponential of a finite combination. -/
def coherent (g : Coef) (s : State) : ℂ := Complex.exp (form g s - square g / 2)

theorem coherent_smul (t : ℂ) (g : Coef) (s : State) :
    coherent (t • g) s = Complex.exp (t * form g s - t^2 * square g / 2) := by
  rw [coherent,map_smul,Pi.smul_apply,smul_eq_mul,square_smul]

theorem coherent_measurable (g : Coef) : Measurable (coherent g) := by
  have := form_measurable g
  unfold coherent
  fun_prop

theorem coherent_eq (g : Coef) (s : State) :
    coherent g s = Complex.exp (form g s) * Complex.exp (-(square g / 2)) := by
  rw [coherent,sub_eq_add_neg,Complex.exp_add]

theorem coherent_mem (g : Coef) : MemLp (coherent g) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (coherent_measurable g).aestronglyMeasurable]
  refine (((exp_integrable ((2:ℂ) • g)).mul_const (Complex.exp (-(square g)))).norm).congr
    (ae_of_all _ fun s => ?_)
  dsimp only
  rw [← norm_pow,coherent,← Complex.exp_natCast_mul,← Complex.exp_add,map_smul,Pi.smul_apply,
    smul_eq_mul]
  congr 2
  push_cast
  ring

theorem coherent_integral (g : Coef) : (∫ s, coherent g s ∂μ) = 1 := by
  simp_rw [coherent_eq]
  rw [integral_mul_const,exp_integral,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]

def coherentLp (g : Coef) : SlabTransfer.H μ := (coherent_mem g).toLp _

theorem coherent_ae (g : Coef) : ⇑(coherentLp g) =ᵐ[μ] coherent g := MemLp.coeFn_toLp _

def conjugate (g : Coef) : Coef := g.mapRange conj (map_zero _)

theorem conjugate_support (g : Coef) : (conjugate g).support ⊆ g.support :=
  Finsupp.support_mapRange

theorem form_conjugate (g : Coef) (s : State) : form (conjugate g) s = conj (form g s) := by
  rw [form_on _ (conjugate_support g),form_on g (Finset.Subset.refl _),map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [conjugate,Finsupp.mapRange_apply,map_mul,Complex.conj_ofReal]

theorem square_conjugate (g : Coef) : square (conjugate g) = conj (square g) := by
  rw [square_on _ (conjugate_support g),square_on g (Finset.Subset.refl _),map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [conjugate,Finsupp.mapRange_apply,map_pow]

theorem coherent_conj (g : Coef) (s : State) : conj (coherent g s) = coherent (conjugate g) s := by
  rw [coherent,coherent,← Complex.exp_conj,map_sub,map_div₀,form_conjugate,square_conjugate,
    show conj (2:ℂ) = 2 from Complex.conj_ofReal 2]

def overlap (f g : Coef) : ℂ := f.sum fun i c => conj c * g i

theorem square_add (f g : Coef) :
    square (conjugate f + g) = square (conjugate f) + square g + 2 * overlap f g := by
  classical
  let I := f.support ∪ g.support
  have hf : f.support ⊆ I := Finset.subset_union_left
  have hg : g.support ⊆ I := Finset.subset_union_right
  have hc := (conjugate_support f).trans hf
  rw [square_on (conjugate f + g) ((Finsupp.support_add).trans (Finset.union_subset hc hg)),
    square_on _ hc,square_on _ hg,overlap,Finsupp.sum_of_support_subset f hf _ (by simp),
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_apply,conjugate,Finsupp.mapRange_apply]
  ring

theorem coherent_mul (f g : Coef) (s : State) : conj (coherent f s) * coherent g s =
    Complex.exp (overlap f g) * coherent (conjugate f + g) s := by
  rw [coherent_conj,coherent,coherent,coherent,← Complex.exp_add,← Complex.exp_add,map_add,
    Pi.add_apply,square_add]
  congr 1
  ring

theorem coherent_inner (f g : Coef) :
    ⟪coherentLp f,coherentLp g⟫_ℂ = Complex.exp (overlap f g) := by
  rw [L2.inner_def]
  have h : (fun s => ⟪coherentLp f s,coherentLp g s⟫_ℂ) =ᵐ[μ]
      fun s => Complex.exp (overlap f g) * coherent (conjugate f + g) s := by
    filter_upwards [coherent_ae f,coherent_ae g] with s hf hg
    rw [RCLike.inner_apply',hf,hg]
    exact coherent_mul f g s
  rw [integral_congr_ae h,integral_const_mul,coherent_integral,mul_one]

end Ordered.RingLoop.Wiener
end
