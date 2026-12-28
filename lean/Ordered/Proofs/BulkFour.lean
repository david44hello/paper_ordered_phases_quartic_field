-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Parity

/-! A four-copy inequality for a finite zero-field ferromagnetic quartic
law. At each site reflect in the hyperplane perpendicular to (1,1,1,1).
The sole sign-sensitive term of the transformed onsite log density is
+6λ times the product of the four reflected coordinates. This allows the
finite sign expansion of Ordered.Parity, with one extra four-spin term. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk

namespace Four

open LatticeGibbs.Quartic Parity

abbrev Row := Fin 4 → ℝ
abbrev Quad (I : Type) := Config I × Config I

variable {I : Type}

def row (z : Quad I) (i : I) : Row := ![z.1.1 i, z.1.2 i, z.2.1 i, z.2.2 i]

def pack (u : I → Row) : Quad I :=
  ((fun i => u i 0,fun i => u i 1),(fun i => u i 2,fun i => u i 3))

lemma row_pack (u : I → Row) (i : I) : row (pack u) i = u i := by
  funext k
  fin_cases k <;> rfl

lemma row_ext {z w : Quad I} (h : ∀ i, row z i = row w i) : z = w := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · exact congrFun (h i) 0
  · exact congrFun (h i) 1
  · exact congrFun (h i) 2
  · exact congrFun (h i) 3

lemma row_add (z w : Quad I) (i : I) : row (z+w) i = row z i + row w i := by
  funext k
  fin_cases k <;> rfl

lemma row_smul (c : ℝ) (z : Quad I) (i : I) : row (c • z) i = c • row z i := by
  funext k
  fin_cases k <;> rfl

def reflect : Row →ₗ[ℝ] Row where
  toFun x k := x k - (x 0 + x 1 + x 2 + x 3)/2
  map_add' x y := by funext k; simp only [Pi.add_apply]; ring
  map_smul' c x := by
    funext k
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma reflect_twice (x : Row) : reflect (reflect x) = x := by
  funext k
  simp only [reflect,LinearMap.coe_mk,AddHom.coe_mk]
  ring

def mass (x : Row) := (x 0)^2 + (x 1)^2 + (x 2)^2 + (x 3)^2
def fourth (x : Row) := (x 0)^4 + (x 1)^4 + (x 2)^4 + (x 3)^4
def mark (x : Row) := x 0 * x 1 * x 2 * x 3
def dot (x y : Row) := x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3

lemma dot_reflect (x y : Row) : dot (reflect x) (reflect y) = dot x y := by
  simp only [dot,reflect,LinearMap.coe_mk,AddHom.coe_mk]
  ring

lemma mass_reflect (x : Row) : mass (reflect x) = mass x := by
  simpa only [dot,mass,sq] using dot_reflect x x

lemma fourth_reflect (x : Row) :
    fourth (reflect x) = 3/4 * (mass x)^2 - 1/2 * fourth x - 6 * mark x := by
  simp only [fourth,mass,mark,reflect,LinearMap.coe_mk,AddHom.coe_mk]
  ring

def y (z : Quad I) (i : I) : Row := reflect (row z i)

abbrev Signs (I : Type) := I × Fin 4 → Bool

def flip (s : Signs I) : Quad I →ₗ[ℝ] Quad I where
  toFun z := pack fun i => reflect (fun k => spin (s (i,k)) * y z i k)
  map_add' z w := by
    apply row_ext
    intro i
    rw [row_add,row_pack,row_pack,row_pack,← map_add]
    apply congrArg reflect
    funext k
    simp only [y,row_add,map_add,Pi.add_apply,mul_add]
  map_smul' c z := by
    apply row_ext
    intro i
    rw [RingHom.id_apply,row_smul,row_pack,row_pack,← map_smul]
    apply congrArg reflect
    funext k
    simp only [y,row_smul,map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]

lemma y_flip (s : Signs I) (z : Quad I) (i : I) (k : Fin 4) :
    y (flip s z) i k = spin (s (i,k)) * y z i k := by
  simp only [y,flip,LinearMap.coe_mk,AddHom.coe_mk,row_pack,reflect_twice]

lemma flip_twice (s : Signs I) : Function.Involutive (flip s) := by
  intro z
  apply row_ext
  intro i
  apply (show Function.Involutive reflect from reflect_twice).injective
  change y (flip s (flip s z)) i = y z i
  funext k
  rw [y_flip,y_flip]
  cases h : s (i,k) <;> simp [spin]

variable [Fintype I]

lemma preserving (s : Signs I) : MeasurePreserving (flip s) volume volume := by
  let L := flip s
  have hi : L * L = 1 := LinearMap.ext (flip_twice s)
  have hd : LinearMap.det L * LinearMap.det L = 1 := by rw [← map_mul, hi, map_one]
  have ha : |LinearMap.det L| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, pow_two, hd, Real.sqrt_one]
  have hn : LinearMap.det L ≠ 0 := abs_pos.mp (by rw [ha]; norm_num)
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  change Measure.map L volume = volume
  have : Measure.IsAddHaarMeasure (volume : Measure (Config I)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (I → ℝ)) (volume : Measure (I → ℝ))
  have : Measure.IsAddHaarMeasure (volume : Measure (Quad I)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Config I)) (volume : Measure (Config I))
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, abs_inv, ha,
    inv_one, ENNReal.ofReal_one, one_smul]

def orient (z : Quad I) : Signs I := fun a => decide (y z a.1 a.2 < 0)
def sample (z : Quad I) (s : Signs I) := flip (Parity.shift (orient z) s) z

omit [Fintype I] in
lemma y_sample (z : Quad I) (i : I) (k : Fin 4) (s : Signs I) :
    y (sample z s) i k = |y z i k| * spin (s (i,k)) := by
  rw [sample,y_flip,spin_shift]
  by_cases h : y z i k < 0
  · rw [abs_of_neg h]
    cases hs : s (i,k) <;> simp [spin,orient,h]
  · rw [abs_of_nonneg (not_lt.mp h)]
    simp [spin,orient,h,mul_comm]

omit [Fintype I] in
lemma square_sample (z : Quad I) (i : I) (k : Fin 4) (s : Signs I) :
    (y (sample z s) i k)^2 = (y z i k)^2 := by
  rw [y_sample,mul_pow,sq_abs]
  cases h : s (i,k) <;> simp [spin]

omit [Fintype I] in
lemma mass_sample (z : Quad I) (i : I) (s : Signs I) :
    mass (y (sample z s) i) = mass (y z i) := by
  simp only [mass,square_sample]

omit [Fintype I] in
lemma fourth_sample (z : Quad I) (i : I) (s : Signs I) :
    fourth (y (sample z s) i) = fourth (y z i) := by
  have he (k : Fin 4) : y (sample z s) i k ^ 4 = y z i k ^ 4 := by
    rw [show 4 = 2 * 2 by rfl,pow_mul,pow_mul,square_sample]
  simp only [fourth,he]

omit [Fintype I] in
lemma mark_pos (z : Quad I) (i : I) :
    SignPositive (fun s => mark (y (sample z s) i)) := by
  simp only [mark,y_sample]
  exact .mul (.mul (.mul (.mul (.const (abs_nonneg _)) (.coord _))
    (.mul (.const (abs_nonneg _)) (.coord _))) (.mul (.const (abs_nonneg _)) (.coord _)))
    (.mul (.const (abs_nonneg _)) (.coord _))

omit [Fintype I] in
lemma mark_exp (z : Quad I) (i : I) {c : ℝ} (hc : 0 ≤ c) :
    SignPositive (fun s => Real.exp (c * mark (y (sample z s) i))) := by
  let a := c * (|y z i 0| * |y z i 1| * |y z i 2| * |y z i 3|)
  have ha : 0 ≤ a := by unfold a; positivity
  have he : (fun s => Real.exp (c * mark (y (sample z s) i))) =
      fun s => Real.cosh a + Real.sinh a *
        (spin (s (i,0)) * spin (s (i,1)) * spin (s (i,2)) * spin (s (i,3))) := by
    funext s
    simp only [mark,y_sample]
    cases s (i,0) <;> cases s (i,1) <;> cases s (i,2) <;> cases s (i,3) <;>
      simp [a,spin,Real.cosh_add_sinh,← sub_eq_add_neg,Real.cosh_sub_sinh]
  rw [he]
  exact .add (.const (Real.cosh_pos _).le)
    (.mul (.const (Real.sinh_nonneg_iff.mpr ha))
      (.mul (.mul (.mul (.coord _) (.coord _)) (.coord _)) (.coord _)))

omit [Fintype I] in
lemma dot_exp (z : Quad I) (i j : I) {c : ℝ} (hc : 0 ≤ c) :
    SignPositive (fun s => Real.exp (c * dot (y (sample z s) i) (y (sample z s) j))) := by
  have he (k : Fin 4) :
      SignPositive (fun s => Real.exp (c * (y (sample z s) i k * y (sample z s) j k))) := by
    simp_rw [y_sample]
    convert SignPositive.edge (i,k) (j,k)
      (mul_nonneg hc (mul_nonneg (abs_nonneg (y z i k)) (abs_nonneg (y z j k)))) using 1
    funext s
    congr 1
    ring
  simp only [dot,mul_add,Real.exp_add]
  exact .mul (.mul (.mul (he 0) (he 1)) (he 2)) (he 3)


variable (J : I → I → ℝ) (r l : I → ℝ)

def prob := (twoCopies J r l).prod (twoCopies J r l)
def dens (z : Quad I) := pairDensity J r l z.1 * pairDensity J r l z.2

def base (i : I) (x : Row) :=
  -(r i/2) * mass x - l i * (3/4 * (mass x)^2 - 1/2 * fourth x)

omit [Fintype I] in
lemma onsite_eq (x : Row) (i : I) :
    -(r i/2) * mass x - l i * fourth x =
    base r l i (reflect x) + (6*l i) * mark (reflect x) := by
  have h := fourth_reflect (reflect x)
  rw [reflect_twice] at h
  unfold base
  rw [h,mass_reflect]
  ring

lemma total_log (z : Quad I) :
    logWeight J 0 r l z.1.1 + logWeight J 0 r l z.1.2 +
      (logWeight J 0 r l z.2.1 + logWeight J 0 r l z.2.2) =
    (∑ i, (base r l i (y z i) + (6*l i) * mark (y z i))) +
    ∑ i, ∑ j, (J i j/2) * dot (y z i) (y z j) := by
  simp only [y,← onsite_eq,dot_reflect,logWeight,Pi.zero_apply,zero_mul,zero_sub]
  rw [add_add_add_comm (∑ _, _) _ (∑ _, _),add_add_add_comm (∑ _, _) _ (∑ _, _)]
  rw [add_add_add_comm]
  congr 1
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mass,fourth,row]
    ring
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [dot,row]
    ring

lemma factor (z : Quad I) :
    dens J r l z =
      (partitionFn J 0 r l)⁻¹ ^ 4 *
      ((∏ i, Real.exp (base r l i (y z i)) * Real.exp ((6*l i) * mark (y z i))) *
       ∏ i, ∏ j, Real.exp (J i j/2 * dot (y z i) (y z j))) := by
  simp only [← Real.exp_add, ← Real.exp_sum, ← total_log, dens,pairDensity,density,weight]
  simp only [Real.exp_add]
  ring

lemma density_signs (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i) (z : Quad I) :
    SignPositive (fun s => dens J r l (sample z s)) := by
  have h (i : I) (s : Signs I) :
      base r l i (y (sample z s) i) = base r l i (y z i) := by
    rw [base,base,mass_sample,fourth_sample]
  simp_rw [factor,h]
  refine .mul (.const (by positivity)) (.mul ?_ ?_)
  · apply SignPositive.prod
    intro i _
    exact .mul (.const (Real.exp_pos _).le) (mark_exp z i (mul_nonneg (by norm_num) (hl i).le))
  · apply SignPositive.prod
    intro i _
    apply SignPositive.prod
    intro j _
    exact dot_exp z i j (div_nonneg (hj i j) (by norm_num))

lemma dens_nonneg (hl : ∀ i, 0 < l i) (z : Quad I) : 0 ≤ dens J r l z :=
  mul_nonneg (mul_nonneg (density_pos _ _ _ _ hl _).le (density_pos _ _ _ _ hl _).le)
    (mul_nonneg (density_pos _ _ _ _ hl _).le (density_pos _ _ _ _ hl _).le)

lemma prob_eq (hl : ∀ i, 0 < l i) :
    prob J r l = volume.withDensity (fun z => ENNReal.ofReal (dens J r l z)) := by
  have hm : Measurable (fun z => ENNReal.ofReal (pairDensity J r l z)) :=
    (((continuous_density J 0 r l).comp continuous_fst).mul
      ((continuous_density J 0 r l).comp continuous_snd)).measurable.ennreal_ofReal
  rw [prob,twoCopies_eq J r l hl,prod_withDensity hm hm,Measure.volume_eq_prod]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul
    (mul_nonneg (density_pos J 0 r l hl z.1.1).le (density_pos J 0 r l hl z.1.2).le)).symm


/-- Lower bounds by an even factor times the four-spin monomial can
be integrated without expanding any infinite series. -/
lemma integral_lower (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    (i : I) {F : Quad I → ℝ} (hF : Integrable F (prob J r l))
    (h : ∀ z, 16 * (mass (y z i))^2 * mark (y z i) ≤ F z) :
    0 ≤ ∫ z, F z ∂prob J r l := by
  have hm : Measurable (fun z => ENNReal.ofReal (dens J r l z)) := by
    have hp : Continuous (pairDensity J r l) :=
      ((continuous_density J 0 r l).comp continuous_fst).mul
        ((continuous_density J 0 r l).comp continuous_snd)
    exact ((hp.comp continuous_fst).mul (hp.comp continuous_snd)).measurable.ennreal_ofReal
  have hr (z : Quad I) : (ENNReal.ofReal (dens J r l z)).toReal = dens J r l z :=
    ENNReal.toReal_ofReal (dens_nonneg J r l hl z)
  rw [prob_eq J r l hl,integrable_withDensity_iff_integrable_smul' hm (by simp)] at hF
  rw [prob_eq J r l hl,integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp only [hr,smul_eq_mul] at hF ⊢
  let G := fun z => dens J r l z * F z
  have hsign (z : Quad I) : 0 ≤ ∑ s : Signs I, G (flip s z) := by
    rw [← Equiv.sum_comp (Parity.shift (orient z))]
    have hp : SignPositive (fun s => dens J r l (sample z s) *
        (16 * (mass (y z i))^2 * mark (y (sample z s) i))) :=
      .mul (density_signs J r l hj hl z) (.mul (.const (by positivity)) (mark_pos z i))
    refine hp.sum_nonneg.trans (Finset.sum_le_sum fun s _ => ?_)
    have hx := h (sample z s)
    rw [mass_sample] at hx
    exact mul_le_mul_of_nonneg_left hx (dens_nonneg J r l hl _)
  have hi (s : Signs I) : Integrable (fun z => G (flip s z)) :=
    (preserving s).integrable_comp_of_integrable hF
  have he (s : Signs I) : (∫ z, G (flip s z)) = ∫ z, G z := by
    have hp := preserving s
    have hu : AEStronglyMeasurable G (Measure.map (flip s) volume) := by
      rw [hp.map_eq]
      exact hF.aestronglyMeasurable
    rw [← integral_map hp.measurable.aemeasurable hu, hp.map_eq]
  have hsum : 0 ≤ ∫ z, ∑ s : Signs I, G (flip s z) := integral_nonneg hsign
  rw [integral_finsetSum _ (fun s _ => hi s)] at hsum
  simp only [he, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hsum
  exact nonneg_of_mul_nonneg_right hsum (by positivity)

end Four
end Ordered.Bulk
end
