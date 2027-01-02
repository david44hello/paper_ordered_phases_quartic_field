-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltBackSpace

/-! The mixed term on the segment from the Gaussian to the interacting path. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical InnerProductSpace
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

section BackPolynomial
variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Real functions of the field which are evaluations of polynomials. -/
def BackPolyField (F : (Fin k → ℝ) → ℝ) : Prop := ∃ f : MvPolynomial (Fin k) ℝ, ∀ y, F y = f.eval y

theorem backPolyField_const (c : ℝ) : BackPolyField (fun _ : Fin k → ℝ => c) :=
  ⟨MvPolynomial.C c,fun y => by simp⟩
theorem backPolyField_coord (i : Fin k) : BackPolyField (fun y : Fin k → ℝ => y i) :=
  ⟨MvPolynomial.X i,fun y => by simp⟩
theorem BackPolyField.add {F F' : (Fin k → ℝ) → ℝ} (h : BackPolyField F) (h' : BackPolyField F') :
    BackPolyField (fun y => F y + F' y) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨f',hf'⟩ := h'
  exact ⟨f+f',fun y => by simp only [hf,hf',map_add]⟩
theorem BackPolyField.mul {F F' : (Fin k → ℝ) → ℝ} (h : BackPolyField F) (h' : BackPolyField F') :
    BackPolyField (fun y => F y * F' y) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨f',hf'⟩ := h'
  exact ⟨f*f',fun y => by simp only [hf,hf',map_mul]⟩
theorem BackPolyField.sub {F F' : (Fin k → ℝ) → ℝ} (h : BackPolyField F) (h' : BackPolyField F') :
    BackPolyField (fun y => F y - F' y) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨f',hf'⟩ := h'
  exact ⟨f-f',fun y => by simp only [hf,hf',map_sub]⟩
theorem BackPolyField.pow {F : (Fin k → ℝ) → ℝ} (h : BackPolyField F) (n : ℕ) : BackPolyField (fun y => F y ^ n) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f^n,fun y => by simp only [hf,map_pow]⟩
theorem BackPolyField.sum {ι : Type} (s : Finset ι) {F : ι → (Fin k → ℝ) → ℝ} (h : ∀ i, BackPolyField (F i)) :
    BackPolyField (fun y => ∑ i ∈ s, F i y) := by
  choose f hf using h
  exact ⟨∑ i ∈ s, f i,fun y => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hf i y⟩

theorem backPolyField_first (S : Scale.Graph (Fin k)) (i : Fin k) : BackPolyField fun y => S.deriv₁ i (y i) := by
  unfold Scale.Graph.deriv₁
  exact ((backPolyField_const _).mul (((backPolyField_coord i).pow 3).sub ((backPolyField_const _).mul (backPolyField_coord i)))).add
    ((backPolyField_const _).mul (backPolyField_coord i))

theorem backPolyField_second (S : Scale.Graph (Fin k)) (i : Fin k) : BackPolyField fun y => S.deriv₂ i (y i) := by
  unfold Scale.Graph.deriv₂
  exact ((backPolyField_const _).mul (((backPolyField_coord i).pow 2).sub (backPolyField_const _))).add (backPolyField_const _)

theorem backPolyField_third (S : Scale.Graph (Fin k)) (i : Fin k) :
    BackPolyField fun y => Polynomial.third S i (y i) := by
  unfold Polynomial.third
  exact (backPolyField_const _).mul (backPolyField_coord i)

theorem backPolyField_cube (S : Scale.Graph (Fin k)) (i j : Fin k) :
    BackPolyField fun y => Polynomial.cube S i j (y i) (y j) := by
  unfold Polynomial.cube
  exact ((backPolyField_const _).mul (backPolyField_coord i)).add
    ((backPolyField_const _).mul ((backPolyField_coord i).sub (backPolyField_coord j)))

theorem backPolyField_r (S : Scale.Graph (Fin k)) (i : Fin k) : BackPolyField fun y => Polynomial.r S y i := by
  unfold Polynomial.r Scale.single Polynomial.row
  exact BackPolyField.sum _ fun j => (backPolyField_const _).mul ((((backPolyField_const _).mul (backPolyField_cube S i j)).sub
    (((backPolyField_const _).mul (backPolyField_second S i)).mul (backPolyField_first S j))).sub
    (((backPolyField_const _).mul (backPolyField_third S i)).mul (backPolyField_second S j)))

theorem backPolyField_polarized (S S' : Scale.Graph (Fin k)) (i j : Fin k) :
    BackPolyField fun y => Polynomial.polarized S S' i j (y i) (y j) := by
  unfold Polynomial.polarized
  exact (((backPolyField_const _).mul (backPolyField_cube S i j)).sub
    (((backPolyField_const _).mul (backPolyField_second S i)).mul (backPolyField_first S' j))).sub
    (((backPolyField_const _).mul (backPolyField_third S i)).mul (backPolyField_second S' j))

theorem backPolyField_dotR (S : Scale.Graph (Fin k)) (a : Fin k → ℝ) (i : Fin k) :
    BackPolyField fun y => Polynomial.dotR S a y i := by
  unfold Polynomial.dotR Scale.single
  exact BackPolyField.sum _ fun j => (backPolyField_const _).mul
    ((backPolyField_polarized _ _ i j).add (backPolyField_polarized _ _ i j))

theorem backPolyField_mixedDot (S : Scale.Graph (Fin k)) (H : Fin k → Fin k → ℝ) (a : Fin k → ℝ) :
    BackPolyField (Polynomial.mixedDot S H a) := by
  unfold Polynomial.mixedDot Scale.pair Polynomial.p
  exact BackPolyField.sum _ fun i => BackPolyField.sum _ fun j => (backPolyField_const _).mul
    ((((backPolyField_first (Polynomial.dotted S a) i).mul (backPolyField_const _)).mul (backPolyField_r S j)).add
      (((backPolyField_first S i).mul (backPolyField_const _)).mul (backPolyField_dotR S a j)))

/-- On a segment, a polynomial is a polynomial in the parameter whose coefficients are polynomials in the two ends. -/
theorem back_poly_segment (f : MvPolynomial (Fin k) ℝ) :
    ∃ q : _root_.Polynomial (MvPolynomial (Fin k ⊕ Fin k) ℝ), ∀ (x y : Fin k → ℝ) (u : ℝ),
      f.eval (fun i => y i + u*(x i - y i)) =
        (q.map (MvPolynomial.eval (Sum.elim x y))).eval u := by
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨.C (.C r),fun x y u => by simp⟩
  | add f f' h h' =>
    obtain ⟨q,hq⟩ := h
    obtain ⟨q',hq'⟩ := h'
    exact ⟨q+q',fun x y u => by simp [hq,hq']⟩
  | mul_X f i h =>
    obtain ⟨q,hq⟩ := h
    exact ⟨q*(.C (.X (.inr i)) + .X * .C (.X (.inl i) - .X (.inr i))),fun x y u => by simp [hq]⟩

/-- All moments. This class is closed under sums and products. -/
def BackAllMoments (P : Measure Ω) (f : Ω → ℝ) : Prop :=
  AEStronglyMeasurable f P ∧ ∀ q : ℕ, Integrable (fun z => |f z|^q) P

theorem BackAllMoments.add {f f' : Ω → ℝ} (h : BackAllMoments P f) (h' : BackAllMoments P f') :
    BackAllMoments P (fun z => f z + f' z) := by
  refine ⟨h.1.add h'.1,fun q => ((((h.2 q).add (h'.2 q)).const_mul (2^q)).mono'
    ((h.1.add h'.1).norm.pow q) (.of_forall fun z => ?_))⟩
  have h₁ : |f z + f' z| ≤ 2 * max |f z| |f' z| := (abs_add_le _ _).trans (by
    linarith [le_max_left |f z| |f' z|,le_max_right |f z| |f' z|])
  have h₂ : (max |f z| |f' z|)^q ≤ |f z|^q + |f' z|^q := by
    rcases max_choice |f z| |f' z| with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc |f z + f' z|^q ≤ (2 * max |f z| |f' z|)^q := pow_le_pow_left₀ (abs_nonneg _) h₁ q
    _ = 2^q * (max |f z| |f' z|)^q := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem BackAllMoments.mul {f f' : Ω → ℝ} (h : BackAllMoments P f) (h' : BackAllMoments P f') :
    BackAllMoments P (fun z => f z * f' z) := by
  refine ⟨h.1.mul h'.1,fun q => (((h.2 (2*q)).add (h'.2 (2*q))).mono'
    ((h.1.mul h'.1).norm.pow q) (.of_forall fun z => ?_))⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_mul,mul_pow]
  change _ ≤ |f z|^(2*q) + |f' z|^(2*q)
  rw [mul_comm 2 q,pow_mul,pow_mul]
  linarith [sq_nonneg (|f z|^q - |f' z|^q),sq_nonneg (|f z|^q + |f' z|^q)]

theorem backAllMoments_poly [IsProbabilityMeasure P] {ι : Type} {X : Ω → ι → ℝ}
    (hX : ∀ i, BackAllMoments P (fun z => X z i)) (f : MvPolynomial ι ℝ) :
    BackAllMoments P (fun z => f.eval (X z)) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp only [MvPolynomial.eval_C]; exact ⟨aestronglyMeasurable_const,fun q => integrable_const _⟩
  | add f f' h h' => simp only [map_add]; exact h.add h'
  | mul_X f i h => simp only [map_mul,MvPolynomial.eval_X]; exact h.mul (hX i)

theorem BackAllMoments.integrable [IsProbabilityMeasure P] {f : Ω → ℝ} (h : BackAllMoments P f) :
    Integrable f P := by
  have h₁ := h.2 1
  simp only [pow_one] at h₁
  exact h₁.mono' h.1 (.of_forall fun z => le_of_eq (Real.norm_eq_abs _))

/-- The optimal choice in the arithmetic mean bound. -/
theorem back_le_mul {r p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ l > 0, r ≤ (l*p^2 + l⁻¹*q^2)/2) : r ≤ p*q := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε/(p+q+1)
  have hδ : 0 < δ := by positivity
  have hs : δ*(p+q) ≤ ε := by
    have : δ*(p+q+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have h₁ := h ((q+δ)/(p+δ)) (by positivity)
  have h₂ : (q+δ)/(p+δ)*p^2 ≤ (q+δ)*p := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have : 0 ≤ (q+δ)*p*δ := by positivity
    linarith
  have h₃ : ((q+δ)/(p+δ))⁻¹*q^2 ≤ (p+δ)*q := by
    rw [inv_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have : 0 ≤ (p+δ)*q*δ := by positivity
    linarith
  linarith [mul_nonneg hp hq]

end BackPolynomial

section BackMixed
variable {k : ℕ} {G : Collars.Grid (Fin k)} {T : ℝ → Fin k → Fin k → ℝ} {a v : Fin k → ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {M t d : ℝ} (S : Scale.Graph (Fin k))
  (H : Fin k → Fin k → ℝ)

/-- Pairing of a gradient, divided by the weight, with a displacement. Only the sum has to be measurable. -/
theorem back_pairing (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    {y f : Ω → Fin k → ℝ} {b b' : ℝ} (hy : Moment G v P M 2 (fun z i => y z i / v i) b)
    (hf : Moment G v P M 2 f b') : |M⁻¹ * ∫ z, ∑ i, G.w i * y z i * f z i ∂P| ≤ b*b' := by
  refine back_le_mul hy.1 hf.1 fun l hl => ?_
  have hW (i) : 0 ≤ G.w i * v i := mul_nonneg (hw i).le (hv i).le
  have hi (i) : Integrable (fun z => G.w i * v i * ((l*|y z i/v i|^2 + l⁻¹*|f z i|^2)/2)) P :=
    ((((hy.2.1 i).const_mul l).add ((hf.2.1 i).const_mul l⁻¹)).div_const 2).const_mul _
  have h₁ : |∫ z, ∑ i, G.w i * y z i * f z i ∂P| ≤
      ∫ z, ∑ i, G.w i * v i * ((l*|y z i/v i|^2 + l⁻¹*|f z i|^2)/2) ∂P := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (integrable_finsetSum _ fun i _ => hi i) (.of_forall fun z => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have e : G.w i * y z i * f z i = G.w i * v i * ((y z i/v i) * f z i) := by
      have := (hv i).ne'
      field_simp
    rw [e,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hW i),abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hW i)
    have h := mul_nonneg (inv_nonneg.mpr hl.le) (sq_nonneg (l*|y z i/v i| - |f z i|))
    have h' : l⁻¹*(l*|y z i/v i| - |f z i|)^2 =
        l*|y z i/v i|^2 + l⁻¹*|f z i|^2 - 2*(|y z i/v i| * |f z i|) := by
      field_simp
      ring
    linarith
  have h₂ : (∫ z, ∑ i, G.w i * v i * ((l*|y z i/v i|^2 + l⁻¹*|f z i|^2)/2) ∂P) =
      (l*(∑ i, G.w i * v i * ∫ z, |y z i/v i|^2 ∂P) + l⁻¹*(∑ i, G.w i * v i * ∫ z, |f z i|^2 ∂P))/2 := by
    rw [integral_finsetSum _ fun i _ => hi i,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul,integral_div,integral_add ((hy.2.1 i).const_mul l) ((hf.2.1 i).const_mul l⁻¹),
      integral_const_mul,integral_const_mul]
    ring
  rw [abs_mul,abs_of_pos (inv_pos.mpr hM)]
  refine (mul_le_mul_of_nonneg_left (h₁.trans_eq h₂) (inv_pos.mpr hM).le).trans ?_
  have h₃ := mul_le_mul_of_nonneg_left hy.2.2 hl.le
  have h₄ := mul_le_mul_of_nonneg_left hf.2.2 (inv_nonneg.mpr hl.le)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (add_le_add h₃ h₄) (by norm_num))
  ring

/-- The expected mixed term is a polynomial on the segment. Its derivative is the pairing with the gradient. -/
theorem back_segment (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    [IsProbabilityMeasure P] {X Y : Ω → Fin k → ℝ}
    (hX : ∀ i, AEStronglyMeasurable (fun z => X z i) P)
    (hY : ∀ i, AEStronglyMeasurable (fun z => Y z i) P)
    (mX : ∀ (q : ℕ) i, Integrable (fun z => |X z i|^q) P)
    (mY : ∀ (q : ℕ) i, Integrable (fun z => |Y z i|^q) P)
    (hp : ∀ u ∈ Icc (0:ℝ) 1, PolyBounds G a v P M t d S H (fun z i => Y z i + u*(X z i - Y z i))) :
    let J := fun u => M⁻¹ * ∫ z, Polynomial.mixedDot S H a (fun i => Y z i + u*(X z i - Y z i)) ∂P
    ContinuousOn J (Icc 0 1) ∧ ∀ u ∈ Ioo (0:ℝ) 1, ∃ w, HasDerivAt J w u ∧
      ∀ y, BackSize G v P M 2 (fun z i => X z i - Y z i) y → |w| ≤ d*t^(-5/4:ℝ)*ell t * y := by
  intro J
  obtain ⟨f,hf⟩ := backPolyField_mixedDot S H a
  obtain ⟨q,hq⟩ := back_poly_segment f
  let N := q.natDegree+1
  let co (n : ℕ) (z : Ω) : ℝ := (q.coeff n).eval (Sum.elim (X z) (Y z))
  have hmom (i : Fin k ⊕ Fin k) : BackAllMoments P (fun z => Sum.elim (X z) (Y z) i) := by
    cases i with
    | inl i => exact ⟨hX i,fun q => mX q i⟩
    | inr i => exact ⟨hY i,fun q => mY q i⟩
  have hco (n) : Integrable (co n) P := (backAllMoments_poly hmom (q.coeff n)).integrable
  have hval (u z) : Polynomial.mixedDot S H a (fun i => Y z i + u*(X z i - Y z i)) =
      ∑ n ∈ Finset.range N, co n z * u^n := by
    rw [hf,hq,_root_.Polynomial.eval_map,_root_.Polynomial.eval₂_eq_sum_range]
  have hJ : J = fun u => M⁻¹ * ∑ n ∈ Finset.range N, (∫ z, co n z ∂P) * u^n := by
    funext u
    refine congrArg (M⁻¹ * ·) ?_
    simp only [hval]
    rw [integral_finsetSum _ fun n _ => (hco n).mul_const _]
    exact Finset.sum_congr rfl fun n _ => integral_mul_const _ _
  have hd (c : ℕ → ℝ) (u : ℝ) : HasDerivAt (fun u => ∑ n ∈ Finset.range N, c n * u^n)
      (∑ n ∈ Finset.range N, c n * (n*u^(n-1))) u :=
    HasDerivAt.fun_sum fun n _ => (hasDerivAt_pow n u).const_mul _
  have hJd (u) : HasDerivAt J (M⁻¹ * ∑ n ∈ Finset.range N, (∫ z, co n z ∂P) * (n*u^(n-1))) u := by
    rw [hJ]
    exact (hd _ u).const_mul _
  refine ⟨fun u _ => (hJd u).continuousAt.continuousWithinAt,fun u hu => ⟨_,hJd u,fun b hb => ?_⟩⟩
  obtain ⟨y,hy,hy'⟩ := (hp u (Ioo_subset_Icc_self hu)).gradient
  have hpoint (z) : ∑ i, G.w i * y z i * (X z i - Y z i) =
      ∑ n ∈ Finset.range N, co n z * (n*u^(n-1)) := by
    have h₁ := hy z (fun i => X z i - Y z i)
    have h₂ : HasDerivAt (fun s => ∑ n ∈ Finset.range N, co n z * (u+s)^n)
        (∑ n ∈ Finset.range N, co n z * (n*u^(n-1))) 0 := by
      have h := (hd (fun n => co n z) (u+0)).comp_const_add u 0
      simpa only [add_zero] using h
    refine h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun s => ?_))
    beta_reduce
    rw [← hval]
    refine congrArg _ (funext fun i => ?_)
    unfold Polynomial.line
    ring
  have he : M⁻¹ * ∑ n ∈ Finset.range N, (∫ z, co n z ∂P) * (n*u^(n-1)) =
      M⁻¹ * ∫ z, ∑ i, G.w i * y z i * (X z i - Y z i) ∂P := by
    refine congrArg (M⁻¹ * ·) ?_
    simp only [hpoint]
    rw [integral_finsetSum _ fun n _ => (hco n).mul_const _]
    exact Finset.sum_congr rfl fun n _ => (integral_mul_const _ _).symm
  rw [he]
  exact back_pairing hw hv hM hy' hb.moment

/-- Integrals over the localized space, site by site. -/
theorem back_segment_integral (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    [IsProbabilityMeasure P] {h : Fin k × Ω → ℝ} (hi : Integrable h (local' G v P M)) :
    ∫ z, h z ∂local' G v P M = M⁻¹ * ∑ i, G.w i * v i * ∫ x, h (i,x) ∂P := by
  unfold local' at hi ⊢
  rw [integral_prod _ hi,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun i => ENNReal.ofReal_lt_top),integral_count,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (hw i).le (hv i).le) hM.le),smul_eq_mul,
    div_eq_inv_mul]
  ring

theorem back_segment_sites {f : Ω → Fin k → ℝ} {b : ℝ}
    (hf : BackSize G v P M 2 f b) (i : Fin k) : MemLp (fun x => f x i) 2 P := by
  refine (memLp_two_iff_integrable_sq (hf.meas i)).mpr ?_
  simpa only [sq_abs] using hf.moment.2.1 i

/-- One of the two inner products. -/
theorem back_inner (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    [IsProbabilityMeasure P] {f g : Ω → Fin k → ℝ} {b b' : ℝ}
    (hf : BackSize G v P M 2 (fun z i => f z i / v i) b) (hg : BackSize G v P M 2 g b')
    (B : Lp ℝ 2 (local' G v P M) →L[ℝ] Lp ℝ 2 (local' G v P M))
    (hB : ∀ f, B f =ᵐ[local' G v P M] fun z => ∑ j, G.w j * H z.1 j * f (j,z.2)) :
    Integrable (fun z => ∑ i, G.w i * (f z i * Weighted.act G.w H (g z) i)) P ∧
    ⟪backLp G v P M (fun z i => f z i / v i),B (backLp G v P M g)⟫_ℝ =
      M⁻¹ * ∫ z, ∑ i, G.w i * (f z i * Weighted.act G.w H (g z) i) ∂P := by
  have hf' := back_segment_sites hf
  have hg' (i) : MemLp (fun z => Weighted.act G.w H (g z) i) 2 P := by
    unfold Weighted.act
    exact memLp_finsetSum _ fun j _ => (back_segment_sites hg j).const_mul _
  have hs₁ := (back_ae hw hv hM).mp (back_class (f := fun z i => f z i / v i) (back_size hw hv hM hf).1)
  have hs₂ := (back_ae hw hv hM).mp (back_class (f := g) (back_size hw hv hM hg).1)
  have hs₃ := (back_ae hw hv hM).mp (hB (backLp G v P M g))
  have hint (i) : Integrable (fun z => G.w i * (f z i * Weighted.act G.w H (g z) i)) P := by
    have h := ((hf' i).integrable_mul (hg' i)).const_mul (G.w i * v i)
    refine h.congr (.of_forall fun z => ?_)
    have := (hv i).ne'
    simp only [Pi.mul_apply]
    field_simp
  refine ⟨integrable_finsetSum _ fun i _ => hint i,?_⟩
  rw [L2.inner_def,back_segment_integral hw hv hM (L2.integrable_inner _ _),
    integral_finsetSum _ fun i _ => hint i]
  refine congrArg (M⁻¹ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hs₁ i,hs₃ i,ae_all_iff.mpr hs₂] with z h₁ h₂ h₃
  have h₄ : (B (backLp G v P M g) : Fin k × Ω → ℝ) (i,z) = Weighted.act G.w H (g z) i := by
    rw [h₂]
    exact Finset.sum_congr rfl fun j _ => by rw [h₃ j]
  rw [h₄,h₁]
  have := (hv i).ne'
  simp only [RCLike.inner_apply,conj_trivial]
  field_simp

/-- At the endpoint it is the sum of two inner products. -/
theorem back_mixed (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
    [IsProbabilityMeasure P] (hS : S.w = G.w) (hH : ∀ i j, H j i = H i j) {X : Ω → Fin k → ℝ}
    (hX : ∀ i, AEStronglyMeasurable (fun z => X z i) P)
    (hp : PolyBounds G a v P M t d S H X)
    (B : Lp ℝ 2 (local' G v P M) →L[ℝ] Lp ℝ 2 (local' G v P M))
    (hB : ∀ f, B f =ᵐ[local' G v P M] fun z => ∑ j, G.w j * H z.1 j * f (j,z.2)) :
    M⁻¹ * ∫ z, Polynomial.mixedDot S H a (X z) ∂P =
      ⟪backLp G v P M (fun z i => Polynomial.p (Polynomial.dotted S a) (X z) i / v i),
        B (backLp G v P M (fun z => Polynomial.r S (X z)))⟫_ℝ +
      ⟪backLp G v P M (fun z i => Polynomial.dotR S a (X z) i / v i),
        B (backLp G v P M (fun z => Polynomial.p S (X z)))⟫_ℝ := by
  have sp : BackSize G v P M 2 (fun z => Polynomial.p S (X z)) _ :=
    ⟨fun i => back_meas (F := fun y => Polynomial.p S y i) (back_continuous_p _ i) hX,
      (hp.first 2 (by simp)).1⟩
  have sdp : BackSize G v P M 2 (fun z i => Polynomial.p (Polynomial.dotted S a) (X z) i / v i) _ :=
    ⟨fun i => ((back_meas (F := fun y => Polynomial.p (Polynomial.dotted S a) y i)
      (back_continuous_p _ i) hX).aemeasurable.div_const _).aestronglyMeasurable,
      (hp.first 2 (by simp)).2⟩
  have sr : BackSize G v P M 2 (fun z => Polynomial.r S (X z)) _ :=
    ⟨fun i => back_meas (F := fun y => Polynomial.r S y i) (back_continuous_r _ i) hX,
      (hp.second 2 (by simp)).1⟩
  have sdr : BackSize G v P M 2 (fun z i => Polynomial.dotR S a (X z) i / v i) _ :=
    ⟨fun i => ((back_meas (F := fun y => Polynomial.dotR S a y i)
      (back_continuous_dotR _ a i) hX).aemeasurable.div_const _).aestronglyMeasurable,
      (hp.second 2 (by simp)).2⟩
  obtain ⟨i₁,e₁⟩ := back_inner H hw hv hM sdp sr B hB
  obtain ⟨i₂,e₂⟩ := back_inner H hw hv hM sdr sp B hB
  rw [e₁,e₂,← mul_add,← integral_add i₁ i₂]
  refine congrArg (M⁻¹ * ·) (integral_congr_ae (.of_forall fun z => ?_))
  refine (Polynomial.mixed_eq S H hH a (X z)).trans ?_
  rw [hS]
  rfl

end BackMixed

end Ordered.Profile.Built
end
