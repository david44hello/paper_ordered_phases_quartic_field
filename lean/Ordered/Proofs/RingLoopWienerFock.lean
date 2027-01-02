-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWienerSeries
public import Ordered.Proofs.MeridianDensityFree

/-! Section 22. Exponential vectors in the symmetric Fock space. Their
inner products are exponentials, they are total over a dense set of
directions, and second quantization acts on them through the direction. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.RingLoop.Wiener
open MeridianDensity

theorem hasSum_complex {A : Type} {m : ℕ} (f : Fin m → A → ℂ) (g : Fin m → ℂ)
    (h : ∀ i, HasSum (f i) (g i)) :
    HasSum (fun w : Fin m → A => ∏ i, f i (w i)) (∏ i, g i) := by
  induction m with
  | zero => simp [Finset.univ_eq_empty]
  | succ m ih =>
    have ht := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => A)).hasSum_iff,Fin.prod_univ_succ g]
    have hm := (h 0).mul ht
      (summable_mul_of_summable_norm (h 0).summable.norm ht.summable.norm)
    convert hm using 1
    funext p
    simp only [Function.comp_apply,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,
      Fin.cons_succ]

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (e : OrthonormalBasis ι ℂ E) {m : ℕ}

def coordL (p : Modes ι) : First E →ₗ[ℂ] ℂ where
  toFun v := MeridianDensity.coord e v p
  map_add' u v := by simp [MeridianDensity.coord]
  map_smul' c v := by simp [MeridianDensity.coord]

theorem coord_ext {u v : First E}
    (h : ∀ p, MeridianDensity.coord e u p = MeridianDensity.coord e v p) : u = v := by
  apply lp.ext
  funext k
  apply e.repr.injective
  ext i
  exact h (k,i)

theorem coord_inner (u v : First E) :
    HasSum (fun p : Modes ι => conj (MeridianDensity.coord e u p) * MeridianDensity.coord e v p)
      ⟪u,v⟫_ℂ := by
  let f := fun p : Modes ι => conj (MeridianDensity.coord e u p) * MeridianDensity.coord e v p
  have hs : Summable f := by
    refine Summable.of_norm_bounded ((sum_coord e u).summable.add (sum_coord e v).summable)
      fun p => ?_
    rw [norm_mul,Complex.norm_conj]
    nlinarith [sq_nonneg (‖MeridianDensity.coord e u p‖ - ‖MeridianDensity.coord e v p‖),
      sq_nonneg (‖MeridianDensity.coord e u p‖ + ‖MeridianDensity.coord e v p‖)]
  have hf (k : ℤ) : HasSum (fun i => f (k,i)) ⟪u k,v k⟫_ℂ := by
    rw [← e.repr.inner_map_map (u k) (v k),PiLp.inner_apply]
    simp_rw [RCLike.inner_apply']
    exact hasSum_fintype _
  exact (hs.hasSum.prod_fiberwise hf).unique (lp.hasSum_inner u v) ▸ hs.hasSum

/-- The tensor power of one direction. -/
def power (m : ℕ) (v : First E) : Chaos ι m :=
  ⟨MeridianDensity.pure e (fun _ => v),fun w σ => by
    rw [pure_apply,pure_apply]
    exact Equiv.prod_comp σ (fun i => MeridianDensity.coord e v (w i))⟩

theorem power_apply (v : First E) (w : Word ι m) :
    (power e m v).val w = ∏ i, MeridianDensity.coord e v (w i) := rfl

theorem power_inner (u v : First E) : ⟪power e m u,power e m v⟫_ℂ = ⟪u,v⟫_ℂ^m := by
  have h := hasSum_complex (fun (_ : Fin m) p =>
    conj (MeridianDensity.coord e u p) * MeridianDensity.coord e v p) (fun _ => ⟪u,v⟫_ℂ)
    (fun _ => coord_inner e u v)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  refine HasSum.unique (lp.hasSum_inner (power e m u).val (power e m v).val) ?_
  convert h using 1
  funext w
  rw [RCLike.inner_apply',power_apply,power_apply,map_prod,Finset.prod_mul_distrib]

omit [Fintype ι] in
theorem chaos_left (c : ℂ) (x y : Chaos ι m) : ⟪c • x,y⟫_ℂ = conj c * ⟪x,y⟫_ℂ :=
  inner_smul_left x y c

omit [Fintype ι] in
theorem chaos_right (c : ℂ) (x y : Chaos ι m) : ⟪x,c • y⟫_ℂ = c * ⟪x,y⟫_ℂ :=
  inner_smul_right x y c

omit [Fintype ι] in
theorem chaos_sum {A : Type} (s : Finset A) (x : A → Chaos ι m) (y : Chaos ι m) :
    ⟪∑ i ∈ s, x i,y⟫_ℂ = ∑ i ∈ s, ⟪x i,y⟫_ℂ := sum_inner s x y

def root (m : ℕ) : ℝ := √(Nat.factorial m : ℝ)

theorem root_pos (m : ℕ) : 0 < root m :=
  Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos m)

theorem root_sq (m : ℕ) : root m ^ 2 = Nat.factorial m := Real.sq_sqrt (by positivity)

theorem root_ne (m : ℕ) : (root m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (root_pos m).ne'

theorem norm_power (v : First E) : ‖power e m v‖ = ‖v‖^m := by
  change ‖MeridianDensity.pure e (fun _ => v)‖ = _
  rw [MeridianDensity.norm_pure,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem scaled_norm (v : First E) (m : ℕ) :
    ‖((root m : ℂ))⁻¹ • power e m v‖ = ‖v‖^m / root m := by
  rw [norm_smul,norm_power,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (root_pos m)]
  ring

theorem scaled_sq (a : ℝ) (m : ℕ) : (a^m / root m)^2 = (a^2)^m / Nat.factorial m := by
  rw [div_pow,root_sq,← pow_mul,← pow_mul,mul_comm]

/-- The exponential vector, normalized to norm exp(|v|²/2). -/
def expo (v : First E) : Fock ι :=
  ⟨fun m => ((root m : ℂ))⁻¹ • power e m v,by
    rw [memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat,scaled_norm,scaled_sq]
    exact Real.summable_pow_div_factorial _⟩

theorem expo_at (v : First E) (w : Word ι m) :
    (expo e v m).val w = (root m : ℂ)⁻¹ * ∏ i, MeridianDensity.coord e v (w i) := rfl

theorem expo_norm (v : First E) (m : ℕ) : ‖expo e v m‖ = ‖v‖^m / root m := scaled_norm e v m

theorem expo_summable (v : First E) : Summable (fun m => ‖expo e v m‖) := by
  have h₁ := Real.summable_pow_div_factorial ((2*‖v‖)^2)
  have h₂ := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (h₁.add h₂)
  rw [expo_norm,← scaled_sq]
  have he : ‖v‖^m / root m = ((2*‖v‖)^m / root m) * (1/2)^m := by
    rw [mul_pow,one_div,inv_pow]
    field_simp
  have hf : ((1:ℝ)/4)^m = ((1/2)^m)^2 := by rw [← pow_mul,mul_comm m 2,pow_mul]; norm_num
  rw [he,hf]
  nlinarith [sq_nonneg ((2*‖v‖)^m / root m - (1/2)^m),sq_nonneg ((2*‖v‖)^m / root m + (1/2)^m)]

theorem expo_inner (u v : First E) : ⟪expo e u,expo e v⟫_ℂ = Complex.exp ⟪u,v⟫_ℂ := by
  rw [lp.inner_eq_tsum,← exp_series]
  refine tsum_congr fun m => ?_
  change ⟪((root m : ℂ))⁻¹ • power e m u,((root m : ℂ))⁻¹ • power e m v⟫_ℂ = _
  rw [chaos_left,chaos_right,power_inner,map_inv₀,Complex.conj_ofReal,← mul_assoc,
    ← mul_inv,← sq,← Complex.ofReal_pow,root_sq]
  push_cast
  ring

theorem expo_continuous : Continuous (expo e) := by
  rw [continuous_iff_continuousAt]
  intro v
  have hi (a b : First E) : (⟪expo e a,expo e b⟫_ℂ).re = (Complex.exp ⟪a,b⟫_ℂ).re := by
    rw [expo_inner]
  have hn (a : First E) : ‖expo e a‖^2 = (Complex.exp ⟪a,a⟫_ℂ).re := by
    rw [← hi]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (expo e a)).symm
  have he (u : First E) : ‖expo e u - expo e v‖^2 =
      (Complex.exp ⟪u,u⟫_ℂ).re - 2 * (Complex.exp ⟪u,v⟫_ℂ).re + (Complex.exp ⟪v,v⟫_ℂ).re := by
    rw [norm_sub_sq (𝕜 := ℂ),hn,hn,← hi u v]
    rfl
  have hc : Continuous (fun u : First E => ‖expo e u - expo e v‖^2) := by
    simp_rw [he]
    fun_prop
  have ht := (hc.tendsto v).sqrt
  simp only [sub_self,norm_zero,Real.sqrt_sq (norm_nonneg _),zero_pow (two_ne_zero),
    Real.sqrt_zero] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr ht

theorem expo_scale (t : ℂ) (v : First E) (m : ℕ) : expo e (t • v) m = t^m • expo e v m := by
  apply Subtype.ext
  apply lp.ext
  funext w
  change (expo e (t • v) m).val w = t^m * (expo e v m).val w
  have h (p : Modes ι) : MeridianDensity.coord e (t • v) p = t * MeridianDensity.coord e v p :=
    (coordL e p).map_smul t v
  rw [expo_at,expo_at]
  simp_rw [h]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

theorem expo_zero : expo e (0 : First E) = MeridianDensity.vacuum ι := by
  classical
  apply MeridianDensity.Symbol.ext
  intro m w
  rw [expo_at]
  cases m with
  | zero =>
    have hw : w = fun i : Fin 0 => (Fin.elim0 i : Modes ι) := funext fun i => Fin.elim0 i
    subst hw
    rw [MeridianDensity.vacuum,lp.single_apply_self]
    change _ = (lp.single 2 _ (1:ℂ) : Power ι 0) _
    rw [lp.single_apply_self]
    simp [root]
  | succ m =>
    rw [MeridianDensity.vacuum,lp.single_apply_ne _ _ _ (Nat.succ_ne_zero _)]
    rw [Fin.prod_univ_succ,show MeridianDensity.coord e (0 : First E) (w 0) = 0 from
      (coordL e (w 0)).map_zero,zero_mul,mul_zero]
    rfl

/-- Second quantization multiplies the direction. -/
theorem second_expo (D : MeridianDensity.Symbol ι) {v v' : First E}
    (h : ∀ p, MeridianDensity.coord e v' p = D.value p * MeridianDensity.coord e v p) :
    D.second (expo e v) = expo e v' := by
  apply MeridianDensity.Symbol.ext
  intro m w
  rw [MeridianDensity.Symbol.second_apply,expo_at,expo_at]
  simp_rw [h]
  rw [Finset.prod_mul_distrib,MeridianDensity.Symbol.multiplier]
  ring

def mixture (v : Fin m → First E) (ε : Fin m → Fin 2) : First E :=
  ∑ j, ((ε j).val : ℂ) • v j

/-- A Wick product as a combination of powers of single directions. -/
theorem wick_polar (v : Fin m → First E) :
    wick e v = (root m : ℂ)⁻¹ • ∑ ε : Fin m → Fin 2, sign ε • power e m (mixture v ε) := by
  rw [wick]
  change (root m : ℂ)⁻¹ • _ = _
  congr 1
  apply Subtype.ext
  apply lp.ext
  funext w
  change orbitSum e v w = _
  rw [orbit_apply]
  have hs : ((∑ ε : Fin m → Fin 2, sign ε • power e m (mixture v ε) : Chaos ι m).val) w =
      ∑ ε : Fin m → Fin 2, sign ε * (power e m (mixture v ε)).val w := by
    rw [Submodule.coe_sum]
    exact map_sum (lp.evalCLM ℂ (fun _ : Word ι m => ℂ) 2 w) _ _
  rw [hs]
  have hc (ε : Fin m → Fin 2) (p : Modes ι) : MeridianDensity.coord e (mixture v ε) p =
      ∑ j, ((ε j).val : ℂ) * MeridianDensity.coord e (v j) p := by
    change coordL e p (∑ j, ((ε j).val : ℂ) • v j) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (coordL e p).map_smul _ _
  simp_rw [power_apply,hc]
  exact (polarize (fun j i => MeridianDensity.coord e (v j) (w i))).symm

theorem power_orthogonal (x : Fock ι) (v : First E)
    (h : ∀ j, ⟪expo e ((node j : ℂ) • v),x⟫_ℂ = 0) (m : ℕ) : ⟪power e m v,x m⟫_ℂ = 0 := by
  have hs : Summable (fun m => ‖(⟪expo e v m,x m⟫_ℂ : ℂ)‖) :=
    (lp.summable_inner (𝕜 := ℂ) (expo e v) x).norm
  have hz : (⟪expo e v m,x m⟫_ℂ : ℂ) = 0 := by
    refine coefficients_zero hs (fun j => ?_) m
    rw [← h j,lp.inner_eq_tsum]
    refine tsum_congr fun k => ?_
    rw [expo_scale,chaos_left,map_pow,Complex.conj_ofReal]
    exact mul_comm _ _
  have he : expo e v m = (root m : ℂ)⁻¹ • power e m v := rfl
  rw [he,chaos_left] at hz
  exact (mul_eq_zero.mp hz).resolve_left ((map_ne_zero _).mpr (inv_ne_zero (root_ne m)))

/-- Exponential vectors over a dense subspace of directions are total. -/
theorem expo_total (S : Submodule ℂ (First E)) (hS : Dense (S : Set (First E))) (x : Fock ι)
    (h : ∀ v ∈ S, ⟪expo e v,x⟫_ℂ = 0) : x = 0 := by
  have hp (v : First E) (hv : v ∈ S) (m : ℕ) : ⟪power e m v,x m⟫_ℂ = 0 :=
    power_orthogonal e x v (fun j => h _ (S.smul_mem _ hv)) m
  apply lp.ext
  funext m
  change x m = 0
  apply wick_separates e
  let s := Set.pi (univ : Set (Fin m)) (fun _ => (S : Set (First E)))
  have hd : Dense s := dense_pi _ fun _ _ => hS
  have hc : IsClosed {u : Fin m → First E | ⟪wick e u,x m⟫_ℂ = 0} :=
    isClosed_eq ((continuous_wick e m).inner continuous_const) continuous_const
  refine fun u => closure_minimal (show s ⊆ _ from fun w hw => ?_) hc (hd u)
  change ⟪wick e w,x m⟫_ℂ = 0
  rw [wick_polar,chaos_left,chaos_sum,Finset.sum_eq_zero,mul_zero]
  intro ε _
  rw [chaos_left,hp (mixture w ε) (S.sum_mem fun j _ => S.smul_mem _ (hw j (mem_univ j))) m,
    mul_zero]

end Ordered.RingLoop.Wiener
end
