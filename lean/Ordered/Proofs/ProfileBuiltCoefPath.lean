-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltCoefFunctional
public import Ordered.Proofs.ProfileBuiltCoefGauss
public import Ordered.Proofs.ProfileBuiltCoefModes
public import Ordered.Proofs.ScaleEvolutionResolvent

/-! Both paths of a flow as driven processes. The coupling parameter is a further coordinate of the field, constant along the paths. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Ordered.Profile.Built.Coef
open ScaleEvolution

variable {k : ℕ}

/-- The coupling parameter and the field. -/
abbrev Joint (k : ℕ) := ℝ × (Fin k → ℝ)

/-- The same modes, without diffusion of the parameter. -/
def lifted (M : Modes (Fin k → ℝ) (Fin k)) : Modes (Joint k) (Fin k) where
  b i := (0,M.b i)
  mass := M.mass
  pos := M.pos

theorem fix_test {f : Joint k → ℝ} (hf : Test f) (u : ℝ) : Test (fun x => f (u,x)) := by
  induction hf with
  | const c => exact Test.const c
  | linear l =>
    have he (x : Fin k → ℝ) : l (u,x) = l (u,0) +
        l.comp (ContinuousLinearMap.inr ℝ ℝ (Fin k → ℝ)) x := by
      simp [← map_add]
    rw [show (fun x => l (u,x)) = _ from funext he]
    exact (Test.const _).add (Test.linear _)
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

theorem fix_D {f : Joint k → ℝ} (hf : Test f) (u : ℝ) (v x : Fin k → ℝ) :
    D v (fun x => f (u,x)) x = D (0,v) f (u,x) := by
  have h := ((hf.diff (u,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const u x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))).fderiv
  exact congrArg (fun l : (Fin k → ℝ) →L[ℝ] ℝ => l v) h

/-- A test of the field is an algebraic polynomial, with its gradient. -/
theorem as_poly {f : (Fin k → ℝ) → ℝ} (hf : Test f) : ∃ p : MvPolynomial (Fin k) ℝ,
    ∀ x, f x = p.eval x ∧ ∀ v, D v f x = ∑ i, v i * (p.pderiv i).eval x := by
  induction hf with
  | const c =>
    refine ⟨MvPolynomial.C c,fun x => ⟨by simp,fun v => ?_⟩⟩
    rw [Test.D_const]
    simp
  | linear l =>
    have hx (x : Fin k → ℝ) : l x = ∑ i, l (Pi.single i 1) * x i := by
      have he : x = ∑ i, x i • (Pi.single i (1:ℝ) : Fin k → ℝ) := by
        funext i
        simp [Finset.sum_apply,Pi.single_apply]
      conv_lhs => rw [he,map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
    refine ⟨∑ i, MvPolynomial.C (l (Pi.single i 1)) * MvPolynomial.X i,fun x => ⟨?_,fun v => ?_⟩⟩
    · change l x = _
      rw [hx x]
      simp
    · have hd : D v (fun x => l x) x = l v := by simp [D]
      rw [hd,hx v]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum,map_sum,Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hj
        simp [MvPolynomial.pderiv_X,hj]
      · simp
  | add h k ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    refine ⟨p+q,fun x => ⟨by rw [map_add,← (hp x).1,← (hq x).1],fun v => ?_⟩⟩
    rw [h.D_add k]
    dsimp only
    rw [(hp x).2,(hq x).2,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add,map_add]; ring
  | mul h k ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    refine ⟨p*q,fun x => ⟨by rw [map_mul,← (hp x).1,← (hq x).1],fun v => ?_⟩⟩
    rw [h.D_mul k]
    dsimp only
    rw [(hp x).2,(hq x).2,(hp x).1,(hq x).1,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_eq_mul,map_add,map_mul]
    ring

/-- The second derivative along one vector. -/
theorem as_poly_two {f : (Fin k → ℝ) → ℝ} {p : MvPolynomial (Fin k) ℝ} (hf : Test f)
    (hp : ∀ x, f x = p.eval x ∧ ∀ v, D v f x = ∑ i, v i * (p.pderiv i).eval x)
    (v x : Fin k → ℝ) :
    D v (D v f) x = ∑ i, ∑ j, v i * v j * ((p.pderiv i).pderiv j).eval x := by
  obtain ⟨q,hq⟩ := as_poly (hf.dir v)
  have he : q = ∑ i, MvPolynomial.C (v i) * p.pderiv i := by
    refine MvPolynomial.funext fun y => ?_
    rw [← (hq y).1,(hp y).2,map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [(hq x).2,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz]
  simp only [MvPolynomial.pderiv_C,smul_eq_mul,mul_zero,add_zero,map_mul,MvPolynomial.eval_C]
  ring

theorem joint_norm (u : ℝ) (x : Fin k → ℝ) (n : ℕ) :
    ‖((u,x) : Joint k)‖^n ≤ |u|^n + ∑ i, |x i|^n := by
  have hs : 0 ≤ ∑ i, |x i|^n := Finset.sum_nonneg fun i _ => by positivity
  rcases le_total ‖x‖ |u| with h | h
  · have h₁ : ‖((u,x) : Joint k)‖ ≤ |u| := norm_prod_le_iff.mpr ⟨le_rfl,h⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) h₁ n).trans (le_add_of_nonneg_right hs)
  · have h₁ : ‖((u,x) : Joint k)‖ ≤ ‖x‖ := norm_prod_le_iff.mpr ⟨h,le_rfl⟩
    refine (pow_le_pow_left₀ (norm_nonneg _) h₁ n).trans ?_
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · have hz : ‖x‖ = 0 := by
        rw [Subsingleton.elim x 0]
        exact norm_zero
      rw [hz]
      exact (pow_le_pow_left₀ le_rfl (abs_nonneg u) n).trans (le_add_of_nonneg_right hs)
    · obtain ⟨i,hi⟩ := Finite.exists_max (fun i => |x i|)
      have h₂ : ‖x‖ ≤ |x i| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr hi
      refine (pow_le_pow_left₀ (norm_nonneg _) h₂ n).trans ?_
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      exact Finset.single_le_sum (f := fun i => |x i|^n) (fun i _ => by positivity)
        (Finset.mem_univ i)

/-- The mode coordinates of a force. -/
def modal (M : Modes (Fin k → ℝ) (Fin k)) (w : Fin k → ℝ) (g : Fin k → ℝ) (l : Fin k) : ℝ :=
  ∑ j, (w j * M.b l j) * g j

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem driven_of (M : Modes (Fin k → ℝ) (Fin k)) (w : Fin k → ℝ) (u : ℝ)
    {Z g : ℝ → Ω → Fin k → ℝ} (hZ : ∀ t, Measurable (Z t)) (hg : ∀ t, Measurable (g t))
    (hm : ∀ (n : ℕ) i, ∃ m : ℝ, ∀ t ≥ 1, Integrable (fun x => |Z t x i|^n) P ∧
      ∫ x, |Z t x i|^n ∂P ≤ m)
    (hf : ∀ i, ∃ m : ℝ, ∀ t ≥ 1, Integrable (fun x => |g t x i|^2) P ∧
      ∫ x, |g t x i|^2 ∂P ≤ m)
    (hi : ∀ f : (Fin k → ℝ) → ℝ, Test f → ∀ t ≥ 1, HasDerivWithinAt (fun s => ∫ x, f (Z s x) ∂P)
      (∫ x, ∑ l, ((1/2:ℝ) * (M.amp (t-1) l^4 * D (M.b l) (D (M.b l) f) (Z t x)) -
        M.amp (t-1) l^4 * (modal M w (g t x) l * D (M.b l) f (Z t x))) ∂P) (Ici 1) t) :
    Driven (lifted M) P (fun t x => (u,Z t x)) (fun t x => modal M w (g t x)) where
  meas t _ := (measurable_const.prodMk (hZ t)).aestronglyMeasurable
  measForce t _ l := by
    have : Measurable (fun x => modal M w (g t x) l) := by
      unfold modal
      exact Finset.measurable_fun_sum _ fun j _ =>
        ((measurable_pi_apply j).comp (hg t)).const_mul _
    exact this.aestronglyMeasurable
  moments n := by
    choose m hm using hm n
    refine ⟨|u|^n + ∑ i, m i,fun t ht => ?_⟩
    have hj : Integrable (fun x => |u|^n + ∑ i, |Z t x i|^n) P :=
      (integrable_const _).add (integrable_finsetSum _ fun i _ => (hm i t ht).1)
    have hn : Integrable (fun x => ‖((u,Z t x) : Joint k)‖^n) P := by
      refine hj.mono' (((measurable_const.prodMk (hZ t)).norm.pow_const n).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact joint_norm u _ n
    refine ⟨hn,(integral_mono hn hj fun x => joint_norm u _ n).trans ?_⟩
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => (hm i t ht).1),
      integral_finsetSum _ fun i _ => (hm i t ht).1]
    simp only [integral_const,probReal_univ,one_smul]
    exact add_le_add_right (Finset.sum_le_sum fun i _ => (hm i t ht).2) _
  forces := by
    choose m hm using hf
    refine ⟨∑ l, (∑ j, (w j * M.b l j)^2) * ∑ j, |m j|,fun t ht l => ?_⟩
    have hj : Integrable (fun x => (∑ j, (w j * M.b l j)^2) * ∑ j, |g t x j|^2) P :=
      (integrable_finsetSum _ fun j _ => (hm j t ht).1).const_mul _
    have hle (x : Ω) : (modal M w (g t x) l)^2 ≤
        (∑ j, (w j * M.b l j)^2) * ∑ j, |g t x j|^2 := by
      simp only [sq_abs]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hs : Measurable (fun x => (modal M w (g t x) l)^2) := by
      unfold modal
      exact (Finset.measurable_fun_sum _ fun j _ =>
        ((measurable_pi_apply j).comp (hg t)).const_mul _).pow_const 2
    have hn : Integrable (fun x => (modal M w (g t x) l)^2) P := by
      refine hj.mono' hs.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle x
    refine ⟨hn,(integral_mono hn hj hle).trans ?_⟩
    rw [integral_const_mul,integral_finsetSum _ fun j _ => (hm j t ht).1]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      (hm j t ht).2.trans (le_abs_self _)) (Finset.sum_nonneg fun j _ => sq_nonneg _)) ?_
    exact Finset.single_le_sum (f := fun l => (∑ j, (w j * M.b l j)^2) * ∑ j, |m j|)
      (fun l _ => mul_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)
        (Finset.sum_nonneg fun j _ => abs_nonneg _)) (Finset.mem_univ l)
  ito f hf t ht := by
    refine (hi _ (fix_test hf u) t ht).congr_deriv ?_
    refine integral_congr_ae (Eventually.of_forall fun x => Finset.sum_congr rfl fun l _ => ?_)
    have h₁ : D (M.b l) (fun x => f (u,x)) = fun x => D (0,M.b l) f (u,x) :=
      funext fun x => fix_D hf u _ x
    rw [h₁,fix_D (hf.dir _)]
    rfl

section Instances
variable {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}
  {A₀ : ℝ} {h : Thermal.MarkovHeatSemigroup G.w L T A₀} {κ β : Fin k → ℝ}

theorem square_eq {M : Modes (Fin k → ℝ) (Fin k)} (ho : M.Orthonormal G.w)
    (hK : ∀ s ≥ 0, M.kernel s = Thermal.freeResolvent T (1+s)) {t : ℝ} (ht : 1 ≤ t)
    (i j : Fin k) : square G T t i j = ∑ l, M.amp (t-1) l^4 * (M.b l i * M.b l j) := by
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  have he := hK (t-1) hs
  rw [show 1+(t-1) = t by ring] at he
  have hc := Modes.kernel_comp ho (t-1) (t-1) i j
  rw [he] at hc
  refine Eq.trans ?_ (hc.trans (Finset.sum_congr rfl fun l _ => ?_))
  · exact Finset.sum_congr rfl fun l _ => by ring
  · have hr : M.r (t-1) l = M.amp (t-1) l^2 := (Real.sq_sqrt (M.r_pos hs l).le).symm
    rw [hr]
    ring

theorem driven_X (F : Flow G h κ β Ω P) {M : Modes (Fin k → ℝ) (Fin k)}
    (ho : M.Orthonormal G.w) (hK : ∀ s ≥ 0, M.kernel s = Thermal.freeResolvent T (1+s)) (u : ℝ) :
    Driven (lifted M) P (fun t x => (u,F.X t x)) (fun t x => modal M G.w (F.g t x)) := by
  refine driven_of M G.w u (fun t => F.joint.1.comp measurable_prodMk_left)
    (fun t => F.joint.2.2.comp measurable_prodMk_left) (fun n i => ?_) (fun i => ?_)
    (fun f hf t ht => ?_)
  · obtain ⟨m,hm⟩ := F.moments n i
    exact ⟨m,fun t ht => ⟨(hm t ht).1.1,(hm t ht).2.1⟩⟩
  · obtain ⟨m,hm⟩ := F.moments 2 i
    exact ⟨m,fun t ht => ⟨(hm t ht).1.2.2,(hm t ht).2.2.2⟩⟩
  · obtain ⟨p,hp⟩ := as_poly hf
    have hd := F.ito p t ht
    have he : (fun s => ∫ x, p.eval (F.X s x) ∂P) = fun s => ∫ x, f (F.X s x) ∂P := by
      funext s
      exact integral_congr_ae (Eventually.of_forall fun x => ((hp _).1).symm)
    rw [he] at hd
    refine hd.congr_deriv (integral_congr_ae (Eventually.of_forall fun x => ?_))
    dsimp only
    rw [Finset.sum_sub_distrib]
    congr 1
    · simp only [as_poly_two hf hp,square_eq ho hK ht,Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
      symm
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
      exact Finset.sum_congr rfl fun l _ => by ring
    · simp only [(hp _).2,square_eq ho hK ht,modal,Finset.mul_sum,Finset.sum_mul]
      symm
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
      exact Finset.sum_congr rfl fun l _ => by ring

theorem driven_Y (F : Flow G h κ β Ω P) {M : Modes (Fin k → ℝ) (Fin k)}
    (hC : ∀ i j, G.C i j = Thermal.freeResolvent T 1 i j)
    (hK : ∀ s ≥ 0, M.kernel s = Thermal.freeResolvent T (1+s)) (u : ℝ) :
    Driven (lifted M) P (fun t x => (u,F.Y t x)) (fun _ _ => modal M G.w 0) := by
  have hY (t : ℝ) : Measurable (F.Y t) := F.joint.2.1.comp measurable_prodMk_left
  have hG : GaussPath M P F.Y := by
    refine ⟨fun t _ => hY t,fun t ht b => ?_⟩
    have h₀ : M.kernel 0 = G.C := by
      rw [hK 0 le_rfl,add_zero]
      funext i j
      exact (hC i j).symm
    rw [h₀,hK (t-1) (sub_nonneg.mpr ht),show 1+(t-1) = t by ring]
    exact F.gaussian t ht b
  refine driven_of M G.w u (Z := F.Y) (g := fun _ _ => 0) hY (fun t => measurable_const)
    (fun n i => ?_) (fun i => ⟨0,fun t ht => by simp⟩) (fun f hf t ht => ?_)
  · obtain ⟨m,hm⟩ := F.moments n i
    exact ⟨m,fun t ht => ⟨(hm t ht).1.2.1,(hm t ht).2.2.1⟩⟩
  · refine (hG.heat hf ht).congr_deriv (integral_congr_ae (Eventually.of_forall fun x =>
      Finset.sum_congr rfl fun l _ => ?_))
    simp [modal]

end Instances
end Ordered.Profile.Built.Coef
end
