-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWienerMehler
public import Ordered.Proofs.FreeIntervalsCanonical

/-! Section 22. The named chaos facts for any orthonormal basis of the
first chaos which is adapted to the frequencies, to the rotations and
to the real structure of the slice. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.RingLoop.Wiener
open ProbabilityTheory MeridianDensity MeridianDensity.Rings MeridianApprox
  MeridianApprox.FreeIntervals
open OU (State μ Rate decay)

/-- Substitution by a measure-preserving linear map of the coordinates. -/
theorem coherent_pull {g : State → State} (hg : MeasurePreserving g μ μ) {f k : Coef}
    (h : ∀ s, form f (g s) = form k s) (s : State) : coherent f (g s) = coherent k s := by
  let c := Complex.exp ((square k - square f) / 2)
  have he (s : State) : coherent f (g s) = c * coherent k s := by
    rw [coherent,coherent,h,← Complex.exp_add]
    congr 1
    ring
  have hi := integral_map hg.measurable.aemeasurable
    (coherent_measurable f).aestronglyMeasurable (μ := μ)
  rw [hg.map_eq,coherent_integral] at hi
  simp_rw [he] at hi
  rw [integral_const_mul,coherent_integral,mul_one] at hi
  rw [he,← hi,one_mul]

/-- Composition with a measure-preserving map as an operator. -/
def compose {g : State → State} (hg : MeasurePreserving g μ μ) :
    SlabTransfer.H μ →L[ℂ] SlabTransfer.H μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ g hg).toContinuousLinearMap

theorem compose_ae {g : State → State} (hg : MeasurePreserving g μ μ) (x : SlabTransfer.H μ) :
    ⇑(compose hg x) =ᵐ[μ] ⇑x ∘ g := Lp.coeFn_compMeasurePreserving x hg

theorem compose_coherent {g : State → State} (hg : MeasurePreserving g μ μ) {f k : Coef}
    (h : ∀ s, form f (g s) = form k s) : compose hg (coherentLp f) = coherentLp k := by
  apply Lp.ext
  refine (compose_ae hg _).trans ?_
  refine (hg.quasiMeasurePreserving.ae_eq_comp (coherent_ae f)).trans ?_
  exact EventuallyEq.trans (ae_of_all _ fun s => coherent_pull hg h s) (coherent_ae k).symm

theorem operator_ext {S T : SlabTransfer.H μ →L[ℂ] SlabTransfer.H μ}
    (h : ∀ f, S (coherentLp f) = T (coherentLp f)) : S = T := by
  refine ContinuousLinearMap.ext_on (s := range coherentLp) ?_ ?_
  · rw [← Finsupp.range_linearCombination]
    exact combination_dense coherent_total
  · rintro _ ⟨f,rfl⟩
    exact h f

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {e : OrthonormalBasis (Index E) ℂ E} {u : HilbertBasis ℕ ℂ (First E)}
  {J : Space E ≃ₗᵢ[ℂ] SlabTransfer.H μ}

theorem push_coord (D : MeridianDensity.Symbol (Index E)) (T : ℕ → Coef)
    (hT : ∀ i p, MeridianDensity.coord e (dir u (T i)) p =
      D.value p * MeridianDensity.coord e (u i) p) (f : Coef) (p : MeridianDensity.Modes (Index E)) :
    MeridianDensity.coord e (dir u (push T f)) p =
      D.value p * MeridianDensity.coord e (dir u f) p := by
  change coordL e p (dir u (push T f)) = D.value p * coordL e p (dir u f)
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add,hf,hg,mul_add]
  | single i c =>
    have hs : Finsupp.single i c = c • (Finsupp.single i (1:ℂ)) := by simp
    rw [push_single,hs,map_smul,map_smul,map_smul,map_smul,dir_single]
    have ht : coordL e p (dir u (T i)) = D.value p * coordL e p (u i) := hT i p
    rw [ht,smul_eq_mul,smul_eq_mul]
    ring

/-- Second quantization on the normalized exponentials. -/
theorem transport_coherent (h : Chaotic e u J) (D : MeridianDensity.Symbol (Index E))
    (T : ℕ → Coef) (hT : ∀ i p, MeridianDensity.coord e (dir u (T i)) p =
      D.value p * MeridianDensity.coord e (u i) p) (f : Coef) :
    transport J D.second (coherentLp f) = coherentLp (push T f) := by
  rw [transport_apply,← h,J.symm_apply_apply,second_expo e D (push_coord D T hT f),h]

/-- Every vector of the first chaos is a field. -/
theorem first_field (x : SlabTransfer.H μ) (hx : ∀ m, m ≠ 1 → J.symm x m = 0) :
    ∃ v : First E, OU.field e J v = x := by
  let y : Word (Index E) 1 → ℂ := (J.symm x 1).val
  have hy : Summable (fun p : MeridianDensity.Modes (Index E) => ‖y (fun _ => p)‖^2) := by
    have hs := (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mp
      (lp.memℓp (J.symm x 1).val)
    simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat] at hs
    exact hs.comp_injective (Packet.letters (Index E)).injective
  let q := fun k : ℤ => e.repr.symm (WithLp.toLp 2 fun i => y (fun _ => (k,i)))
  have hq : Memℓp q 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat]
    have hp := ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hy).2
    refine hp.congr fun k => ?_
    rw [tsum_fintype,e.repr.symm.norm_map,EuclideanSpace.norm_sq_eq]
  let v : First E := ⟨q,hq⟩
  have hv (p : MeridianDensity.Modes (Index E)) :
      MeridianDensity.coord e v p = y (fun _ => p) := by
    change e.repr (e.repr.symm (WithLp.toLp 2 fun i => y (fun _ => (p.1,i)))) p.2 = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  refine ⟨v,J.symm.injective ?_⟩
  change J.symm (J (OU.particle e v)) = _
  rw [J.symm_apply_apply]
  apply MeridianDensity.Symbol.ext
  intro m w
  by_cases hm : m = 1
  · subst hm
    rw [OU.particle_at,hv]
    exact congrArg y (funext fun i => by rw [Fin.eq_zero i])
  · rw [OU.particle_off e v m hm,hx m hm]

theorem first_span (h : Chaotic e u J) (R : Rate) : OU.FirstSpan R J := by
  intro x hx
  obtain ⟨v,rfl⟩ := first_field (e := e) x hx
  have hs := (Complex.reCLM.compLpL 2 μ).hasSum (field_sum e u J v)
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hs
    (Eventually.of_forall fun I => Submodule.sum_mem _ fun i _ => ?_)
  have he : Complex.reCLM.compLpL 2 μ (u.repr v i • OU.field e J (u i)) =
      (u.repr v i).re • OU.z R i := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL (u.repr v i • OU.field e J (u i)),
      Lp.coeFn_smul (u.repr v i) (OU.field e J (u i)),field_unit h i,
      Lp.coeFn_smul (u.repr v i).re (OU.z R i),OU.z_ae R i] with s h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,h₄,Pi.smul_apply,Pi.smul_apply,h₃,h₅]
    change (u.repr v i * (s i : ℂ)).re = (u.repr v i).re * s i
    exact Complex.re_mul_ofReal _ _
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨i,rfl⟩))

theorem field_real (h : Chaotic e u J) (v : First E) (hv : ∀ i, (u.repr v i).im = 0) :
    ∀ᵐ s ∂μ, (OU.field e J v s).im = 0 := by
  have hs := (Complex.imCLM.compLpL 2 μ).hasSum (field_sum e u J v)
  have he (i : ℕ) : Complex.imCLM.compLpL 2 μ (u.repr v i • OU.field e J (u i)) = 0 := by
    apply Lp.ext
    filter_upwards [Complex.imCLM.coeFn_compLpL (u.repr v i • OU.field e J (u i)),
      Lp.coeFn_smul (u.repr v i) (OU.field e J (u i)),field_unit h i,
      Lp.coeFn_zero ℝ 2 μ] with s h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₄,Pi.smul_apply,h₃]
    change (u.repr v i * (s i : ℂ)).im = 0
    rw [Complex.im_mul_ofReal,hv,zero_mul]
  have hz : Complex.imCLM.compLpL 2 μ (OU.field e J v) = 0 := by
    refine hs.unique ?_
    have hf : (fun i => Complex.imCLM.compLpL 2 μ (u.repr v i • OU.field e J (u i))) =
        fun _ => 0 := funext he
    exact hf ▸ hasSum_zero
  filter_upwards [Complex.imCLM.coeFn_compLpL (OU.field e J v),Lp.coeFn_zero ℝ 2 μ] with s h₁ h₂
  rw [hz,h₂] at h₁
  exact h₁.symm

section
variable [NeZero (Module.finrank ℂ E)] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem field_mirror (h : Chaotic e u J) (hr : MeasurePreserving (OU.reflect E) μ μ)
    (v w : First E) (hv : ∀ i, u.repr w i = OU.flipSign E i * u.repr v i) :
    ⇑(OU.field e J v) ∘ OU.reflect E =ᵐ[μ] OU.field e J w := by
  refine (compose_ae hr _).symm.trans ?_
  suffices hh : compose hr (OU.field e J v) = OU.field e J w by rw [hh]
  have hs := (compose hr).hasSum (field_sum e u J v)
  refine hs.unique ?_
  have he : (fun i => compose hr (u.repr v i • OU.field e J (u i))) =
      fun i => u.repr w i • OU.field e J (u i) := by
    funext i
    apply Lp.ext
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (u.repr v i) (compose hr (OU.field e J (u i))),
      Lp.coeFn_smul (u.repr w i) (OU.field e J (u i)),compose_ae hr (OU.field e J (u i)),
      hr.quasiMeasurePreserving.ae_eq_comp (field_unit h i),field_unit h i] with s h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,Pi.smul_apply,Pi.smul_apply,h₃,h₄,h₅,hv]
    simp only [Function.comp_apply,OU.reflect,smul_eq_mul]
    push_cast
    ring
  rw [he]
  exact field_sum e u J w

/-- An adapted orthonormal basis of the first chaos. -/
structure Axes (P : Rings E) (e : OrthonormalBasis (Index E) ℂ E) where
  u : HilbertBasis ℕ ℂ (First E)
  spectral : ∀ i p, MeridianDensity.coord e (u i) p ≠ 0 →
    P.omega p.1 p.2 = P.omega (OU.channels E i).1 (OU.channels E i).2
  rotate : ∀ (r : ℝ) i p, wave p.1 r * MeridianDensity.coord e (u i) p =
    (Real.cos (OU.angle E r i) : ℂ) * MeridianDensity.coord e (u i) p -
      (Real.sin (OU.angle E r i) : ℂ) * MeridianDensity.coord e (u (OU.mate E i)) p
  real : ∀ v, OU.RealComponent P e v → ∀ i, (u.repr v i).im = 0
  mirror : ∀ v w : First E, (∀ k, v (-k) = w k) → ∀ i,
    u.repr w i = OU.flipSign E i * u.repr v i

namespace Axes
variable {P : Rings E} (A : Axes P e)

theorem mehler (h : Chaotic e A.u J) : OU.MehlerFormula P (OU.enumeration E) J := by
  intro d hd g
  let R := (OU.enumeration E).frequencies P
  refine average_unique R hd (untwisted P J hd) (fun f => ?_) g
  have ht : untwisted P J hd (coherentLp f) = coherentLp (push (scaling (decay R d)) f) := by
    refine transport_coherent h (P.free hd.le) (scaling (decay R d)) (fun i p => ?_) f
    have hs : dir A.u (scaling (decay R d) i) = (decay R d i : ℂ) • A.u i := by
      rw [dir,scaling,Finsupp.linearCombination_single]
    have hc : MeridianDensity.coord e ((decay R d i : ℂ) • A.u i) p =
        decay R d i * MeridianDensity.coord e (A.u i) p := (coordL e p).map_smul _ _
    rw [hs,hc,P.free_value]
    by_cases hz : MeridianDensity.coord e (A.u i) p = 0
    · rw [hz,mul_zero,mul_zero]
    · rw [A.spectral i p hz]
      rfl
  rw [ht]
  exact (average_coherent R hd f).trans (coherent_ae _).symm

def turn (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NeZero (Module.finrank ℂ E)] (r : ℝ) (i : ℕ) : Coef :=
  Finsupp.single i (Real.cos (OU.angle E r i) : ℂ) -
    Finsupp.single (OU.mate E i) (Real.sin (OU.angle E r i) : ℂ)

omit [FiniteDimensional ℂ E] in
theorem form_turn (r : ℝ) (f : Coef) (s : State) :
    form f (OU.rotate E r s) = form (push (turn E r) f) s := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,hf,hg]
  | single i c =>
    rw [form_single,push_single,map_smul,turn,map_sub,Pi.smul_apply,Pi.sub_apply,
      form_single,form_single]
    simp only [OU.rotate,OU.rotateCoord,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,OU.eval]
    push_cast
    ring

theorem rotation (h : Chaotic e A.u J) (r : ℝ) (v : SlabTransfer.H μ) :
    ⇑(rotateOp J r v) =ᵐ[μ] v ∘ OU.rotate E r := by
  have hr := OU.rotate_preserves ((OU.enumeration E).frequencies P) E r
  suffices hh : rotateOp J r = compose hr by
    rw [hh]
    exact compose_ae hr v
  refine operator_ext fun f => ?_
  rw [compose_coherent hr (form_turn r f)]
  refine transport_coherent h (MeridianDensity.rotation (Index E) r) (turn E r) (fun i p => ?_) f
  change coordL e p (dir A.u (turn E r i)) = wave p.1 r * _
  rw [A.rotate,turn,map_sub,map_sub,dir,Finsupp.linearCombination_single,
    Finsupp.linearCombination_single,map_smul,map_smul]
  rfl

/-- All named chaos facts, for the isometry of the adapted basis. -/
theorem exists_transform : ∃ T : OU.Transform P e, Chaotic e A.u T.J := by
  obtain ⟨J,h⟩ := exists_isometry e A.u
  exact ⟨{ J := J
           vacuum := h.vacuum
           mehler := A.mehler h
           first := first_span h _
           real := fun v hv => field_real h v (A.real v hv)
           mirror := fun v w hv => field_mirror h
             (OU.reflect_preserves ((OU.enumeration E).frequencies P) E) v w (A.mirror v w hv)
           rotation := A.rotation h
           wickPolynomial := fun v => wick_polynomial h v },h⟩

end Axes
end

end Ordered.RingLoop.Wiener
end
