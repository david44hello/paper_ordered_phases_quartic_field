-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltCoefGrad
public import Ordered.Proofs.ProfileBuiltCoefInner

/-! The coefficient identities of the differentiated pressure, for the interacting path and the Gaussian path of one flow. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical InnerProductSpace
namespace Ordered.Profile.Built.Coef
open ScaleEvolution Collars Thermal

variable {k : ℕ} {G : Collars.Grid (Fin k)} {K l β v : Fin k → ℝ} {u : ℝ}
  {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {A₀ M : ℝ}
  {h : MarkovHeatSemigroup G.w L T A₀} {N : Modes (Fin k → ℝ) (Fin k)}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The coupling derivative of the action. -/
theorem action_dot (x : Fin k → ℝ) : D ((1:ℝ),(0 : Fin k → ℝ)) (actU G K l β) (u,x) +
    D ((1:ℝ),(0 : Fin k → ℝ)) (actW G K l β) (u,x) = G.actionDot K l u x := by
  have hd {f : Joint k → ℝ} (hf : Test f) :
      HasDerivAt (fun s => f (s,x)) (D ((1:ℝ),(0 : Fin k → ℝ)) f (u,x)) u :=
    (hf.diff (u,x)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const u x))
  have h₁ := (hd (actU_test G K l β)).add (hd (actW_test G K l β))
  have h₂ := G.action_deriv K l β u x
  have he : (fun s => G.action (Collars.Grid.interpolate K l s) β x) =
      fun s => actU G K l β (s,x) + actW G K l β (s,x) := funext fun s => G.action_eq _ β x
  rw [he] at h₂
  exact h₁.unique h₂

section Path
variable (F : Flow G h (Collars.Grid.interpolate K l u) β Ω P)

variable [IsProbabilityMeasure P]

/-- The terminal expectation. -/
theorem expected (X : Functional (lifted N) P (fun t x => (u,F.X t x))
    (fun t x => modal N G.w (F.g t x))) :
    X.last (tdU G K l β + tdW G K l β) = G.terminal K l β u := by
  have ht : Test (fun x => G.actionDot K l u x) := by
    have := fix_test (((actU_test G K l β).dir ((1:ℝ),(0 : Fin k → ℝ))).add
      ((actW_test G K l β).dir ((1:ℝ),(0 : Fin k → ℝ)))) u
    simpa only [action_dot] using this
  obtain ⟨p,hp⟩ := as_poly ht
  have h₁ := X.limit (tdU G K l β + tdW G K l β)
  have h₂ : terminal (tdU G K l β + tdW G K l β) = tdU G K l β + tdW G K l β := rfl
  rw [h₂] at h₁
  have h₃ := F.limit p
  have h₄ : ∫ x, p.eval (F.Φ x) ∂P = G.terminal K l β u := by
    simp only [← (hp _).1]
    exact F.gibbs _ ht.smooth.continuous.measurable
  rw [h₄] at h₃
  refine tendsto_nhds_unique h₁ (h₃.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [X.value t ht]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← (hp _).1,← action_dot (β := β)]
  rfl

end Path

section Reading
variable [IsProbabilityMeasure P] {F : Flow G h (Collars.Grid.interpolate K l u) β Ω P} {d : ℝ}
  {B : Backward (Lp ℝ 2 (local' G v P M)) d} (hB : Reads F (K-l) v M B)
  (ho : N.Orthonormal G.w) (hK : ∀ s ≥ 0, N.kernel s = freeResolvent T (1+s))
  (hv : ∀ i, 0 < v i) (hM : 0 < M) {t : ℝ} (ht : 1 ≤ t)
include hB hv hM ht

theorem apply_kernel {q : Lp ℝ 2 (local' G v P M)} {Q : Fin k → Ω → ℝ}
    (hq : q =ᵐ[local' G v P M] fun z => Q z.1 z.2) :
    B.H t q =ᵐ[local' G v P M] fun z => ∑ j, G.w j * square G T t z.1 j * Q j z.2 := by
  have h₁ : ∀ᵐ x ∂P, ∀ j, q (j,x) = Q j x := ae_all_iff.mpr fun j =>
    ae_sites (Q := fun i x => q (i,x) = Q i x) h.hω hv hM hq j
  have h₂ : ∀ᵐ z ∂local' G v P M, ∀ j, q (j,z.2) = Q j z.2 :=
    sites_ae (Q := fun _ x => ∀ j, q (j,x) = Q j x) fun _ => h₁
  filter_upwards [hB.kernel t ht q,h₂] with z h₃ h₄
  rw [h₃]
  exact Finset.sum_congr rfl fun j _ => by rw [h₄ j]

include ho hK

theorem gradient_eq (X : Functional (lifted N) P (fun t x => (u,F.X t x))
    (fun t x => modal N G.w (F.g t x))) :
    X.X t (pairing (lifted N) (dot (polyP G K l β N)) (polyP G K l β N)) =
      M * ⟪B.dp t,B.H t (B.p t)⟫_ℝ := by
  obtain ⟨h₁,-,h₃,-⟩ := hB.polynomials t ht
  have hk := apply_kernel hB hv hM ht
    (Q := fun j x => Collars.Polynomial.p (graphAt h K l β t u) (F.X t x) j) h₁
  rw [X.value t ht,inner_total h.hω hv hM (F := fun i x =>
      Collars.Polynomial.p (Collars.Polynomial.dotted (graphAt h K l β t u) (K-l)) (F.X t x) i / v i)
    (H := fun i x => ∑ j, G.w j * square G T t i j *
      Collars.Polynomial.p (graphAt h K l β t u) (F.X t x) j) h₃ hk]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine (pairing_grad hK ht ho (grad_dP h hK ht u _) (grad_P h hK ht u _)).trans ?_
  unfold Scale.pair
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := (hv i).ne'
  dsimp only
  field_simp

theorem velocity_eq (X : Functional (lifted N) P (fun t x => (u,F.X t x))
    (fun t x => modal N G.w (F.g t x))) :
    X.force t (dot (polyP G K l β N) + dot (polyR G K l β N)) =
      M * ⟪B.dp t + B.dr t,B.H t (B.g t)⟫_ℝ := by
  obtain ⟨-,-,h₃,h₄⟩ := hB.polynomials t ht
  have h₅ : (B.dp t + B.dr t : Lp ℝ 2 (local' G v P M)) =ᵐ[local' G v P M] fun z =>
      (Collars.Polynomial.p (Collars.Polynomial.dotted (graphAt h K l β t u) (K-l)) (F.X t z.2) z.1 +
        Collars.Polynomial.dotR (graphAt h K l β t u) (K-l) (F.X t z.2) z.1) / v z.1 := by
    filter_upwards [Lp.coeFn_add (B.dp t) (B.dr t),h₃,h₄] with z a b c
    rw [a,Pi.add_apply,b,c,add_div]
  have hk := apply_kernel hB hv hM ht (Q := fun j x => F.g t x j) (hB.paths t ht).2.2
  rw [X.velocity t ht,inner_total h.hω hv hM (H := fun i x => ∑ j, G.w j * square G T t i j *
      F.g t x j) (F := fun i x =>
      (Collars.Polynomial.p (Collars.Polynomial.dotted (graphAt h K l β t u) (K-l)) (F.X t x) i +
        Collars.Polynomial.dotR (graphAt h K l β t u) (K-l) (F.X t x) i) / v i) h₅ hk]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine (force_grad hK ht ho ((grad_dP h hK ht u _).add (grad_dR h hK ht u _)) _).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (hv i).ne'
  field_simp

omit [IsProbabilityMeasure P] hv in
theorem mixed_eq (Y : Functional (lifted N) P (fun t x => (u,F.Y t x)) (fun _ _ => modal N G.w 0)) :
    Y.X t (pairing (lifted N) (dot (polyP G K l β N)) (polyR G K l β N) +
      pairing (lifted N) (polyP G K l β N) (dot (polyR G K l β N))) = M * B.J t 0 := by
  rw [Y.value t ht,hB.mixed t ht 0 (left_mem_Icc.mpr zero_le_one),← mul_assoc,
    mul_inv_cancel₀ hM.ne',one_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h₀ : (fun i => F.Y t x i + 0 * (F.X t x i - F.Y t x i)) = F.Y t x := by
    funext i
    ring
  dsimp only
  rw [h₀]
  unfold Collars.Polynomial.mixedDot
  rw [Scale.pair_add]
  exact congrArg₂ (· + ·) (pairing_grad hK ht ho (grad_dP h hK ht u _) (grad_R h hK ht u _))
    (pairing_grad hK ht ho (grad_P h hK ht u _) (grad_dR h hK ht u _))

end Reading

/-- The coefficients exist for every flow and every backward data read from it. -/
theorem coefficients {A c : ℝ} (hs : Setting G L T (Collars.Grid.interpolate K l u) β (K-l) v A₀ M A c)
    (F : Flow G hs.heat (Collars.Grid.interpolate K l u) β Ω P) {d : ℝ}
    (B : Backward (Lp ℝ 2 (local' G v P M)) d) (hB : Reads F (K-l) v M B) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℝ R),
      Nonempty (G.Coefficients K l β B.path R M u) := by
  have := F.prob
  have := hs.prob
  obtain ⟨N,ho,hK⟩ := modes hs.heat
  have hC : N.kernel 0 = G.C := by
    rw [hK 0 le_rfl,add_zero]
    funext i j
    exact (hs.free i j).symm
  have hv (i) := (hs.weight.positive i).1
  have hM := hs.weight.mass_pos
  let X := (driven_X F ho hK u).functional
  let Y := (driven_Y F hs.free hK u).functional
  have hz (t : ℝ) (ht : 1 ≤ t) (f : Alg (Joint k) (Fin k)) : Y.force t f = 0 := by
    rw [Y.velocity t ht]
    unfold Driven.force₀ Driven.forceTerm modal
    simp
  let start := evalAt (E := Joint k) (I := Fin k) ((u,0),N.amp 0)
  have hX (f) : X.X 1 f = start f := by
    rw [X.value 1 le_rfl]
    have he (x : Ω) : Driven.pt (lifted N) (fun t x => (u,F.X t x)) 1 x = ((u,0),N.amp 0) := by
      unfold Driven.pt
      dsimp only
      rw [(F.begins x).1,sub_self]
      rfl
    unfold Driven.mean₀
    simp only [he,integral_const,probReal_univ,one_smul]
    rfl
  have hY (f) : Y.X 1 f = start f := by
    rw [Y.value 1 le_rfl]
    have he (x : Ω) : Driven.pt (lifted N) (fun t x => (u,F.Y t x)) 1 x = ((u,0),N.amp 0) := by
      unfold Driven.pt
      dsimp only
      rw [(F.begins x).2,sub_self]
      rfl
    unfold Driven.mean₀
    simp only [he,integral_const,probReal_univ,one_smul]
    rfl
  let D := diffusion (lifted N)
  let Q : D.Propagation 1 := {
    T := Y.X
    start := start
    terminalMap := terminal
    limitAverage := Y.last
    initial := hY
    derivative := fun f t ht => by
      have hd := Y.deriv f t ht
      rw [hz t ht,sub_zero] at hd
      exact hd
    limit := Y.limit }
  let a := ca G K l β N
  let b := cb G K l β N
  let c' := cc G K l β N
  have ha : D.L a = 0 := smooth_drive _ _ _
  have hb : D.L b = 0 := smooth_drive _ _ _
  have hda : D.L (dot a) = 0 := smooth_dot_drive _ _ _
  have hdb : D.L (dot b) = 0 := smooth_dot_drive _ _ _
  have hdc : D.L (dot c') = 0 := smooth_dot_drive _ _ _
  obtain ⟨hl₁,hl₂⟩ := Dotted.evolution D ha hb hda hdb hdc
  have hsum : Dotted.first (dot a) + Dotted.second a (dot a) (dot b) =
      dot (polyP G K l β N) + dot (polyR G K l β N) := by rw [dot_P,dot_R]
  have hgrad (t : ℝ) (ht : 1 ≤ t) : X.X t (D.energy (Dotted.first (dot a)) (Scale.Diffusion.P a)) =
      M * ⟪B.dp t,B.H t (B.p t)⟫_ℝ := by
    have := gradient_eq hB ho hK hv hM ht X
    rw [dot_P] at this
    exact this
  have hvel (t : ℝ) (ht : 1 ≤ t) :
      X.force t (Dotted.first (dot a) + Dotted.second a (dot a) (dot b)) =
      M * ⟪B.dp t + B.dr t,B.H t (B.p t + B.r t + (B.g t - (B.p t + B.r t)))⟫_ℝ := by
    rw [hsum,add_sub_cancel]
    exact velocity_eq hB ho hK hv hM ht X
  have hmix (t : ℝ) (ht : 1 ≤ t) : Y.X t (D.energy (Dotted.first (dot a)) (Scale.Diffusion.R a b) +
      D.energy (Scale.Diffusion.P a) (Dotted.second a (dot a) (dot b))) = M * B.J t 0 := by
    have := mixed_eq hB ho hK hM ht Y
    rw [dot_P,dot_R] at this
    exact this
  obtain ⟨s₁,s₂,s₃⟩ := start_deriv (K := K) (l := l) (β := β) hs.wick hC u
  obtain ⟨e₁,e₂,e₃⟩ := start_eq (K := K) (l := l) (β := β) hs.wick hC u
  refine ⟨Alg (Joint k) (Fin k),inferInstance,inferInstance,⟨{
    D := D
    T := Q
    X := X.X
    force := X.force
    finalMean := X.last
    initial := hX
    ito := X.deriv
    limit := X.limit
    a := a
    β := b
    da := dot a
    db := dot b
    dc := dot c'
    ha := ha
    hb := hb
    hda := hda
    hdb := hdb
    hdc := hdc
    start_a := e₁
    start_b := e₂
    start_da := s₁
    start_db := s₂
    start_dc := s₃
    U := tU G K l β
    W := tW G K l β
    dU := tdU G K l β
    dW := tdW G K l β
    end_a := end_a G K l β N
    end_b := end_b G K l β N
    end_da := end_da G K l β N
    end_db := end_db G K l β N
    end_dc := end_dc G K l β N
    expected := expected F X
    gradient := hgrad
    velocity := hvel
    mixed := hmix
    drift_int := ?_
    mixed_int := ?_ }⟩⟩
  · refine IntegrableOn.congr_fun (Integrable.const_mul (X.integrable
      (Dotted.first (dot a) + Dotted.second a (dot a) (dot b))) M⁻¹) (fun t ht => ?_)
      measurableSet_Ioi
    have h₁ : drive (lifted N) (Dotted.first (dot a) + Dotted.second a (dot a) (dot b)) =
        D.energy (Dotted.first (dot a)) (Scale.Diffusion.P a) := hl₁
    rw [h₁,hgrad t (le_of_lt ht),hvel t (le_of_lt ht),← mul_sub,← mul_assoc,
      inv_mul_cancel₀ hM.ne',one_mul]
    rfl
  · refine IntegrableOn.congr_fun (Integrable.const_mul (Y.integrable
      (Dotted.third a b (dot a) (dot b) (dot c'))) M⁻¹) (fun t ht => ?_) measurableSet_Ioi
    have h₁ : drive (lifted N) (Dotted.third a b (dot a) (dot b) (dot c')) =
        D.energy (Dotted.first (dot a)) (Scale.Diffusion.R a b) +
          D.energy (Scale.Diffusion.P a) (Dotted.second a (dot a) (dot b)) := hl₂
    rw [h₁,hz t (le_of_lt ht),sub_zero,hmix t (le_of_lt ht),← mul_assoc,
      inv_mul_cancel₀ hM.ne',one_mul]
    rfl

end Ordered.Profile.Built.Coef
end
