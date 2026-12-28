-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingUniform
public import Ordered.Proofs.LatitudeGeoRingDiagonal

/-! The reflection of the second time removes the odd part of the fourth row, exactly at every site. The remaining integrand converges in L¹ on pairs of points. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Charts.Physical
open Profile.Built

variable (P : Physical)

section Reflect
variable {n m N : ℕ} [NeZero m] [NeZero N] (F : Factor P)

/-- The reflection of the second time at the first. -/
def srFlip (x : RingSites n m N) : RingSites n m N ≃ RingSites n m N :=
  (Equiv.subLeft (2*x.1)).prodCongr (Equiv.refl _)

theorem sr_value (s t : ZMod N) : ∃ k : ℤ, ((2*s-t).val:ℤ) = 2*(s.val:ℤ) - t.val + k*N := by
  have h : (((2*s-t).val:ℤ) : ZMod N) = ((2*(s.val:ℤ) - t.val : ℤ) : ZMod N) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm
  exact ⟨k,by linarith [mul_comm (N:ℤ) k]⟩

theorem sr_flip_sum (x y : RingSites n m N) (j : ℕ) :
    ∑' l, P.ringImage n m N l x (srFlip x y)^j = ∑' l, P.ringImage n m N l x y^j := by
  obtain ⟨k,hk⟩ := sr_value x.1 y.1
  let e : ℤ ≃ ℤ := (Equiv.addLeft k).trans (Equiv.neg ℤ)
  rw [← e.tsum_eq (fun l => P.ringImage n m N l x y^j)]
  refine tsum_congr fun l => congrArg (·^j) ?_
  have h : raw x (srFlip x y) l = -raw x y (e l) := by
    change ((2*x.1-y.1).val:ℤ) - x.1.val + l*N = -((y.1.val:ℤ) - x.1.val + (-(k+l))*N)
    rw [hk]
    ring
  have hs := P.step_pos N
  unfold ringImage
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [h,LineWalk.even hs (le_of_lt hu)]
  rfl

theorem sr_flip_time (x y : RingSites n m N) :
    F.f (P.instant (srFlip x y).1) = F.f (2*P.instant x.1 - P.instant y.1) := by
  obtain ⟨k,hk⟩ := sr_value x.1 y.1
  have h : P.instant (srFlip x y).1 = 2*P.instant x.1 - P.instant y.1 + k*P.period := by
    have hk' : ((2*x.1-y.1).val:ℝ) = 2*(x.1.val:ℝ) - y.1.val + k*N := by exact_mod_cast hk
    have ht := P.step_total N
    change ((2*x.1-y.1).val:ℝ) * (P.period/N) = 2*(x.1.val*(P.period/N)) - y.1.val*(P.period/N) + _
    rw [hk']
    linear_combination (k:ℝ) * ht
  have hp : Function.Periodic F.f P.period := fun t => by
    unfold Factor.f
    rw [F.periodic t]
  rw [h]
  exact hp.int_mul k _

/-- The two integrands have the same row. -/
theorem sr_even_sum (x : RingSites n m N) :
    ∑ y, (P.ringModel F n m N).mesh.w y * P.srFour F x y =
      ∑ y, (P.ringModel F n m N).mesh.w y * P.srEven F x y := by
  let G := P.ringModel F n m N
  let S := fun y => ∑' l, P.ringImage n m N l x y^4
  let v := (P.ring n m N).w
  have h : ∑ y, v y * S y * G.f y = ∑ y, v y * S y * F.f (2*P.instant x.1 - P.instant y.1) := by
    rw [← (srFlip x).sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : S (srFlip x y) = S y := P.sr_flip_sum x y 4
    have h2 : G.f (srFlip x y) = F.f (2*P.instant x.1 - P.instant y.1) := P.sr_flip_time F x y
    rw [h1,h2]
    rfl
  rw [← sub_eq_zero,← Finset.sum_sub_distrib]
  have he (y) : G.mesh.w y * P.srFour F x y - G.mesh.w y * P.srEven F x y =
      (v y * S y * G.f y - v y * S y * F.f (2*P.instant x.1 - P.instant y.1))/(2*G.f x^2) := by
    have h1 := (G.pos x).ne'
    have h2 := (G.pos y).ne'
    have hw : G.mesh.w y = G.f y^3 * v y := rfl
    have hb : P.srBend F (P.instant x.1) (P.instant y.1) =
      G.f y + F.f (2*P.instant x.1 - P.instant y.1) - 2*G.f x := rfl
    change G.mesh.w y * (G.C x y^4 - S y/(G.f x * G.f y^3) -
        4*P.srDiag F x*((∑' l, P.ringImage n m N l x y^3)/G.f y^3)) -
      G.mesh.w y * (G.C x y^4 - S y/(G.f x^2 * G.f y^2) -
        4*P.srDiag F x*((∑' l, P.ringImage n m N l x y^3)/G.f y^3) +
        S y * P.srBend F (P.instant x.1) (P.instant y.1)/(2*G.f x^2*G.f y^3)) = _
    rw [hw,hb]
    generalize G.C x y = c
    generalize P.srDiag F x = d
    generalize (∑' l, P.ringImage n m N l x y^3) = q
    generalize S y = s₀
    generalize v y = v₀
    generalize F.f (2*P.instant x.1 - P.instant y.1) = z
    generalize G.f x = f at *
    generalize G.f y = g at *
    field_simp
    ring
  refine (Finset.sum_congr rfl fun y _ => he y).trans ?_
  rw [← Finset.sum_div,Finset.sum_sub_distrib,h,sub_self,zero_div]

end Reflect

/-- Convergence in measure and uniform integrability give the limit in L¹. -/
theorem sr_strong_of {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {u : ℕ → X → ℝ} {f : X → ℝ} (hu : Converges μ u f) (hm : ∀ n, MemLp (u n) 1 μ)
    (hi : UnifIntegrable u 1 μ) {B : ℝ≥0∞} (hB : B ≠ ∞) (hb : ∀ n, eLpNorm (u n) 1 μ ≤ B) :
    Strong μ 1 u f := by
  have ha : AEStronglyMeasurable f μ :=
    hu.lim.aestronglyMeasurable fun n => (hu.meas n).aestronglyMeasurable
  obtain ⟨s,-,hs⟩ := hu.lim.exists_seq_tendsto_ae
  have hf : eLpNorm f 1 μ ≤ B := Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
    (Eventually.of_forall fun n => hb (s n)) (fun n => (hu.meas (s n)).aestronglyMeasurable) ha hs
  have hl : MemLp f 1 μ := (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr (hf.trans_lt hB.lt_top)
  exact ⟨hu.meas,hm,hl,tendsto_Lp_finite_of_tendstoInMeasure le_rfl (by norm_num)
    (fun n => (hu.meas n).aestronglyMeasurable) hl hi hu.lim⟩

/-- Convergence in measure of functions of the first point. -/
theorem sr_first {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {u : ℕ → X → ℝ} {f : X → ℝ} (h : TendstoInMeasure μ u atTop f) :
    TendstoInMeasure (μ.prod μ) (fun n p => u n p.1) atTop (fun p => f p.1) := by
  intro ε hε
  have h1 := ENNReal.Tendsto.mul_const (h ε hε) (b := μ univ) (Or.inr (measure_ne_top μ _))
  rw [zero_mul] at h1
  refine h1.congr fun n => ?_
  rw [← Measure.prod_prod]
  congr 1
  ext p
  simp

/-- The algebra of the integrand. -/
theorem sr_combine {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {θ c s₄ s₃ f g b d : ℕ → X → ℝ} {θ' c' s₄' s₃' f' g' b' d' : X → ℝ}
    (hθ : Converges μ θ θ') (hc : Converges μ c c') (h4 : Converges μ s₄ s₄') (h3 : Converges μ s₃ s₃')
    (hf : Converges μ f f') (hg : Converges μ g g') (hb : Converges μ b b') (hd : Converges μ d d')
    (h1 : ∀ p, f' p ≠ 0) (h2 : ∀ p, g' p ≠ 0) :
    Converges μ (fun r p => θ r p*(c r p^4 - s₄ r p/(f r p^2*g r p^2) - 4*d r p*(s₃ r p/g r p^3) +
      s₄ r p*b r p/(2*f r p^2*g r p^3)))
      (fun p => θ' p*(c' p^4 - s₄' p/(f' p^2*g' p^2) - 4*d' p*(s₃' p/g' p^3) +
      s₄' p*b' p/(2*f' p^2*g' p^3))) := by
  have c4 : Converges μ (fun r p => c r p^4) (fun p => c' p^4) :=
    hc.sq.sq.congr (fun r p => by ring) (fun p => by ring)
  have g3 : Converges μ (fun r p => g r p^3) (fun p => g' p^3) :=
    (hg.sq.mul hg).congr (fun r p => by ring) (fun p => by ring)
  have e1 := h4.div (hf.sq.mul hg.sq)
    (ae_of_all _ fun p => mul_ne_zero (pow_ne_zero 2 (h1 p)) (pow_ne_zero 2 (h2 p)))
  have e2 := ((Converges.const μ 4).mul hd).mul (h3.div g3 (ae_of_all _ fun p => pow_ne_zero 3 (h2 p)))
  have e3 := (h4.mul hb).div (((Converges.const μ 2).mul hf.sq).mul g3)
    (ae_of_all _ fun p => mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (h1 p)))
      (pow_ne_zero 3 (h2 p)))
  exact hθ.mul (((c4.sub e1).sub e2).add e3)

variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) {v : E} (a : Motion.Axes v)
  (K : FiniteParts.Flux.Resolution P.R) (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT))
  (hS : P.RingLimit hℓ hT S)
  {n m N : ℕ → ℕ} [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)]
  (hn : ∀ r, 2 ≤ n r) (hn' : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
  (hN : Tendsto N atTop atTop) (hN2 : ∀ r, 2 ≤ N r)

/-- The limit of the integrand. -/
def srLimit (p : Coordinates × Coordinates) : ℝ :=
  let F := P.smoothFactor ℓ hℓ hT
  let f := F.f (P.clock p.1)
  let g := F.f (P.clock p.2)
  P.resolvent S p^4 - (∑' l, P.image a K l p.1 p.2^4)/(f^2*g^2) -
    4*P.ringValue a K hℓ hT S p.1*((∑' l, P.image a K l p.1 p.2^3)/g^3) +
    (∑' l, P.image a K l p.1 p.2^4) * P.srBend F (P.clock p.1) (P.clock p.2)/(2*f^2*g^3)

include hS hn hn' hm hN hN2

/-- Powers of the images. -/
theorem sr_powers (j : ℕ) :
    let μ := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    Converges (μ.prod μ) (fun r p => ∑' l : ℤ, P.ringImage (n r) (m r) (N r) l
      (P.label (n r) (m r) (N r) p.1) (P.label (n r) (m r) (N r) p.2)^(j+1))
      (fun p => ∑' l : ℤ, P.image a K l p.1 p.2^(j+1)) := by
  intro μ
  let W := fun r => P.partition hℓ hT (n r) (m r) (N r)
  have hI := P.image_strong a K hℓ hT S hS (n := n) (m := m) (N := N) hn hn' hm hN
  obtain ⟨T,hT0,hT'⟩ := P.image_tail
  have hp (l : ℤ) (i : ℕ) : Converges (μ.prod μ)
      (fun r p => P.ringImage (n r) (m r) (N r) l ((W r).site p.1) ((W r).site p.2)^(i+1))
      (fun p => P.image a K l p.1 p.2^(i+1)) := by
    have h := (hI l).conv (by norm_num)
    induction i with
    | zero => exact h.congr (fun r p => (pow_one _).symm) (fun p => (pow_one _).symm)
    | succ i ih => exact (ih.mul h).congr (fun r p => (pow_succ _ _).symm) (fun p => (pow_succ _ _).symm)
  refine Converges.series (a := fun l => (T/(l:ℝ)^2)^(j+1)) (fun r => (W r).measurable_pair
    (fun s t => ∑' l : ℤ, P.ringImage (n r) (m r) (N r) l s t^(j+1)))
    (fun l => hp l j) ?_ (fun l => by positivity)
    (fun l r p => pow_nonneg (P.image_nonneg (hn r) _ _ l _ _) _)
    (fun l p => pow_nonneg (K.positive _ _) _) ?_
  · exact RingModes.Model.sr_power (fun l => by positivity)
      (((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left T).congr fun l => mul_one_div _ _) j
  · intro l hl r p
    exact pow_le_pow_left₀ (P.image_nonneg (hn r) _ _ l _ _) (hT' _ _ _ (hn r) (hN2 r) _ _ l hl) _

set_option maxHeartbeats 1000000 in
/-- The integrand converges in measure. -/
theorem sr_even_converges :
    let μ := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    Converges (μ.prod μ) (P.srEvenAt hℓ hT (n := n) (m := m) (N := N)) (P.srLimit hℓ hT a K S) := by
  intro μ
  let F := P.smoothFactor ℓ hℓ hT
  let W := fun r => P.partition hℓ hT (n r) (m r) (N r)
  let R := fun r => P.ringModel F (n r) (m r) (N r)
  have hcF : Continuous F.f := F.continuous.pow 2
  have hC := (P.resolvent_strong hℓ hT S hS (n := n) (m := m) (N := N) hn hn' hm hN).conv (by norm_num)
  have h3 := P.sr_powers hℓ hT a K S hS hn hn' hm hN hN2 2
  have h4 := P.sr_powers hℓ hT a K S hS hn hn' hm hN hN2 3
  have ht (x) := P.sampled_time (n' := n) (m' := m) hN x
  have hf₁ : Converges (μ.prod μ) (fun r p => (R r).f ((W r).site p.1)) (fun p => F.f (P.clock p.1)) :=
    Converges.ae (fun r => ((W r).step (R r).f).comp measurable_fst)
      (ae_of_all _ fun p => hcF.continuousAt.tendsto.comp (ht p.1))
  have hf₂ : Converges (μ.prod μ) (fun r p => (R r).f ((W r).site p.2)) (fun p => F.f (P.clock p.2)) :=
    Converges.ae (fun r => ((W r).step (R r).f).comp measurable_snd)
      (ae_of_all _ fun p => hcF.continuousAt.tendsto.comp (ht p.2))
  have hb : Converges (μ.prod μ) (fun r p => P.srBend F (P.instant ((W r).site p.1).1)
      (P.instant ((W r).site p.2).1)) (fun p => P.srBend F (P.clock p.1) (P.clock p.2)) := by
    refine Converges.ae (fun r => (W r).measurable_pair
      (fun s t => P.srBend F (P.instant s.1) (P.instant t.1))) (ae_of_all _ fun p => ?_)
    exact ((hcF.continuousAt.tendsto.comp (ht p.2)).add (hcF.continuousAt.tendsto.comp
      (((ht p.1).const_mul 2).sub (ht p.2)))).sub ((hcF.continuousAt.tendsto.comp (ht p.1)).const_mul 2)
  have hθ : Converges (μ.prod μ) (fun r p => (W r).density ((W r).site p.2)) (fun _ => 1) :=
    Converges.ae (fun r => ((W r).step (W r).density).comp measurable_snd)
      (ae_of_all _ fun p => P.partition_density hℓ hT (n' := n) (m' := m) hN p.2)
  have hd₀ : Converges μ (fun r x => P.srDiag F (P.label (n r) (m r) (N r) x)) (P.ringValue a K hℓ hT S) :=
    P.ring_values a K hℓ hT S hS (n := n) (m := m) (N := N) hn hn' hm hN hN2
  have hd : Converges (μ.prod μ) (fun r p => P.srDiag F (P.label (n r) (m r) (N r) p.1))
      (fun p => P.ringValue a K hℓ hT S p.1) :=
    ⟨fun r => (hd₀.meas r).comp measurable_fst,sr_first hd₀.lim⟩
  have p1 (p : Coordinates × Coordinates) := (F.positive (P.clock p.1)).ne'
  have p2 (p : Coordinates × Coordinates) := (F.positive (P.clock p.2)).ne'
  exact (sr_combine hθ hC h4 h3 hf₁ hf₂ hb hd p1 p2).congr (fun r p => rfl) (fun p => one_mul _)

/-- The integrand converges in L¹. -/
theorem sr_even_strong :
    let μ := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    Strong (μ.prod μ) 1 (P.srEvenAt hℓ hT (n := n) (m := m) (N := N)) (P.srLimit hℓ hT a K S) := by
  intro μ
  obtain ⟨B,hB,hb⟩ := P.sr_even_norm hℓ hT (n := n) (m := m) (N := N) hn hN2
  have hint (r) := (P.partition hℓ hT (n r) (m r) (N r)).integrand_int (P.srEven (P.smoothFactor ℓ hℓ hT))
  refine sr_strong_of (P.sr_even_converges hℓ hT a K S hS hn hn' hm hN hN2)
    (fun r => memLp_one_iff_integrable.mpr (hint r)) (P.sr_even_integrable hℓ hT hn hN2)
    (B := ENNReal.ofReal B) ENNReal.ofReal_ne_top fun r => ?_
  rw [eLpNorm_one_eq_lintegral_eNorm (hint r).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hint r)]
  exact ENNReal.ofReal_le_ofReal (hb r).1

/-- The fourth row converges in L¹ to the row of the limit. -/
theorem sr_four_strong :
    let μ := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    Strong μ 1 (fun r x => ∑ y, (P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)).mesh.w y *
      P.srFour (P.smoothFactor ℓ hℓ hT) (P.label (n r) (m r) (N r) x) y)
      (fun x => ∫ y, P.srLimit hℓ hT a K S (x,y) ∂μ) := by
  intro μ
  have h := (P.sr_even_strong hℓ hT a K S hS hn hn' hm hN hN2).rows
  have he : (fun r x => ∑ y, (P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)).mesh.w y *
      P.srFour (P.smoothFactor ℓ hℓ hT) (P.label (n r) (m r) (N r) x) y) =
      fun r x => ∫ y, P.srEvenAt hℓ hT (n := n) (m := m) (N := N) r (x,y) ∂μ := by
    funext r x
    rw [P.sr_even_sum]
    exact ((P.partition hℓ hT (n r) (m r) (N r)).integrate_row _ x).symm
  rw [he]
  exact h

end Ordered.Charts.Physical
end
