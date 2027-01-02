-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopGlue
public import Ordered.Proofs.RingLoopPathsAction

/-! Section 23. The law of the retained paths of the outward and of the
reversed return half. On products of events both sides factor over the
two halves. Finite measures that agree on these products are equal. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace Ordered.RingLoop.Paths
open MeridianApprox.FreeIntervals RingModes RingModes.Noise SlabTransfer SewnPath Pressure
open OU (Rate State History)

variable {n : ℕ} {R b : ℝ} {P : Model n R b} (W : Weights P)

/-- Restriction of a path to a shorter interval. -/
def cut (s e : ℝ) (y : Skeleton) : Skeleton := fun p => value y (clamp s e p.1) p.2

theorem cut_meas (s e : ℝ) : Measurable (cut s e) :=
  Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (value_at _)

theorem clamp_range {s e : ℝ} (h : s ≤ e) (t : ℝ) : clamp s e t ∈ Icc s e :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem cut_line {s e d : ℝ} (hs : 0 ≤ s) (h : s ≤ e) (he : e ≤ d) :
    ∀ᵐ ω ∂law, cut s e (lineRead P 0 d ω) = lineRead P s e ω := by
  filter_upwards [ae_all_iff.mpr fun q : ℚ => line_value P (hs.trans (h.trans he)) (clamp s e q)]
    with ω hω
  funext p
  have hc := clamp_range h (p.1:ℝ)
  change value (lineRead P 0 d ω) (clamp s e p.1) p.2 = OU.coord (rate P) (clamp s e p.1) p.2 ω
  rw [hω,clamp_inside ⟨hs.trans hc.1,hc.2.trans he⟩]
  rfl

variable {m : ℕ} {s e : Fin (m+1) → ℝ}

/-- The two halves of a loop point, restricted to every retained interval. -/
def halves (Z : Oscillators P (1*b)) (s e : Fin (m+1) → ℝ) (z : Z.Ω) (l : Fin (m+1)) : Two :=
  (cut (s l) (e l) (outward Z z),cut (s l) (e l) (inward Z z))

theorem halves_meas (Z : Oscillators P (1*b)) (s e : Fin (m+1) → ℝ) : Measurable (halves Z s e) :=
  Measurable.of_eval fun _ => ((cut_meas _ _).comp (outward_measurable Z)).prodMk
    ((cut_meas _ _).comp (inward_measurable Z))

def cutTest (s e : Fin (m+1) → ℝ) (E : Fin (m+1) → Set Skeleton) (y : Skeleton) : ℝ≥0∞ :=
  ∏ l, test E l (cut (s l) (e l) y)

theorem cutTest_meas {E : Fin (m+1) → Set Skeleton} (hE : ∀ l, MeasurableSet (E l)) :
    Measurable (cutTest s e E) :=
  Finset.measurable_fun_prod _ fun l _ => (test_meas hE l).comp (cut_meas _ _)

theorem cutTest_le (E : Fin (m+1) → Set Skeleton) (y : Skeleton) : cutTest s e E y ≤ 1 :=
  Finset.prod_le_one' fun l _ => test_le E l _

/-- Products of events for the two halves on each interval. -/
def Products (m : ℕ) : Set (Set (Fin (m+1) → Two)) :=
  pi univ '' pi univ fun _ => image2 (· ×ˢ ·) {E | MeasurableSet E} {F | MeasurableSet F}

theorem products_generate (m : ℕ) :
    (MeasurableSpace.pi : MeasurableSpace (Fin (m+1) → Two)) =
      MeasurableSpace.generateFrom (Products m) :=
  (generateFrom_eq_pi (fun _ => generateFrom_prod)
    (fun _ => isCountablySpanning_measurableSet.prod isCountablySpanning_measurableSet)).symm

theorem products_system (m : ℕ) : IsPiSystem (Products m) :=
  IsPiSystem.pi fun _ => isPiSystem_prod

variable (Z : Oscillators P (1*b)) {U : Z.Ω → ℝ} {w : Skeleton → ℝ≥0∞} {c g v : ℝ}

/-- Factorization of the weighted loop over its two halves. -/
def Halved (Z : Oscillators P (1*b)) (U : Z.Ω → ℝ) (w : Skeleton → ℝ≥0∞) (g : ℝ) : Prop :=
  ∀ (f h : Skeleton → ℝ≥0∞) (k q : State × State → ℝ≥0∞), Measurable f → Measurable h →
    (∀ y, f y ≤ 1) → (∀ y, h y ≤ 1) →
    Ends P (fun y => w y * f y) k → Ends P (fun y => w y * h y) q →
    ENNReal.ofReal g * ∫⁻ z, ENNReal.ofReal (Real.exp (-U z)) *
      (f (outward Z z) * h (inward Z z)) ∂Z.μ = ∫⁻ p, k p * q p ∂OU.μ.prod OU.μ

theorem ends_cut (ht : Times s e) (hs : 0 < s 0) (he : e (Fin.last m) < b/2)
    (hin : ∀ l, 0 ≤ s l ∧ e l ≤ b/2) (hc : 0 < c)
    (hN : W.N 0 (b/2) =ᵐ[law] fun ω => ENNReal.ofReal c * w (lineRead P 0 (b/2) ω))
    {E : Fin (m+1) → Set Skeleton} (hE : ∀ l, MeasurableSet (E l)) :
    Ends P (fun y => w y * cutTest s e E y)
      (fun p => (ENNReal.ofReal c)⁻¹ * W.density 0 (b/2) s e (test E) p) := by
  have hD := W.density_meas (a := 0) (d := b/2) ht (test_meas hE)
  refine ⟨measurable_const.mul hD,?_⟩
  have hl := W.end_law ht (test_meas hE) (test_le E) hs he
  have h₀ := (ENNReal.ofReal_pos.mpr hc).ne'
  have h₁ : (fun y => w y * cutTest s e E y) ∘ lineRead P 0 (b/2) =ᵐ[law]
      (ENNReal.ofReal c)⁻¹ • fun ω => W.N 0 (b/2) ω * Weights.tests (P := P) s e (test E) ω := by
    filter_upwards [hN,ae_all_iff.mpr fun l => cut_line (P := P) (hin l).1 (ht.slab l).le (hin l).2]
      with ω hω hl
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,hω,cutTest,Weights.tests,hl]
    rw [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel h₀ ENNReal.ofReal_ne_top,one_mul]
  have hm : Measurable (fun ω => W.N 0 (b/2) ω * Weights.tests (P := P) s e (test E) ω) :=
    (W.meas _ _).mul (Finset.measurable_fun_prod _ fun l _ =>
      (test_meas hE l).comp (lineRead_measurable P _ _))
  rw [withDensity_congr_ae h₁,withDensity_smul _ hm,Measure.map_smul]
  · rw [hl]
    exact (withDensity_smul _ hD).symm
  · exact ((OU.x_meas _ _).prodMk (OU.x_meas _ _)).aemeasurable

/-- The joint density of the retained paths of both halves. -/
theorem joint_law (ht : Times s e) (hs : 0 < s 0) (he : e (Fin.last m) < b/2)
    (hin : ∀ l, 0 ≤ s l ∧ e l ≤ b/2) (hc : 0 < c) (hg : 0 < g) (hv : 0 < v)
    (hN : W.N 0 (b/2) =ᵐ[law] fun ω => ENNReal.ofReal c * w (lineRead P 0 (b/2) ω))
    (hU : Measurable U) (hH : Halved Z U w g)
    {Q : Measure Z.Ω} [IsProbabilityMeasure Q]
    (hQ : Q = Z.μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-U z) / v)))
    {A B : H (OU.μ.prod OU.μ)}
    (hA : amp A =ᵐ[OU.μ.prod OU.μ] fold OU.μ (W.k 0 (s 0)))
    (hB : amp B =ᵐ[OU.μ.prod OU.μ] fold OU.μ (W.k (e (Fin.last m)) (b/2) ∘ Prod.swap)) :
    Q.map (halves Z s e) = SlabTransfer.density (Measure.pi fun l => W.double (s l) (e l))
      (fun y => SewnPath.weight (Y := fun _ => Two) (fun l => readAt (s l)) (fun l => readAt (e l))
        A B (fun l => twin (W.k (e l.castSucc) (s l.succ)) (W.k (e l.castSucc) (s l.succ))) y /
          (c^2 * (g*v))) := by
  have hx := halves_meas Z s e
  have : IsProbabilityMeasure (Q.map (halves Z s e)) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have hac (l : Fin (m+1)) : (W.double (s l) (e l)).map (readAt (s l)) ≪ OU.μ.prod OU.μ :=
    (W.endpoints (ht.slab l)).left_ac
  have hbc (l : Fin (m+1)) : (W.double (s l) (e l)).map (readAt (e l)) ≪ OU.μ.prod OU.μ :=
    (W.endpoints (ht.slab l)).right_ac
  have hm : 0 < c^2 * (g*v) := by positivity
  have hrect (E F : Fin (m+1) → Set Skeleton) (hE : ∀ l, MeasurableSet (E l))
      (hF : ∀ l, MeasurableSet (F l)) :
      Q.map (halves Z s e) (univ.pi fun l => E l ×ˢ F l) =
        SlabTransfer.density (Measure.pi fun l => W.double (s l) (e l))
          (fun y => SewnPath.weight (Y := fun _ => Two) (fun l => readAt (s l))
            (fun l => readAt (e l)) A B
            (fun l => twin (W.k (e l.castSucc) (s l.succ)) (W.k (e l.castSucc) (s l.succ))) y /
              (c^2 * (g*v))) (univ.pi fun l => E l ×ˢ F l) := by
    have hS : MeasurableSet (univ.pi fun l => E l ×ˢ F l) :=
      MeasurableSet.univ_pi fun l => (hE l).prod (hF l)
    have hp := W.pairing ht (a := 0) (d := b/2) hA hB (hac 0) (hbc (Fin.last m)) hE hF
    have hh := hH _ _ _ _ (cutTest_meas (s := s) (e := e) hE) (cutTest_meas (s := s) (e := e) hF)
      (cutTest_le E) (cutTest_le F) (ends_cut W ht hs he hin hc hN hE)
      (ends_cut W ht hs he hin hc hN hF)
    let J := ∫⁻ p, W.density 0 (b/2) s e (test E) p * W.density 0 (b/2) s e (test F) p
      ∂OU.μ.prod OU.μ
    let L := ∫⁻ z, ENNReal.ofReal (Real.exp (-U z)) *
      (cutTest s e E (outward Z z) * cutTest s e F (inward Z z)) ∂Z.μ
    let C := ENNReal.ofReal c
    let G := ENNReal.ofReal g
    let O := ENNReal.ofReal v
    have hC : C ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
    have hG : G ≠ 0 := (ENNReal.ofReal_pos.mpr hg).ne'
    have hO : O ≠ 0 := (ENNReal.ofReal_pos.mpr hv).ne'
    have hj : Measurable (fun p => W.density 0 (b/2) s e (test E) p *
        W.density 0 (b/2) s e (test F) p) :=
      (W.density_meas ht (test_meas hE)).mul (W.density_meas ht (test_meas hF))
    have h₁ : G * L = C⁻¹ * C⁻¹ * J := by
      refine hh.trans ?_
      rw [← lintegral_const_mul _ hj]
      exact lintegral_congr fun p => by ring
    have h₂ : Q.map (halves Z s e) (univ.pi fun l => E l ×ˢ F l) = O⁻¹ * L := by
      have hn : Measurable (fun z => ENNReal.ofReal (Real.exp (-U z)) *
          (cutTest s e E (outward Z z) * cutTest s e F (inward Z z))) :=
        hU.neg.exp.ennreal_ofReal.mul (((cutTest_meas hE).comp (outward_measurable Z)).mul
          ((cutTest_meas hF).comp (inward_measurable Z)))
      rw [Measure.map_apply hx hS,hQ,withDensity_apply _ (hx hS),← lintegral_indicator (hx hS),
        ← lintegral_const_mul _ hn]
      refine lintegral_congr fun z => ?_
      have hi := test_prod E F (fun _ => ENNReal.ofReal (Real.exp (-U z) / v)) (halves Z s e z)
      refine Eq.trans ?_ (hi.trans ?_)
      · by_cases hz : halves Z s e z ∈ univ.pi fun l => E l ×ˢ F l
        · have hz' : z ∈ halves Z s e ⁻¹' (univ.pi fun l => E l ×ˢ F l) := hz
          rw [indicator_of_mem hz,indicator_of_mem hz']
        · have hz' : z ∉ halves Z s e ⁻¹' (univ.pi fun l => E l ×ˢ F l) := hz
          rw [indicator_of_notMem hz,indicator_of_notMem hz']
      rw [ENNReal.ofReal_div_of_pos hv,div_eq_mul_inv]
      change _ * (cutTest s e E (outward Z z) * cutTest s e F (inward Z z)) = _
      unfold O
      ring
    rw [h₂,SlabTransfer.density,withDensity_apply _ hS]
    simp_rw [ENNReal.ofReal_div_of_pos hm,div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'),hp]
    change O⁻¹ * L = J * (ENNReal.ofReal (c^2 * (g*v)))⁻¹
    have h₃ : J = C * C * (G * L) := by
      rw [h₁,← mul_assoc,show C * C * (C⁻¹ * C⁻¹) = (C * C⁻¹) * (C * C⁻¹) by ring,
        ENNReal.mul_inv_cancel hC ENNReal.ofReal_ne_top,one_mul,one_mul]
    have h₄ : ENNReal.ofReal (c^2 * (g*v)) = C * C * G * O := by
      rw [pow_two,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hc.le,
        ENNReal.ofReal_mul hg.le,← mul_assoc]
    have hK : C * C * G ≠ 0 := mul_ne_zero (mul_ne_zero hC hC) hG
    have hK' : C * C * G ≠ ∞ := by unfold C G; finiteness
    rw [h₃,h₄,ENNReal.mul_inv (Or.inl hK) (Or.inl hK'),← mul_assoc (C*C) G L]
    calc
      _ = ((C*C*G) * (C*C*G)⁻¹) * (O⁻¹ * L) := by rw [ENNReal.mul_inv_cancel hK hK',one_mul]
      _ = _ := by ring
  apply ext_of_generate_finite (Products m) (products_generate m) (products_system m)
  · rintro _ ⟨S,hS,rfl⟩
    choose E hE F hF he using fun l => hS l (mem_univ l)
    rw [show S = fun l => E l ×ˢ F l from funext fun l => (he l).symm]
    exact hrect E F hE hF
  · have h := hrect (fun _ => univ) (fun _ => univ) (fun _ => .univ) (fun _ => .univ)
    simpa only [univ_prod_univ,pi_univ] using h

end Ordered.RingLoop.Paths
end
