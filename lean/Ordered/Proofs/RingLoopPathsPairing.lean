-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopPathsEnds
public import Ordered.Proofs.RingLoopPathsTwin
public import Ordered.Proofs.SewnPath

/-! Section 23. Two independent copies of the retained paths, weighted by
the collar functions and the doubled gap kernels, sew the two end
densities at both ends. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace Ordered.RingLoop.Paths
open MeridianApprox.FreeIntervals RingModes RingModes.Noise SlabTransfer SewnPath
open OU (Rate State History)

variable {n : ℕ} {R b : ℝ} {P : Model n R b} (W : Weights P)
  {m : ℕ} {s e : Fin (m+1) → ℝ} {a d : ℝ}

abbrev Two := Skeleton × Skeleton

def readAt (t : ℝ) (y : Two) : State × State := (value y.1 t,value y.2 t)

theorem readAt_meas (t : ℝ) : Measurable (readAt t) :=
  ((value_at t).comp measurable_fst).prodMk ((value_at t).comp measurable_snd)

def test (E : Fin (m+1) → Set Skeleton) (l : Fin (m+1)) : Skeleton → ℝ≥0∞ := (E l).indicator 1

theorem test_meas {E : Fin (m+1) → Set Skeleton} (hE : ∀ l, MeasurableSet (E l)) (l : Fin (m+1)) :
    Measurable (test E l) := measurable_one.indicator (hE l)

theorem test_le (E : Fin (m+1) → Set Skeleton) (l : Fin (m+1)) (y : Skeleton) : test E l y ≤ 1 := by
  by_cases h : y ∈ E l <;> simp [test,h]

theorem test_prod (E F : Fin (m+1) → Set Skeleton) (f : (Fin (m+1) → Two) → ℝ≥0∞)
    (y : Fin (m+1) → Two) :
    (univ.pi fun l => E l ×ˢ F l).indicator f y =
      f y * ((∏ l, test E l (y l).1) * ∏ l, test F l (y l).2) := by
  by_cases h : y ∈ univ.pi fun l => E l ×ˢ F l
  · have hh (l) : y l ∈ E l ×ˢ F l := h l (mem_univ l)
    rw [indicator_of_mem h,Finset.prod_eq_one fun l _ => by simp [test,(hh l).1],
      Finset.prod_eq_one fun l _ => by simp [test,(hh l).2],mul_one,mul_one]
  · rw [indicator_of_notMem h]
    simp only [Set.mem_pi,mem_univ,forall_const,not_forall] at h
    obtain ⟨l,hl⟩ := h
    by_cases hx : (y l).1 ∈ E l
    · have hy : (y l).2 ∉ F l := fun hy => hl ⟨hx,hy⟩
      rw [Finset.prod_eq_zero (f := fun l => test F l (y l).2) (Finset.mem_univ l)
        (by simp [test,hy]),mul_zero,mul_zero]
    · rw [Finset.prod_eq_zero (f := fun l => test E l (y l).1) (Finset.mem_univ l)
        (by simp [test,hx]),zero_mul,mul_zero]

namespace Weights

def double (s e : ℝ) : Measure Two := (W.piece s e).prod (W.piece s e)

/-- The sewn integrand on two families of retained paths. -/
def sewn (a d : ℝ) (s e : Fin (m+1) → ℝ) (E F : Fin (m+1) → Set Skeleton)
    (q : (Fin (m+1) → Skeleton) × (Fin (m+1) → Skeleton)) : ℝ≥0∞ :=
  fold OU.μ (W.k a (s 0)) (value (q.1 0) (s 0),value (q.2 0) (s 0)) *
    (W.edges s e q.1 * W.edges s e q.2) *
    fold OU.μ (W.k (e (Fin.last m)) d ∘ Prod.swap)
      (value (q.1 (Fin.last m)) (e (Fin.last m)),value (q.2 (Fin.last m)) (e (Fin.last m))) *
    ((∏ l, test E l (q.1 l)) * ∏ l, test F l (q.2 l))

variable {E F : Fin (m+1) → Set Skeleton}

theorem sewn_meas (hE : ∀ l, MeasurableSet (E l)) (hF : ∀ l, MeasurableSet (F l)) :
    Measurable (W.sewn a d s e E F) := by
  have hv (l : Fin (m+1)) (t : ℝ) : Measurable
      (fun q : (Fin (m+1) → Skeleton) × (Fin (m+1) → Skeleton) => (value (q.1 l) t,value (q.2 l) t)) :=
    ((value_at t).comp ((measurable_pi_apply l).comp measurable_fst)).prodMk
      ((value_at t).comp ((measurable_pi_apply l).comp measurable_snd))
  refine Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) ?_) (Measurable.mul ?_ ?_)
  · exact (fold_meas (W.kernel _ _)).comp (hv _ _)
  · exact (W.edges_meas.comp measurable_fst).mul (W.edges_meas.comp measurable_snd)
  · exact (fold_meas ((W.kernel _ _).comp measurable_swap)).comp (hv _ _)
  · exact Finset.measurable_fun_prod _ fun l _ => (test_meas hE l).comp
      ((measurable_pi_apply l).comp measurable_fst)
  · exact Finset.measurable_fun_prod _ fun l _ => (test_meas hF l).comp
      ((measurable_pi_apply l).comp measurable_snd)

theorem density_pair (h : Times s e) (hE : ∀ l, MeasurableSet (E l))
    (hF : ∀ l, MeasurableSet (F l)) :
    (∫⁻ p, W.density a d s e (test E) p * W.density a d s e (test F) p ∂OU.μ.prod OU.μ) =
      ∫⁻ q, W.sewn a d s e E F q ∂(Measure.pi (fun l => W.piece (s l) (e l))).prod
        (Measure.pi (fun l => W.piece (s l) (e l))) := by
  have hfin : ∀ l, IsFiniteMeasure (W.piece (s l) (e l)) := fun l => W.piece_finite (h.slab l)
  let L := Fin (m+1) → Skeleton
  let τ : Measure L := Measure.pi (fun l => W.piece (s l) (e l))
  let Q := fun (E : Fin (m+1) → Set Skeleton) (p : State × State) (y : L) =>
    ENNReal.ofReal (W.k a (s 0) (p.1,value (y 0) (s 0))) *
      W.onPieces s e (test E) (fun x => ENNReal.ofReal (W.k (e (Fin.last m)) d (x,p.2))) y
  have hQ (E : Fin (m+1) → Set Skeleton) (hE : ∀ l, MeasurableSet (E l)) :
      Measurable (Function.uncurry (Q E)) := W.density_joint (test_meas hE)
  have h₁ (p : State × State) : W.density a d s e (test E) p * W.density a d s e (test F) p =
      ∫⁻ q : L × L, Q E p q.1 * Q F p q.2 ∂τ.prod τ :=
    (lintegral_prod_mul ((hQ E hE).comp (measurable_const.prodMk measurable_id)).aemeasurable
      ((hQ F hF).comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
  have hm : Measurable (Function.uncurry fun (p : State × State) (q : L × L) =>
      Q E p q.1 * Q F p q.2) :=
    ((hQ E hE).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((hQ F hF).comp (measurable_fst.prodMk measurable_snd.snd))
  simp_rw [h₁]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun q => ?_
  let u := fun z : State => ENNReal.ofReal (W.k a (s 0) (z,value (q.1 0) (s 0))) *
    ENNReal.ofReal (W.k a (s 0) (z,value (q.2 0) (s 0)))
  let v := fun w : State =>
    ENNReal.ofReal (W.k (e (Fin.last m)) d (value (q.1 (Fin.last m)) (e (Fin.last m)),w)) *
    ENNReal.ofReal (W.k (e (Fin.last m)) d (value (q.2 (Fin.last m)) (e (Fin.last m)),w))
  have hu : Measurable u :=
    ((W.kernel _ _).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal.mul
      ((W.kernel _ _).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hv : Measurable v :=
    ((W.kernel _ _).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.mul
      ((W.kernel _ _).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  let c := W.edges s e q.1 * W.edges s e q.2 *
    ((∏ l, test E l (q.1 l)) * ∏ l, test F l (q.2 l))
  have h₂ (p : State × State) : Q E p q.1 * Q F p q.2 = c * (u p.1 * v p.2) := by
    simp only [Q,c,u,v,onPieces]
    ring
  simp_rw [h₂]
  have huv : Measurable (fun p : State × State => u p.1 * v p.2) :=
    (hu.comp measurable_fst).mul (hv.comp measurable_snd)
  rw [lintegral_const_mul _ huv,
    lintegral_prod_mul hu.aemeasurable hv.aemeasurable]
  change c * (fold OU.μ (W.k a (s 0)) (value (q.1 0) (s 0),value (q.2 0) (s 0)) *
    fold OU.μ (W.k (e (Fin.last m)) d ∘ Prod.swap)
      (value (q.1 (Fin.last m)) (e (Fin.last m)),value (q.2 (Fin.last m)) (e (Fin.last m)))) = _
  unfold c sewn
  ring

/-- The joint weight of two copies on a product of events. -/
theorem pairing (h : Times s e) {A B : H (OU.μ.prod OU.μ)}
    (hA : amp A =ᵐ[OU.μ.prod OU.μ] fold OU.μ (W.k a (s 0)))
    (hB : amp B =ᵐ[OU.μ.prod OU.μ] fold OU.μ (W.k (e (Fin.last m)) d ∘ Prod.swap))
    (hi : (W.double (s 0) (e 0)).map (readAt (s 0)) ≪ OU.μ.prod OU.μ)
    (hj : (W.double (s (Fin.last m)) (e (Fin.last m))).map (readAt (e (Fin.last m))) ≪
      OU.μ.prod OU.μ)
    (hE : ∀ l, MeasurableSet (E l)) (hF : ∀ l, MeasurableSet (F l)) :
    (∫⁻ y in univ.pi fun l => E l ×ˢ F l, ENNReal.ofReal
      (SewnPath.weight (Y := fun _ => Two) (fun l => readAt (s l)) (fun l => readAt (e l)) A B
        (fun l => twin (W.k (e l.castSucc) (s l.succ)) (W.k (e l.castSucc) (s l.succ))) y)
        ∂Measure.pi fun l => W.double (s l) (e l)) =
      ∫⁻ p, W.density a d s e (test E) p * W.density a d s e (test F) p ∂OU.μ.prod OU.μ := by
  have hfin : ∀ l, IsFiniteMeasure (W.piece (s l) (e l)) := fun l => W.piece_finite (h.slab l)
  have hfin' : ∀ l, IsFiniteMeasure (W.double (s l) (e l)) := fun l => by unfold double; infer_instance
  have hq (l : Fin (m+1)) : QuasiMeasurePreserving (fun y : Fin (m+1) → Two => y l)
      (Measure.pi fun l => W.double (s l) (e l)) (W.double (s l) (e l)) :=
    Measure.quasiMeasurePreserving_eval _ l
  have h₁ := (QuasiMeasurePreserving.comp ⟨(readAt_meas _).aemeasurable,hi⟩ (hq 0)).ae_eq_comp hA
  have h₂ := (QuasiMeasurePreserving.comp ⟨(readAt_meas _).aemeasurable,hj⟩ (hq (Fin.last m))).ae_eq_comp hB
  have hs : MeasurableSet (univ.pi fun l => E l ×ˢ F l) :=
    MeasurableSet.univ_pi fun l => (hE l).prod (hF l)
  rw [W.density_pair h hE hF,← lintegral_indicator hs]
  have ht := (measurePreserving_arrowProdEquivProdArrow Skeleton Skeleton (Fin (m+1))
    (fun l => W.piece (s l) (e l)) (fun l => W.piece (s l) (e l))).lintegral_comp
      (W.sewn_meas (a := a) (d := d) (s := s) (e := e) hE hF)
  refine Eq.trans (lintegral_congr_ae ?_) ht
  filter_upwards [h₁,h₂] with y h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  rw [test_prod]
  have hw : ENNReal.ofReal (SewnPath.weight (Y := fun _ => Two) (fun l => readAt (s l))
      (fun l => readAt (e l)) A B
      (fun l => twin (W.k (e l.castSucc) (s l.succ)) (W.k (e l.castSucc) (s l.succ))) y) =
      amp A (readAt (s 0) (y 0)) * (W.edges s e (fun l => (y l).1) * W.edges s e (fun l => (y l).2)) *
        amp B (readAt (e (Fin.last m)) (y (Fin.last m))) := by
    have hn (l : Fin m) (p) : 0 ≤ twin (W.k (e l.castSucc) (s l.succ))
        (W.k (e l.castSucc) (s l.succ)) p := mul_nonneg (W.nonneg _ _ _) (W.nonneg _ _ _)
    rw [SewnPath.weight,ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun l _ => hn l _)),ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_prod_of_nonneg (fun l _ => hn l _)]
    unfold edges
    rw [← Finset.prod_mul_distrib]
    simp only [twin,readAt,ENNReal.ofReal_mul (W.nonneg _ _ _)]
    rfl
  rw [hw,h₁,h₂]
  rfl

end Weights

end Ordered.RingLoop.Paths
end
