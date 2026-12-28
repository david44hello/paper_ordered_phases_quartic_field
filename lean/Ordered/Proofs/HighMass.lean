-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Inputs.HighMass

/-! Compare atomic and extended cylinder expectations in the growing-volume
limit. No identification of their random variables pointwise is needed. -/
@[expose] public section
noncomputable section
open QuarticField MeasureTheory Filter Set
open scoped Topology
namespace Ordered
namespace HighMass

variable {P Q ν : State} {F : Field → ℝ} {J : ℕ → ProbabilityMeasure (Field × Field)}

theorem observable (h : IncreasingCylinder F) : ContinuousObservable F := by
  obtain ⟨n,f,g,_,_,hs,⟨C,hC⟩,rfl⟩ := h
  refine ⟨hs.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply _),
    ⟨C,fun X => (hC _).1⟩,?_⟩
  intro X Y hx hy he
  exact (hs.continuous.tendsto _).comp
    (tendsto_pi_nhds.mpr fun i => Average.tendsto_eval hx hy he (f i))

theorem moved (g : O) (h : E) (hf : IncreasingCylinder F) :
    IncreasingCylinder (F ∘ act g h) := by
  obtain ⟨n,f,G,hn,hmono,hs,hb,rfl⟩ := hf
  exact ⟨n,fun i => pull g h (f i),G,fun i x => hn i (move g h x),hmono,hs,hb,rfl⟩

theorem coupled (hf : IncreasingCylinder F)
    (he : ∀ f : Test,
        (∀ n, Integrable (fun x => |x.1 f - x.2 f|) (J n).toMeasure) ∧
        Tendsto (fun n => ∫ x, |x.1 f - x.2 f| ∂(J n).toMeasure) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ x, F x.1 ∂(J n).toMeasure) - ∫ x, F x.2 ∂(J n).toMeasure)
      atTop (𝓝 0) := by
  have integrable (n : ℕ) (π : Field × Field → Field) (hπ : Measurable π) :
      Integrable (F ∘ π) (J n).toMeasure :=
    (hf.integrable ((J n).map π)).comp_measurable hπ
  have hi := fun n => integrable n Prod.fst measurable_fst
  have hj := fun n => integrable n Prod.snd measurable_snd
  obtain ⟨k,f,g,_,_,hs,⟨C,hC⟩,rfl⟩ := hf
  let L := C.toNNReal
  have hl : LipschitzWith L g :=
    lipschitzWith_of_nnNorm_fderiv_le (hs.differentiable (by simp))
      fun x => NNReal.coe_le_coe.mp ((hC x).2.trans (Real.le_coe_toNNReal _))
  let d (i : Fin k) (x : Field × Field) := |x.1 (f i) - x.2 (f i)|
  have hb (x : Field × Field) :
      ‖g (fun i => x.1 (f i)) - g (fun i => x.2 (f i))‖ ≤ (L:ℝ) * ∑ i, d i x := by
    refine (hl.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    have hn : 0 ≤ ∑ i, d i x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    apply (pi_norm_le_iff_of_nonneg hn).mpr
    intro i
    exact Finset.single_le_sum (f := fun j => d j x) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have ht : Tendsto (fun n => (L:ℝ) * ∑ i, ∫ x, d i x ∂(J n).toMeasure) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ (fun i _ => (he (f i)).2)).const_mul (L:ℝ)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  have hu : ∀ i ∈ Finset.univ, Integrable (d i) (J n).toMeasure := fun i _ => (he (f i)).1 n
  have ha := norm_integral_le_of_norm_le
    ((integrable_finsetSum _ hu).const_mul (L:ℝ)) (ae_of_all _ hb)
  rw [integral_const_mul,integral_finsetSum _ hu] at ha
  simpa only [Function.comp_apply] using
    (show ‖(∫ x, ((fun X : Field => g (fun i => X (f i))) ∘ Prod.fst) x ∂(J n).toMeasure) -
      ∫ x, ((fun X : Field => g (fun i => X (f i))) ∘ Prod.snd) x ∂(J n).toMeasure‖ ≤ _
      from by rw [← integral_sub (hi n) (hj n)]; exact ha)

theorem euclidean_of_tests (hp : FieldLaw P) (hν : Euclidean ν)
    (h : ∀ F, IncreasingCylinder F → expectation P F = expectation ν F) :
    Euclidean P := by
  intro g u
  apply Orthants.determines _ _ (Transport.fieldLaw_act g u hp) hp
  intro F hf
  have he (R : State) : expectation (R.map (act g u)) F = expectation R (F ∘ act g u) :=
    integral_map (measurable_act g u).aemeasurable (observable hf).1.aestronglyMeasurable
  rw [he,h _ (moved g u hf),← he,hν,h F hf]

end HighMass

theorem high_phase {p : Parameters} (ht : TorusInputs p) (hpw : PeroniWeber p) : Across.High p := by
  filter_upwards [ht.expanding,hpw] with m hg hp
  obtain ⟨L,P,σ,hc,hd,hbox,hP,hσ,hlim⟩ := hg
  obtain ⟨ν,J,hν,hfst,he,hf⟩ := hp
  have hrot : Euclidean P := by
    apply HighMass.euclidean_of_tests hP.1.1 hν
    intro F hF
    have hs := (HighMass.coupled hF he).add (hf F hF)
    simp only [sub_add_cancel,zero_add] at hs
    have hm (n : ℕ) : (∫ x, F x.1 ∂(J n).toMeasure) =
        expectation (growing (atMass p m) n) F := by
      rw [← hfst n,expectation,ProbabilityMeasure.toMeasure_map,
        integral_map measurable_fst.aemeasurable (HighMass.observable hF).1.aestronglyMeasurable]
    simp_rw [hm] at hs
    exact tendsto_nhds_unique (hlim.2.2 F (HighMass.observable hF)) (hs.comp hσ.tendsto_atTop)
  obtain ⟨s,_,hk⟩ := hc
  exact ⟨s,⟨P,L,hP,hbox,hd,hk,hrot⟩⟩

/-- Section 2, arbitrary mass, with the fixed-volume and high-mass inputs
stated separately. -/
theorem euclidean_covariance {p : Parameters} {K : Specification} {lo hi : State}
    (pub : Goel p K lo hi) (tori : TorusInputs p) (pw : PeroniWeber p) :
    Covariant p K :=
  Across.covariance_of_high pub tori.fixed (high_phase tori pw)

end Ordered
end
