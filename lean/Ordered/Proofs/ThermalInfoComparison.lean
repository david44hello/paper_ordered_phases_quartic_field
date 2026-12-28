-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalInfoSpin

/-! Information comparison on the finite graph. The crossed
logarithm is bounded above by the likelihood ratio minus one, whose
integral is zero under the product of the marginal laws. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalInfo
open Thermal FiniteParts ThermalTrace

open Real

variable {I S : Type} [Fintype I] [Fintype S] {m : ℕ}
  {D : Action I} {J : I → I → ℝ}

def Rect (D : Action I) (m : ℕ) (J : I → I → ℝ) : Prop :=
  ∀ x x' y y' : Slice I, (∀ i, x i ≤ x' i) → (∀ j, y j ≤ y' j) →
    log (D.p m (x',y')) + log (D.p m (x,y)) - log (D.p m (x',y)) - log (D.p m (x,y')) ≤
      ∑ i, ∑ j, J i j * (x' i - x i) * (y' j - y j)

def score (D : Action I) (m : ℕ) (J : I → I → ℝ) (x y : Slice I) :=
  (∑ i, ∑ j, J i j * x i * y j) - D.logRatio m (x,y)

theorem log_ratio (D : Action I) (m : ℕ) (x y) :
    D.logRatio m (x,y) = log (D.p m (x,y)) - (log (D.marginal m x) + log (D.marginal m y)) := by
  rw [Action.logRatio,log_div (D.p_pos _ _).ne'
    (mul_pos (D.marginal_pos _ _) (D.marginal_pos _ _)).ne',
    log_mul (D.marginal_pos _ _).ne' (D.marginal_pos _ _).ne']

theorem Rect.super (hr : Rect D m J) (x x' y y' : Slice I)
    (hx : ∀ i, x i ≤ x' i) (hy : ∀ j, y j ≤ y' j) :
    score D m J x' y + score D m J x y' ≤ score D m J x' y' + score D m J x y := by
  have h := supermodular_sub_log_of_rect_bound
    (logP := fun x y => log (D.p m (x,y))) hr x x' y y' hx hy
  dsimp only at h
  simp only [score,log_ratio]
  linarith

theorem info_test (D : Action I) (m : ℕ) :
    Integrable (D.logRatio m) (D.pairLaw m).toMeasure ∧
      (∫ p, D.logRatio m p ∂(D.pairLaw m).toMeasure) = D.info m := by
  let f := fun q => ENNReal.ofReal (D.p m q)
  have hf : Measurable f := (D.p_meas m).ennreal_ofReal
  have ht : ∀ᵐ q ∂volume, f q < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  change Integrable _ (volume.withDensity f) ∧
    (∫ p, D.logRatio m p ∂volume.withDensity f) = _
  rw [integrable_withDensity_iff_integrable_smul' hf ht,
    integral_withDensity_eq_integral_toReal_smul hf ht]
  simp only [f, ENNReal.toReal_ofReal (D.p_pos _ _).le,smul_eq_mul]
  exact ⟨D.info_int m,rfl⟩

theorem ratio_test (D : Action I) (m : ℕ) :
    Integrable (D.ratio m) (D.independent m) ∧ (∫ p, D.ratio m p ∂D.independent m) = 1 := by
  have he : (∫⁻ p, ENNReal.ofReal (D.ratio m p) ∂D.independent m) = 1 := by
    rw [← Measure.restrict_univ (μ := D.independent m),
      ← withDensity_apply _ MeasurableSet.univ, ← D.likelihood, measure_univ]
  have hn : 0 ≤ᵐ[D.independent m] D.ratio m := ae_of_all _ fun p => (D.ratio_pos m p).le
  have hi := (lintegral_ofReal_ne_top_iff_integrable (D.ratio_meas m).aestronglyMeasurable hn).mp
    (he.trans_ne ENNReal.one_ne_top)
  exact ⟨hi,by rw [integral_eq_lintegral_of_nonneg_ae hn hi.1,he,ENNReal.toReal_one]⟩

variable (Y Z : I → S)
def same (p : Spin S × Spin S) : Pair I := (p.1 ∘ Y,p.1 ∘ Z)
def crossed (p : Spin S × Spin S) : Pair I := (p.1 ∘ Y,p.2 ∘ Z)

def test (D : Action I) (m : ℕ) (J : I → I → ℝ) (p : Spin S × Spin S) :=
  (∑ i, ∑ j, J i j * (p.1 (Y i) * p.1 (Z j) - p.1 (Y i) * p.2 (Z j))) -
    D.logRatio m (same Y Z p) + (D.ratio m (crossed Y Z p) - 1)

omit [Fintype S] in
theorem majorizes (D : Action I) (m : ℕ) (J : I → I → ℝ) (p : Spin S × Spin S) :
    score D m J (p.1 ∘ Y) (p.1 ∘ Z) - score D m J (p.1 ∘ Y) (p.2 ∘ Z) ≤ test Y Z D m J p := by
  have h : D.logRatio m (crossed Y Z p) ≤ D.ratio m (crossed Y Z p) - 1 :=
    Real.log_le_sub_one_of_pos (D.ratio_pos _ _)
  simp only [score,test,same,crossed,Function.comp_apply,mul_sub,Finset.sum_sub_distrib,
    mul_assoc] at h ⊢
  linarith

variable {Q : Measure (Spin S)} [IsProbabilityMeasure Q]

omit [Fintype S] in
theorem observed_mp (h : Q.map (fun x => (x ∘ Y,x ∘ Z)) = (D.pairLaw m).toMeasure) :
    MeasurePreserving (same Y Z) (Q.prod Q) (D.pairLaw m).toMeasure ∧
    MeasurePreserving (crossed Y Z) (Q.prod Q) (D.independent m) := by
  have hy : Measurable (fun x : Spin S => x ∘ Y) := Measurable.of_eval fun i => measurable_pi_apply _
  have hz : Measurable (fun x : Spin S => x ∘ Z) := Measurable.of_eval fun i => measurable_pi_apply _
  refine ⟨(show MeasurePreserving _ Q (D.pairLaw m).toMeasure from
    ⟨hy.prodMk hz,h⟩).comp measurePreserving_fst,⟨(hy.comp measurable_fst).prodMk
      (hz.comp measurable_snd),?_⟩⟩
  rw [Action.independent,← h,Measure.fst_map_prodMk hy hz,Measure.snd_map_prodMk hy hz]
  exact (Measure.map_prod_map Q Q hy hz).symm

omit [Fintype S] in
theorem test_mean (h : Q.map (fun x => (x ∘ Y,x ∘ Z)) = (D.pairLaw m).toMeasure)
    (hs : ∀ i, MemLp (fun x => x i) 2 Q) (hz : ∀ i, (∫ x, x i ∂Q) = 0) (J : I → I → ℝ) :
    Integrable (test Y Z D m J) (Q.prod Q) ∧
    (∫ p, test Y Z D m J p ∂Q.prod Q) =
      (∑ i, ∑ j, J i j * ∫ x, x (Y i) * x (Z j) ∂Q) - D.info m := by
  obtain ⟨h₁,h₂⟩ := observed_mp Y Z h
  have hl := h₁.integrable_comp_of_integrable (info_test D m).1
  have hr := h₂.integrable_comp_of_integrable (ratio_test D m).1
  let F := fun i j (p : Spin S × Spin S) => p.1 (Y i) * p.1 (Z j) - p.1 (Y i) * p.2 (Z j)
  have hi (i j) : Integrable (F i j) (Q.prod Q) :=
    (((hs (Y i)).integrable_mul (hs (Z j))).comp_fst Q).sub
      (((hs (Y i)).integrable (by norm_num)).mul_prod ((hs (Z j)).integrable (by norm_num)))
  have he (i j) : (∫ p, F i j p ∂Q.prod Q) = ∫ x, x (Y i) * x (Z j) ∂Q := by
    have hxy : Integrable (fun x => x (Y i) * x (Z j)) Q :=
      (hs (Y i)).integrable_mul (hs (Z j))
    unfold F
    rw [integral_sub (hxy.comp_fst Q)
      (((hs (Y i)).integrable (by norm_num)).mul_prod ((hs (Z j)).integrable (by norm_num))),
      integral_fun_fst (fun x : Spin S => x (Y i) * x (Z j)),
      integral_prod_mul (fun x : Spin S => x (Y i)) (fun x : Spin S => x (Z j)),hz]
    simp
  have hi' (i) : Integrable (fun p => ∑ j, J i j * F i j p) (Q.prod Q) :=
    integrable_finsetSum _ fun j _ => (hi i j).const_mul _
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hi' i)
  refine ⟨(hsum.sub hl).add (hr.sub (integrable_const _)),?_⟩
  have il : (∫ p, D.logRatio m (same Y Z p) ∂Q.prod Q) = D.info m := by
    have hai : Integrable (D.logRatio m) ((Q.prod Q).map (same Y Z)) := h₁.map_eq.symm ▸ (info_test D m).1
    rw [← integral_map h₁.measurable.aemeasurable hai.1,h₁.map_eq,(info_test D m).2]
  have ir : (∫ p, D.ratio m (crossed Y Z p) ∂Q.prod Q) = 1 := by
    have hai : Integrable (D.ratio m) ((Q.prod Q).map (crossed Y Z)) := h₂.map_eq.symm ▸ (ratio_test D m).1
    rw [← integral_map h₂.measurable.aemeasurable hai.1,h₂.map_eq,(ratio_test D m).2]
  change (∫ p, (∑ i, ∑ j, J i j * F i j p) - D.logRatio m (same Y Z p) +
    (D.ratio m (crossed Y Z p) - 1) ∂Q.prod Q) = _
  simp only [Function.comp_def] at hl hr
  have hA : Integrable (fun p => (∑ i, ∑ j, J i j * F i j p) -
      D.logRatio m (same Y Z p)) (Q.prod Q) := hsum.sub hl
  have hB : Integrable (fun p => D.ratio m (crossed Y Z p) - 1) (Q.prod Q) :=
    hr.sub (integrable_const _)
  rw [integral_add hA hB,
    integral_sub hsum hl,integral_sub hr (integrable_const _),il,ir,
    integral_finsetSum _ (fun i _ => hi' i)]
  simp only [integral_const,probReal_univ,one_smul,sub_self,add_zero]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_finsetSum _ (fun j _ => (hi i j).const_mul (J i j))]
    simp_rw [integral_const_mul,he]

section Actual
variable [DecidableEq I] {N : ℕ} [NeZero N] {ε : ℝ}
  {w lam : I → ℝ} {L : I → I → ℝ}

/-- The rectangle comparison gives the information bound with the true
two-point function on the finite interacting circle. -/
theorem comparison (a : TimeAction N ε w lam L) (d r : I → ℝ) (s : ℝ)
    (hn : N = (m+1)+(m+1)) (hr : Rect (ofTime a d r s) m J) :
    (ofTime a d r s).info m ≤
      ∑ i, ∑ j, J i j * a.G d r s (0,i) (((m+1:ℕ):ZMod N),j) := by
  let D := ofTime a d r s
  let Y := fun i : I => ((0 : ZMod N),i)
  let Z := fun j : I => (((m+1:ℕ):ZMod N),j)
  have hq : (Gibbs.law a d r s).map (fun x => (x ∘ Y,x ∘ Z)) = (D.pairLaw m).toMeasure :=
    observed_eq a d r s hn
  obtain ⟨hi,he⟩ := test_mean Y Z hq (Gibbs.two a d r s) (Gibbs.mean_zero a d r s) J
  have hd := fun x => (Gibbs.pos a d r s x).le
  have hb := orbit_mean hd (Gibbs.meas a d r s) (Gibbs.law_eq a d r s) hi
    (orbit_pointwise (Gibbs.attractive a) (Gibbs.potential (ε := ε) (w := w)
      (lam := lam) d r s) hd (Gibbs.ferro a d r s) Y Z hr.super (majorizes Y Z D m J))
  rw [he] at hb
  simp_rw [Gibbs.second a d r s] at hb
  exact sub_nonneg.mp hb

end Actual
end Ordered.ThermalInfo
end
