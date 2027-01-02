-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MarkovCost
public import Ordered.Proofs.WeakSlabs

/-! Section 24. Finite slab chains and changes of law.

The state spaces can vary with the slab. All the densities used in the
Markov comparison are real versions of Radon–Nikodym derivatives.
-/
@[expose] public section
noncomputable section
open MeasureTheory Function Filter InformationTheory
open scoped ENNReal

namespace Ordered.TiltedChain
open Markov PairEntropy

section Product
variable {n : ℕ} {X : Fin (n+1) → Type} [∀ j, MeasurableSpace (X j)]
  {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]
  {P : Measure (Path X)}

def adjacent (i : Fin n) (ω : Path X) : X i.castSucc × X i.succ :=
  (ω i.castSucc, ω i.succ)

theorem measurable_adjacent (i : Fin n) : Measurable (adjacent (X := X) i) :=
  (measurable_pi_apply _).prodMk (measurable_pi_apply _)

theorem map_adjacent (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : Fin n) : (Measure.pi μ).map (adjacent i) =
      (μ i.castSucc).prod (μ i.succ) := by
  have h : ProbabilityTheory.iIndepFun (fun j => eval (β := X) j) (Measure.pi μ) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hne : i.castSucc ≠ i.succ := by
    intro e
    have he := congrArg Fin.val e
    simp at he
  exact ((h.indepFun hne).map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    (measurable_pi_apply _).aemeasurable).trans
      (congrArg₂ Measure.prod (measurePreserving_eval μ i.castSucc).map_eq
        (measurePreserving_eval μ i.succ).map_eq)

theorem real_density {Y : Type} [MeasurableSpace Y] {S T : Measure Y}
    [IsFiniteMeasure S] [IsFiniteMeasure T] (ha : S ≪ T) :
    S = T.withDensity (fun y => ENNReal.ofReal (rnRatio T S y)) := by
  refine (Measure.withDensity_rnDeriv_eq _ _ ha).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [Measure.rnDeriv_ne_top S T] with y hy
  exact (ENNReal.ofReal_toReal hy).symm

theorem marginal_ac (ha : P ≪ Measure.pi μ) (j : Fin (n+1)) :
    P.map (eval j) ≪ μ j :=
  (measurePreserving_eval μ j).map_eq ▸ ha.map (measurable_pi_apply j)

theorem adjacent_ac (ha : P ≪ Measure.pi μ) (i : Fin n) :
    P.map (adjacent i) ≪ (μ i.castSucc).prod (μ i.succ) :=
  map_adjacent μ i ▸ ha.map (measurable_adjacent i)

/-- The actual law on the product determines all densities, without any
conditional independence requirement on the law. -/
def densities [IsFiniteMeasure P] (ha : P ≪ Measure.pi μ) : Densities P μ where
  f := rnRatio (Measure.pi μ) P
  p j := rnRatio (μ j) (P.map (eval j))
  g i := rnRatio ((μ i.castSucc).prod (μ i.succ)) (P.map (adjacent i))
  mf := measurable_rnRatio _ _
  mp _ := measurable_rnRatio _ _
  mg _ := measurable_rnRatio _ _
  nf _ := ENNReal.toReal_nonneg
  np _ _ := ENNReal.toReal_nonneg
  ng _ _ := ENNReal.toReal_nonneg
  joint := real_density ha
  marginal j := real_density (marginal_ac ha j)
  pair i := real_density (adjacent_ac ha i)

end Product

section Pullback
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem ratio_pos (ha : P ≪ Q) : ∀ᵐ ω ∂P, 0 < rnRatio Q P ω := by
  filter_upwards [Measure.rnDeriv_pos ha, ha.ae_le (Measure.rnDeriv_ne_top P Q)]
    with ω h₁ h₂
  exact ENNReal.toReal_pos h₁.ne' h₂

theorem ratio_inv (ha : P ≪ Q) : rnRatio P Q =ᵐ[P] fun ω => (rnRatio Q P ω)⁻¹ := by
  filter_upwards [Measure.inv_rnDeriv ha] with ω h
  simp only [rnRatio, ← h, Pi.inv_apply, ENNReal.toReal_inv]

private theorem change_mass (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {u : Ω → ℝ} (hu : Measurable u) :
    (∫⁻ ω, ENNReal.ofReal (rnRatio P Q ω * u ω) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (u ω) ∂P.withDensity (Q.rnDeriv P) := by
  rw [lintegral_withDensity_eq_lintegral_mul P (Measure.measurable_rnDeriv Q P)
    hu.ennreal_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_ne_top Q P] with ω hω
  rw [rnRatio, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω]
  rfl

/-- Pull a comparison back from the retained slabs. The factors change
from the full tilt to the reference, then from the projected reference
to the projected tilt. This works even when the tilt sees the gaps. -/
theorem lift_unit {x : Ω → Y} (hx : Measurable x) (ha : P ≪ Q)
    {u : Y → ℝ} (hu : Measurable u) (h : UnitMass (P.map x) u) :
    UnitMass P (fun ω => rnRatio P Q ω *
      (rnRatio (Q.map x) (P.map x) (x ω) * u (x ω))) := by
  have : IsProbabilityMeasure (P.map x) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map x) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  let v := fun y => rnRatio (Q.map x) (P.map x) y * u y
  have hv : Measurable v := (measurable_rnRatio _ _).mul hu
  have h₀ : ∀ᵐ y ∂P.map x, 0 < v y := by
    filter_upwards [ratio_pos (ha.map hx), h.pos] with y h₁ h₂ using mul_pos h₁ h₂
  refine UnitMass.of_lintegral ?_
    ((measurable_rnRatio _ _).mul (hv.comp hx)).aemeasurable ?_
  · filter_upwards [(UnitMass.of_measure ha (by simp)).pos,
      ae_of_ae_map hx.aemeasurable h₀] with ω h₁ h₂ using mul_pos h₁ h₂
  refine (change_mass P Q (hv.comp hx)).trans_le ?_
  refine (lintegral_mono' (Measure.withDensity_rnDeriv_le Q P) le_rfl).trans ?_
  change (∫⁻ ω, ENNReal.ofReal (v (x ω)) ∂Q) ≤ 1
  refine (lintegral_map hv.ennreal_ofReal hx).symm.trans_le ?_
  refine (change_mass (Q.map x) (P.map x) hu).trans_le ?_
  rw [Measure.withDensity_rnDeriv_eq _ _ (ha.map hx),
    ← ofReal_integral_eq_lintegral_ofReal h.integrable (h.pos.mono fun _ hy => hy.le)]
  exact ENNReal.ofReal_le_one.mpr h.bound

end Pullback

variable {n : ℕ} {X : Fin (n+1) → Type} [∀ j, MeasurableSpace (X j)]
  {μ : ∀ j, Measure (X j)}
  {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω}

/-- Weights after conversion of the independent slab bases to probabilities.
Only the endpoint vectors need square integrability. -/
structure Weights (μ : ∀ j, Measure (X j)) where
  A : X 0 → ℝ
  B : X (Fin.last n) → ℝ
  L : ∀ i : Fin n, X i.castSucc × X i.succ → ℝ
  mA : Measurable A
  mB : Measurable B
  mL : ∀ i, Measurable (L i)
  nA : ∀ᵐ x ∂μ 0, 0 ≤ A x
  nB : ∀ᵐ x ∂μ (Fin.last n), 0 ≤ B x
  nL : ∀ i, ∀ᵐ u ∂(μ i.castSucc).prod (μ i.succ), 0 ≤ L i u
  iA : Integrable (fun x => A x ^ 2) (μ 0)
  iB : Integrable (fun x => B x ^ 2) (μ (Fin.last n))
  boundA : (∫ x, A x ^ 2 ∂μ 0) ≤ 1
  boundB : (∫ x, B x ^ 2 ∂μ (Fin.last n)) ≤ 1

namespace Weights
variable (W : Weights μ)

def weight (ω : Path X) :=
  W.A (ω 0) * (∏ i : Fin n, W.L i (adjacent i ω)) * W.B (ω (Fin.last n))

def pdf (z : ℝ) (ω : Path X) := W.weight ω / z

theorem measurable_weight : Measurable W.weight :=
  ((W.mA.comp (measurable_pi_apply _)).mul
    (Finset.measurable_fun_prod _ fun i _ => (W.mL i).comp (measurable_adjacent i))).mul
      (W.mB.comp (measurable_pi_apply _))

theorem measurable_pdf (z : ℝ) : Measurable (W.pdf z) :=
  W.measurable_weight.div_const z

variable [∀ j, IsProbabilityMeasure (μ j)]

theorem nonneg :
    ∀ᵐ ω ∂Measure.pi μ, 0 ≤ W.A (ω 0) ∧ 0 ≤ W.B (ω (Fin.last n)) ∧
      ∀ i, 0 ≤ W.L i (adjacent i ω) := by
  refine ((measurePreserving_eval μ 0).quasiMeasurePreserving.ae W.nA).and
    (((measurePreserving_eval μ _).quasiMeasurePreserving.ae W.nB).and (ae_all_iff.mpr ?_))
  intro i
  apply ae_of_ae_map (p := fun u => 0 ≤ W.L i u) (measurable_adjacent i).aemeasurable
  rw [map_adjacent]
  exact W.nL i

theorem weight_nonneg : ∀ᵐ ω ∂Measure.pi μ, 0 ≤ W.weight ω := by
  filter_upwards [W.nonneg] with ω h
  exact mul_nonneg (mul_nonneg h.1 (Finset.prod_nonneg fun i _ => h.2.2 i)) h.2.1

theorem pdf_nonneg {z : ℝ} (hz : 0 < z) : ∀ᵐ ω ∂Measure.pi μ, 0 ≤ W.pdf z ω :=
  W.weight_nonneg.mono fun _ h => div_nonneg h hz.le

end Weights

/-- The normalized finite chain identity on the retained slabs. The map
`x` may forget all variables outside those slabs. On the canonical space
one takes `x = id`. -/
structure Realization (Q : Measure Ω) (μ : ∀ j, Measure (X j)) where
  W : Weights μ
  z : ℝ
  positive : 0 < z
  x : Ω → Path X
  mx : Measurable x
  law : Q.map x = (Measure.pi μ).withDensity (fun ω => ENNReal.ofReal (W.pdf z ω))

namespace Realization
variable (S : Realization Q μ)

theorem ac : Q.map S.x ≪ Measure.pi μ := by
  rw [S.law]
  exact withDensity_absolutelyContinuous _ _

theorem tilted_ac (ha : P ≪ Q) : P.map S.x ≪ Measure.pi μ :=
  (ha.map S.mx).trans S.ac

theorem pdf_pos (ha : P ≪ Q) :
    ∀ᵐ ω ∂P, 0 < S.W.pdf S.z (S.x ω) :=
  ha.ae_le (positive_density S.mx (S.W.measurable_pdf S.z) S.law)

variable [∀ j, IsProbabilityMeasure (μ j)]

/-- A vanishing endpoint or kernel has zero weight, including after
any absolutely continuous change of law. -/
theorem factors_pos (ha : P ≪ Q) :
    ∀ᵐ y ∂P.map S.x, 0 < S.W.A (y 0) ∧ 0 < S.W.B (y (Fin.last n)) ∧
      ∀ i, 0 < S.W.L i (adjacent i y) := by
  have h₀ : ∀ᵐ y ∂P.map S.x, 0 < S.W.pdf S.z y := by
    apply (ha.map S.mx).ae_le
    exact positive_density (x := id) measurable_id (S.W.measurable_pdf S.z)
      (Measure.map_id.trans S.law)
  filter_upwards [h₀, (S.tilted_ac ha).ae_le S.W.nonneg] with y hp h
  have hn : S.W.weight y ≠ 0 := (div_ne_zero_iff.mp hp.ne').1
  unfold Weights.weight at hn
  obtain ⟨hab,hb⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨ha',hl⟩ := mul_ne_zero_iff.mp hab
  exact ⟨lt_of_le_of_ne h.1 ha'.symm, lt_of_le_of_ne h.2.1 hb.symm,
    fun i => lt_of_le_of_ne (h.2.2 i)
      ((Finset.prod_ne_zero_iff.mp hl) i (Finset.mem_univ i)).symm⟩

def coord (j : Fin (n+1)) (ω : Ω) := S.x ω j

omit [∀ j, IsProbabilityMeasure (μ j)] in
theorem measurable_coord (j : Fin (n+1)) : Measurable (S.coord j) :=
  (measurable_pi_apply _).comp S.mx

def A (ω : Ω) := S.W.A (S.coord 0 ω)
def B (ω : Ω) := S.W.B (S.coord (Fin.last n) ω)
def L (i : Fin n) (ω : Ω) := S.W.L i (adjacent i (S.x ω))

variable [IsProbabilityMeasure P]

def d (ha : P ≪ Q) : Densities (P.map S.x) μ := densities (S.tilted_ac ha)

theorem marginal (ha : P ≪ Q) (j : Fin (n+1)) :
    P.map (S.coord j) = (μ j).withDensity (fun x => ENNReal.ofReal ((S.d ha).p j x)) := by
  rw [← (S.d ha).marginal, Measure.map_map (measurable_pi_apply _) S.mx]
  rfl

theorem pairLaw (ha : P ≪ Q) (i : Fin n) :
    P.map (fun ω => (S.coord i.castSucc ω, S.coord i.succ ω)) =
      ((μ i.castSucc).prod (μ i.succ)).withDensity
        (fun u => ENNReal.ofReal ((S.d ha).g i u)) := by
  rw [← (S.d ha).pair, Measure.map_map
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) S.mx]
  rfl

def p (ha : P ≪ Q) (j : Fin (n+1)) := (S.d ha).singles j ∘ S.x
def pair (ha : P ≪ Q) (i : Fin n) := (S.d ha).adjacent i ∘ S.x

theorem edge_support (ha : P ≪ Q) (i : Fin n) :
    ∀ᵐ ω ∂P, 0 < (S.d ha).p i.castSucc (S.coord i.castSucc ω) ∧
      0 < S.W.L i (S.coord i.castSucc ω, S.coord i.succ ω) ∧
      0 < (S.d ha).p i.succ (S.coord i.succ ω) := by
  filter_upwards [ae_of_ae_map S.mx.aemeasurable (S.factors_pos ha),
    ae_of_ae_map S.mx.aemeasurable (S.d ha).positive] with ω h₁ h₂
  exact ⟨h₂.2.1 _, h₁.2.2 i, h₂.2.1 _⟩

/-- The denominator on the full sample space retains the likelihood of
all observations, including any not determined by the retained slabs. -/
def f (P : Measure Ω) (ω : Ω) := S.W.pdf S.z (S.x ω) * rnRatio Q P ω

theorem first (ha : P ≪ Q) : UnitMass P (endpointRatio S.A (S.p ha 0)) := by
  have : IsProbabilityMeasure (P.map S.x) :=
    (Measure.isProbabilityMeasure_map_iff S.mx.aemeasurable).mpr inferInstance
  have hpos : ∀ᵐ u ∂(P.map S.x).map (eval 0), S.W.A u ≠ 0 := by
    apply (ae_map_iff (measurable_pi_apply _).aemeasurable
      (measurableSet_eq_fun S.W.mA measurable_const).compl).mpr
    exact (S.factors_pos ha).mono fun _ h => h.1.ne'
  exact ((S.d ha).endpoint 0 S.W.A S.W.iA hpos S.W.boundA).comp S.mx.aemeasurable

theorem last (ha : P ≪ Q) :
    UnitMass P (endpointRatio S.B (S.p ha (Fin.last n))) := by
  have : IsProbabilityMeasure (P.map S.x) :=
    (Measure.isProbabilityMeasure_map_iff S.mx.aemeasurable).mpr inferInstance
  have hpos : ∀ᵐ u ∂(P.map S.x).map (eval (Fin.last n)), S.W.B u ≠ 0 := by
    apply (ae_map_iff (measurable_pi_apply _).aemeasurable
      (measurableSet_eq_fun S.W.mB measurable_const).compl).mpr
    exact (S.factors_pos ha).mono fun _ h => h.2.1.ne'
  exact ((S.d ha).endpoint _ S.W.B S.W.iB hpos S.W.boundB).comp S.mx.aemeasurable

variable [IsProbabilityMeasure Q]

theorem support (ha : P ≪ Q) :
    ∀ᵐ ω ∂P, 0 < S.f P ω ∧ 0 ≤ S.A ω ∧ 0 ≤ S.B ω ∧
      (∀ j, 0 < S.p ha j ω) ∧ ∀ i, 0 < S.pair ha i ω := by
  filter_upwards [S.pdf_pos ha, ratio_pos ha,
    ae_of_ae_map S.mx.aemeasurable (S.factors_pos ha),
    ae_of_ae_map S.mx.aemeasurable (S.d ha).positive] with ω h₁ h₂ h₃ h₄
  exact ⟨mul_pos h₁ h₂, h₃.1.le, h₃.2.1.le, h₄.2⟩

omit [∀ j, IsProbabilityMeasure (μ j)] in
theorem reference (ha : P ≪ Q) :
    referenceRatio S.z (S.f P) S.A S.B S.L =ᵐ[P] rnRatio P Q := by
  filter_upwards [S.pdf_pos ha, ratio_inv ha] with ω h₁ h₂
  change S.W.pdf S.z (S.x ω) / (S.W.pdf S.z (S.x ω) * rnRatio Q P ω) = _
  rw [h₂, ← div_div, div_self h₁.ne', one_div]

theorem projected_ratio (ha : P ≪ Q) :
    rnRatio (Q.map S.x) (P.map S.x) =ᵐ[P.map S.x]
      fun y => (S.d ha).f y / S.W.pdf S.z y :=
  (ha.map S.mx).ae_eq (rnRatio_of_densities (S.W.measurable_pdf S.z).aemeasurable
    (S.d ha).mf.aemeasurable (S.W.pdf_nonneg S.positive) (ae_of_all _ (S.d ha).nf)
      S.law (S.d ha).joint)

/-- The Markov comparison is built on the product. The likelihood
correction in `lift_unit` cancels its joint density when pulled back. -/
theorem markov (ha : P ≪ Q) :
    UnitMass P (markovRatio (S.f P) (S.p ha) (S.pair ha)) := by
  have : IsProbabilityMeasure (P.map S.x) :=
    (Measure.isProbabilityMeasure_map_iff S.mx.aemeasurable).mpr inferInstance
  let D := S.d ha
  have hm : Measurable (markovRatio D.f D.singles D.adjacent) :=
    D.measurable_density.div D.mf
  refine (lift_unit S.mx ha hm D.unit).congr ?_
  filter_upwards [ae_of_ae_map S.mx.aemeasurable (S.projected_ratio ha),
    ae_of_ae_map S.mx.aemeasurable D.positive, ratio_inv ha] with ω h₁ h₂ h₃
  change rnRatio P Q ω * (rnRatio (Q.map S.x) (P.map S.x) (S.x ω) *
    (D.density (S.x ω) / D.f (S.x ω))) =
      D.density (S.x ω) / (S.W.pdf S.z (S.x ω) * rnRatio Q P ω)
  change rnRatio (Q.map S.x) (P.map S.x) (S.x ω) = D.f (S.x ω) / _ at h₁
  rw [h₁, h₃]
  have hf : D.f (S.x ω) ≠ 0 := h₂.1.ne'
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  calc
    _ = (D.f (S.x ω) * (D.f (S.x ω))⁻¹) *
        (D.density (S.x ω) * ((S.W.pdf S.z (S.x ω))⁻¹ * (rnRatio Q P ω)⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hf, one_mul]

omit [∀ j, IsProbabilityMeasure (μ j)] in
theorem finite (hk : klDiv P Q ≠ ∞) :
    Integrable (Z (referenceRatio S.z (S.f P) S.A S.B S.L)) P := by
  obtain ⟨ha, hi⟩ := klDiv_ne_top_iff.mp hk
  exact ((integrable_Z_rnRatio_iff ha).mpr hi).congr
    ((S.reference ha).symm.fun_comp Real.log)

omit [∀ j, IsProbabilityMeasure (μ j)] in
theorem entropy (ha : P ≪ Q) :
    D P (Z (referenceRatio S.z (S.f P) S.A S.B S.L)) = (klDiv P Q).toReal := by
  rw [← D_rnRatio_eq_klDiv ha]
  exact congrArg Neg.neg (integral_congr_ae ((S.reference ha).fun_comp Real.log))

variable {α t : ℝ} {F : Fin (n+1) → Ω → ℝ} {s M : Fin n → ℝ}

/-- The only operator input is one edge for each actual pair of tilted
marginals. The reference law and the tilt need not have identical support. -/
def data (hk : klDiv P Q ≠ ∞) (hF : ∀ j, MemLp (F j) 2 P)
    (he : ∀ i, Chain.Edge P α t
      (pairRatio (S.p (klDiv_ne_top_iff.mp hk).1) (S.pair (klDiv_ne_top_iff.mp hk).1) S.L i)
      (phase t F i) (s i) (M i)) : Chain.Data P n α t S.z where
  f := S.f P
  A := S.A
  B := S.B
  p := S.p (klDiv_ne_top_iff.mp hk).1
  pair := S.pair (klDiv_ne_top_iff.mp hk).1
  L := S.L
  F := F
  s := s
  M := M
  positive := S.positive
  support := S.support (klDiv_ne_top_iff.mp hk).1
  finite := S.finite hk
  markov := S.markov (klDiv_ne_top_iff.mp hk).1
  first := S.first (klDiv_ne_top_iff.mp hk).1
  last := S.last (klDiv_ne_top_iff.mp hk).1
  square := hF
  edge := he

theorem data_entropy (hk : klDiv P Q ≠ ∞) (hF : ∀ j, MemLp (F j) 2 P)
    (he : ∀ i, Chain.Edge P α t
      (pairRatio (S.p (klDiv_ne_top_iff.mp hk).1) (S.pair (klDiv_ne_top_iff.mp hk).1) S.L i)
      (phase t F i) (s i) (M i)) :
    (S.data hk hF he).entropy = (klDiv P Q).toReal :=
  S.entropy (klDiv_ne_top_iff.mp hk).1

end Realization

section Tilt
open QuarticField WeakSlabs
variable [∀ j, IsProbabilityMeasure (μ j)]
  {r : RingLaw} {c : E} {a : O} {R b H t : ℝ}
  {F : ℕ → Field → ℝ} {w : Field → ℝ}

theorem cost_of_mass {z K : ℝ} (hz : Real.exp (-K) ≤ z) : -Real.log z ≤ K := by
  have h := Real.log_le_log (Real.exp_pos _) hz
  rw [Real.log_exp] at h
  exact neg_le.mp h

/-- One ring count in `WeakSlabs.Transfer`. The functions `G` used to
build the edges can be slab-coordinate versions of the physical tests.
Their agreement with the tests is required only under the tilted law. -/
theorem Realization.transfer (S : Realization r.law.toMeasure μ)
    (hz : -Real.log S.z ≤ b * R^2) (hF : CylinderSlabs c R n F)
    (hw : Weight (annulus c R) H w) (hp : 0 < r.eval w)
    (hk : klDiv (r.tilt hw hp).toMeasure r.law.toMeasure ≠ ∞)
    (G : Fin (n+1) → r.Ω → ℝ)
    (hG : ∀ j, G j =ᵐ[(r.tilt hw hp).toMeasure] F j.val ∘ r.lift)
    (he : ∀ i : Fin n, ∃ M, Chain.Edge (r.tilt hw hp).toMeasure (angle n) t
      (pairRatio (S.p (klDiv_ne_top_iff.mp hk).1) (S.pair (klDiv_ne_top_iff.mp hk).1) S.L i)
      (phase t G i)
      (∫ ω, sineTest c a t F i.val (r.lift ω) ∂(r.tilt hw hp).toMeasure) M) :
    let ν := (r.tilt hw hp).toMeasure
    ∃ (z : ℝ) (d : Chain.Data ν n (angle n) t z),
      -Real.log z ≤ b * R^2 ∧
      d.entropy = (klDiv ν r.law.toMeasure).toReal ∧
      (∀ i : Fin n, d.s i = ∫ ω, sineTest c a t F i.val (r.lift ω) ∂ν) ∧
      ∀ j : Fin (n+1), d.F j =ᵐ[ν] F j.val ∘ r.lift := by
  choose M hM using he
  have hi (j : Fin (n+1)) : MemLp (G j) 2 (r.tilt hw hp).toMeasure := by
    obtain ⟨hc, C, hC⟩ := hF j.val (Nat.le_of_lt_succ j.isLt)
    refine MemLp.ae_eq (hG j).symm ?_
    exact MemLp.of_bound (hc.measurable.comp r.measurable).aestronglyMeasurable C
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hC _))
  exact ⟨S.z, S.data hk hi hM, hz, S.data_entropy hk hi hM, fun _ => rfl, hG⟩

end Tilt

section Canonical
variable (W : Weights μ) {z : ℝ}

/-- The unnormalized path measure of Section 24. -/
def Weights.Λ : Measure (Path X) :=
  (Measure.pi μ).withDensity (fun y => ENNReal.ofReal (W.weight y))

theorem Weights.normalized (hz : 0 < z) :
    (Measure.pi μ).withDensity (fun y => ENNReal.ofReal (W.pdf z y)) =
      (ENNReal.ofReal z)⁻¹ • W.Λ := by
  unfold Weights.Λ
  rw [← withDensity_smul _ W.measurable_weight.ennreal_ofReal]
  congr 1
  funext y
  rw [Weights.pdf, ENNReal.ofReal_div_of_pos hz, div_eq_mul_inv, Pi.smul_apply,
    smul_eq_mul, mul_comm]

/-- The mass is forced by the normalized density and the probability
of the full reference law. -/
theorem Realization.mass [IsProbabilityMeasure Q] (S : Realization Q μ) :
    S.W.Λ Set.univ = ENNReal.ofReal S.z := by
  have h : ENNReal.ofReal S.z • Q.map S.x = S.W.Λ := by
    rw [S.law, S.W.normalized S.positive, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr S.positive).ne' ENNReal.ofReal_ne_top,
      one_smul]
  rw [← h, smul_apply, Measure.map_apply S.mx MeasurableSet.univ]
  simp

/-- Start with the total mass of the explicit product. This constructs
the reference probability without any further joint law input. -/
def Weights.referenceLaw (hz : 0 < z) (hm : W.Λ Set.univ = ENNReal.ofReal z) :
    ProbabilityMeasure (Path X) :=
  ⟨(Measure.pi μ).withDensity (fun y => ENNReal.ofReal (W.pdf z y)), by
    constructor
    rw [W.normalized hz, smul_apply, hm, smul_eq_mul, mul_comm,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hz).ne' ENNReal.ofReal_ne_top]⟩

def Weights.canonical (hz : 0 < z) (hm : W.Λ Set.univ = ENNReal.ofReal z) :
    Realization (W.referenceLaw hz hm).toMeasure μ where
  W := W
  z := z
  positive := hz
  x := id
  mx := measurable_id
  law := Measure.map_id

variable [∀ j, IsProbabilityMeasure (μ j)]
  {T : Measure (Path X)} [IsProbabilityMeasure T]

/-- On the canonical product, the denominator used in `Chain.Data` is
the actual derivative of the tilted law against the independent bases,
even on parts of the product where the reference density vanishes. -/
theorem Weights.canonical_density (hz : 0 < z) (hm : W.Λ Set.univ = ENNReal.ofReal z)
    (ha : T ≪ (W.referenceLaw hz hm).toMeasure) :
    (W.canonical hz hm).f T =ᵐ[Measure.pi μ] rnRatio (Measure.pi μ) T := by
  have hr : (W.referenceLaw hz hm).toMeasure.rnDeriv (Measure.pi μ) =ᵐ[Measure.pi μ]
      fun y => ENNReal.ofReal (W.pdf z y) :=
    Measure.rnDeriv_withDensity _ (W.measurable_pdf z).ennreal_ofReal
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := Measure.pi μ) ha, hr, W.pdf_nonneg hz]
    with y hy hq hn
  change W.pdf z y * (T.rnDeriv (W.referenceLaw hz hm).toMeasure y).toReal =
    (T.rnDeriv (Measure.pi μ) y).toReal
  rw [← hy, Pi.mul_apply, hq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hn, mul_comm]

theorem Weights.canonical_joint (hz : 0 < z) (hm : W.Λ Set.univ = ENNReal.ofReal z)
    (ha : T ≪ (W.referenceLaw hz hm).toMeasure) :
    T = (Measure.pi μ).withDensity (fun y => ENNReal.ofReal ((W.canonical hz hm).f T y)) := by
  have h : (W.referenceLaw hz hm).toMeasure ≪ Measure.pi μ :=
    withDensity_absolutelyContinuous _ _
  exact (real_density (ha.trans h)).trans
    (withDensity_congr_ae ((W.canonical_density hz hm ha).symm.fun_comp ENNReal.ofReal))

end Canonical

end Ordered.TiltedChain
end
