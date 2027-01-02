-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSepFree
public import Ordered.Proofs.BulkMoment

/-! A law on a finite graph with a given free part is a ferromagnetic quartic Gibbs law. This gives its cut spins, their second and eighth moments, and the cut ratio of two laws on one graph. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open LatticeGibbs.Quartic

section Model
variable (L : Law) (J : Fin L.n → Fin L.n → ℝ)

/-- The quadratic and quartic coefficients in the convention of the Gibbs weight. -/
def sepQuad (i : Fin L.n) : ℝ := sepRow L.G.w J i + L.G.w i *
  (-12*L.k i*(L.rows i).γ + 2*L.b i + 96*L.k i^2*(L.rows i).j)
def sepQuart (i : Fin L.n) : ℝ := L.G.w i * L.k i
def sepConst : ℝ := ∑ i, L.G.w i * (3*L.k i*(L.rows i).γ^2 -
  (L.b i + 48*L.k i^2*(L.rows i).j)*(L.rows i).γ)
def sepGibbs : Measure (Fin L.n → ℝ) := gibbsMeasure (sepBond J) 0 (sepQuad L J) (sepQuart L)

variable {L J}

theorem sepQuart_pos (h : Free L.G J) (i : Fin L.n) : 0 < sepQuart L i :=
  mul_pos (h.positive i) (L.pos i)

theorem sepGibbs_prob (h : Free L.G J) : IsProbabilityMeasure (sepGibbs L J) :=
  isProbabilityMeasure_gibbsMeasure _ _ _ _ (sepQuart_pos h)

theorem sep_action (h : Free L.G J) (x : Fin L.n → ℝ) :
    sepWeight L.G.w J x * L.bare x =
      Real.exp (-sepConst L) * weight (sepBond J) 0 (sepQuad L J) (sepQuart L) x := by
  unfold sepWeight Law.bare weight
  rw [← Real.exp_add,← Real.exp_add,sep_quadratic h]
  congr 1
  unfold logWeight Curvature.localAction sepConst
  rw [← sub_eq_zero]
  have he : (∑ i, ((0:Fin L.n → ℝ) i * x i - sepRow L.G.w J i/2*x i^2 -
      (0:Fin L.n → ℝ) i*x i^4)) -
      (∑ i, L.G.w i * Curvature.localInteractionDensity (L.rows i) (L.k i) (L.b i) (x i)) +
      (∑ i, L.G.w i * (3*L.k i*(L.rows i).γ^2 -
        (L.b i + 48*L.k i^2*(L.rows i).j)*(L.rows i).γ)) -
      (∑ i, ((0:Fin L.n → ℝ) i * x i - sepQuad L J i/2*x i^2 - sepQuart L i*x i^4)) = 0 := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Curvature.localInteractionDensity,Curvature.wick4,Curvature.wick2,sepQuad,sepQuart,Pi.zero_apply]
    ring
  linear_combination he

/-- Integrals against the local Boltzmann factor are those of the Gibbs law. -/
theorem sep_model (h : Free L.G J) : ∃ c : ℝ, 0 < c ∧ ∀ F : (Fin L.n → ℝ) → ℝ,
    (∫ x, L.bare x * F x ∂L.G.μ) = c * ∫ x, F x ∂sepGibbs L J := by
  obtain ⟨z,hz,hF⟩ := sep_free h
  have hl := sepQuart_pos h
  have hZ := partitionFn_pos (sepBond J) 0 (sepQuad L J) (sepQuart L) hl
  refine ⟨z * (Real.exp (-sepConst L) * partitionFn (sepBond J) 0 (sepQuad L J) (sepQuart L)),
    by positivity,fun F => ?_⟩
  rw [hF,sepGibbs,integral_gibbsMeasure _ _ _ _ hl,gibbsMean]
  have he (x : Fin L.n → ℝ) : sepWeight L.G.w J x * (L.bare x * F x) =
      Real.exp (-sepConst L) * (weight (sepBond J) 0 (sepQuad L J) (sepQuart L) x * F x) := by
    rw [← mul_assoc,sep_action h,mul_assoc]
  simp_rw [he]
  rw [integral_const_mul]
  field_simp

theorem sep_second (h : Free L.G J) {b : ℝ} (hb : 0 ≤ b)
    (hr : ∀ i, 12*L.k i*(L.rows i).γ ≤ 2*L.b i + 96*L.k i^2*(L.rows i).j + 4*L.k i*b)
    (i : Fin L.n) : (∫ x, x i^2 ∂sepGibbs L J) ≤ 2*L.G.C i i + b := by
  have hd := Bulk.Pair.diagonal (sepBond_symm h) (sepBond_nonneg h) (sepQuart_pos h) h.positive
    (sep_resolvent h) hb (r := sepQuad L J) (fun a => by
      unfold sepQuad sepQuart sepRow
      have := mul_le_mul_of_nonneg_left (hr a) (h.positive a).le
      linarith) i
  simpa only [Bulk.Pair.G,sepGibbs,sq] using hd

theorem sep_eighth (h : Free L.G J) (i : Fin L.n) :
    Integrable (fun x => |x i|^8) (sepGibbs L J) ∧
      (∫ x, |x i|^8 ∂sepGibbs L J) ≤ 1792^4*(∫ x, x i^2 ∂sepGibbs L J)^4 := by
  have he (x : Fin L.n → ℝ) : |x i|^8 = x i^8 := (show Even 8 by decide).pow_abs _
  simp only [he]
  constructor
  · unfold sepGibbs
    simpa using integrable_coordProd (sepBond J) 0 (sepQuad L J) (sepQuart L) (sepQuart_pos h)
      (Finset.range 8) (fun _ => i)
  · rw [← mul_pow]
    exact Bulk.Four.eighth (sepBond J) (sepQuad L J) (sepQuart L) (sepBond_nonneg h)
      (sepQuart_pos h) i

/-- All spins of the graph are cut. -/
def sepSpins (h : Free L.G J) {ε V D : ℝ} (hV : (L.n:ℝ)*ε^3 ≤ V)
    (hD : ∀ i, (∫ x, x i^2 ∂sepGibbs L J) ≤ D/ε) : Spins L ε V 0 D where
  n := L.n
  eval x := x
  ν := sepGibbs L J
  prob := sepGibbs_prob h
  law s hs := by
    obtain ⟨c,hc,hF⟩ := sep_model h
    have := sepGibbs_prob h
    have h1 := hF (s.indicator fun _ => 1)
    have h2 := hF (fun _ => 1)
    have he : (fun x => L.bare x * s.indicator (fun _ => (1:ℝ)) x) = s.indicator L.bare := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [he,integral_indicator hs,integral_indicator hs] at h1
    simp only [mul_one,integral_const,probReal_univ,one_smul] at h2
    change _ = (∫ x in s, L.bare x ∂L.G.μ) / _
    rw [h1,h2]
    simp only [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
    field_simp
  count := hV
  diag i := ∫ x, x i^2 ∂sepGibbs L J
  free := hD
  pair i := by rw [sub_self,abs_zero]
  wick := sep_eighth h

theorem sep_partition (h : Free L.G J) : ∃ c : ℝ, 0 < c ∧
    ∀ {S : Set (Fin L.n → ℝ)}, MeasurableSet S → ∀ F : (Fin L.n → ℝ) → ℝ,
      (∫ x in S, L.boltz x * F x ∂L.G.μ) = c * ∫ x in S, F x ∂sepGibbs L J := by
  obtain ⟨c,hc,hF⟩ := sep_model h
  refine ⟨Real.exp L.logVac * c,by positivity,fun {S} hs F => ?_⟩
  have h1 := hF (S.indicator F)
  have he : (fun x => L.bare x * S.indicator F x) = S.indicator fun x => L.bare x * F x := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [he,integral_indicator hs,integral_indicator hs] at h1
  simp only [Law.boltz,mul_assoc]
  rw [integral_const_mul,h1]

end Model

section Ratio
variable {n : ℕ} {G : Collars.Grid (Fin n)} {hp : IsProbabilityMeasure G.μ}
  {rows : Bool → Fin n → Curvature.LocalRows} {k b : Bool → Fin n → ℝ} {pos : ∀ v i, 0 < k v i}
  {J : Fin n → Fin n → ℝ} {ε V D : ℝ}

/-- Two laws on the same free graph. -/
abbrev sepLaw (G : Collars.Grid (Fin n)) (hp : IsProbabilityMeasure G.μ)
    (rows : Bool → Fin n → Curvature.LocalRows) (k b : Bool → Fin n → ℝ)
    (pos : ∀ v i, 0 < k v i) (v : Bool) : Law := ⟨n,G,hp,rows v,k v,b v,pos v⟩

def sepPair (h : Free G J) (hV : (n:ℝ)*ε^3 ≤ V)
    (hD : ∀ v i, (∫ x, x i^2 ∂sepGibbs (sepLaw G hp rows k b pos v) J) ≤ D/ε) :
    Pair (sepLaw G hp rows k b pos) ε V 0 D :=
  ⟨fun v => sepSpins (L := sepLaw G hp rows k b pos v) h hV (hD v)⟩

/-- The cut ratio is the mean of the insertion in the normalized cut law of the base. -/
theorem sepPair_value (h : Free G J) (hV : (n:ℝ)*ε^3 ≤ V)
    (hD : ∀ v i, (∫ x, x i^2 ∂sepGibbs (sepLaw G hp rows k b pos v) J) ≤ D/ε)
    {F : (Fin n → ℝ) → ℝ}
    (hF : ∀ x, (sepLaw G hp rows k b pos true).boltz x =
      (sepLaw G hp rows k b pos false).boltz x * F x) :
    (sepPair h hV hD).value = ∫ x, F x ∂Surface.Split.normalized
      (sepGibbs (sepLaw G hp rows k b pos false) J) {x | ∀ i, |x i| ≤ ε⁻¹} := by
  obtain ⟨c,hc,hc'⟩ := sep_partition (L := sepLaw G hp rows k b pos false) h
  have hS : MeasurableSet {x : Fin n → ℝ | ∀ i, |x i| ≤ ε⁻¹} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have h1 : ((sepPair h hV hD).obs true).partition = c * ∫ x in {x : Fin n → ℝ | ∀ i, |x i| ≤ ε⁻¹},
      F x ∂sepGibbs (sepLaw G hp rows k b pos false) J :=
    (integral_congr_ae (ae_of_all _ fun z => hF z)).trans (hc' hS F)
  have h2 : (∫ _x in {x : Fin n → ℝ | ∀ i, |x i| ≤ ε⁻¹}, (1:ℝ)
      ∂sepGibbs (sepLaw G hp rows k b pos false) J) =
      (sepGibbs (sepLaw G hp rows k b pos false) J).real {x : Fin n → ℝ | ∀ i, |x i| ≤ ε⁻¹} := by
    rw [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
  have h0 : ((sepPair h hV hD).obs false).partition =
      c * (sepGibbs (sepLaw G hp rows k b pos false) J).real {x : Fin n → ℝ | ∀ i, |x i| ≤ ε⁻¹} := by
    rw [← h2]
    exact (integral_congr_ae (ae_of_all _ fun z => (mul_one _).symm)).trans (hc' hS fun _ => 1)
  exact (congrArg₂ (· / ·) h1 h0).trans ((mul_div_mul_left _ _ hc.ne').trans
    (Surface.Split.normalized_integral _ _ _).symm)

end Ratio

end Ordered.Profile.Built
end
