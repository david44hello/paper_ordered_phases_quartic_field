-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatTight

/-! The resolvent at a large spectral parameter is the mass-one resolvent of a slower graph. Uniform bounds from integrable to square integrable and from square integrable to bounded functions. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real Ordered.Thermal
open scoped Topology ENNReal
namespace Ordered.Charts.RingHeat

section Slow
variable {ι : Type*} (G : Mesh ι) (q : ℝ)

/-- Divide all conductances by q. -/
def slow : Mesh ι where
  w := G.w
  c i j := G.c i j/q

variable {G q}

theorem slow_valid (h : G.Valid) (hq : 0 < q) : (slow G q).Valid where
  pos := h.pos
  symm i j := by change G.c j i/q = G.c i j/q; rw [h.symm]
  nonneg i j := div_nonneg (h.nonneg i j) hq.le

variable [Fintype ι]

theorem slow_lap (u : ι → ℝ) (i : ι) : (slow G q).lap u i = G.lap u i/q := by
  simp only [Mesh.lap, slow, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_right_comm _ _ _

theorem slow_energy (u : ι → ℝ) : (slow G q).energy u = G.energy u/q := by
  simp only [Mesh.energy, Mesh.form, slow, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem slow_flow (hq : 0 < q) (t : ℝ) : (slow G q).flow (q*t) = G.flow t := by
  unfold Mesh.flow
  congr 1
  ext u i
  change (q*t) * (slow G q).generator u i = t * G.generator u i
  rw [Mesh.generator_apply, Mesh.generator_apply, slow_lap]
  field_simp

theorem slow_nash (h : G.Valid) {C : ℝ} (hC : 0 ≤ C) (hn : G.Nash C) (hq : 1 ≤ q) :
    (slow G q).Nash (C*q^3) := by
  intro v
  have h1 := hn v
  have h2 := h.energy_nn v
  have h3 := sq_nn h v
  have h4 : 0 < q := by linarith
  rw [slow_energy]
  change G.L2sq v^5 ≤ C*q^3*G.L1 v^4*(G.energy v/q + G.L2sq v)^3
  have h5 : G.energy v + G.L2sq v ≤ q*(G.energy v/q + G.L2sq v) := by
    rw [mul_add, mul_div_cancel₀ _ h4.ne']
    linarith [le_mul_of_one_le_left h3 hq]
  have h6 : 0 ≤ G.L1 v := h.mass_nn fun _ => abs_nonneg _
  calc _ ≤ C*G.L1 v^4*(G.energy v + G.L2sq v)^3 := h1
    _ ≤ C*G.L1 v^4*(q*(G.energy v/q + G.L2sq v))^3 := by gcongr
    _ = _ := by ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The same cells carry the slower graph. -/
def slowCells (Q : Cells μ G) (q : ℝ) : Cells μ (slow G q) where
  site := Q.site
  density := Q.density
  measurable := Q.measurable
  mass := Q.mass

theorem slow_heat [IsFiniteMeasure μ] (Q : Cells μ G) (hq : 0 < q) (t : ℝ) :
    heatOp (slowCells Q q) (q*t) = heatOp Q t := by
  unfold heatOp
  rw [slow_flow hq]
  rfl

end Slow

section Bounds
variable {ι : Type*} [Fintype ι] {G : Mesh ι}

/-- Square of the resolvent norm between integrable, square integrable and bounded functions. -/
def rowConstant (A : ℝ) := 1 + 24*(3*A)^((5:ℝ)/3)

theorem row_square [DecidableEq ι] (h : G.Valid) {A : ℝ}
    (hp : MarkovHeatSemigroup G.w G.matrix G.kernel A) (i : ι) :
    ∑ j, G.w j * h.C i j^2 ≤ rowConstant A := by
  have h1 := freeResolvent_row_L8_3 hp le_rfl i
  have h2 := freeResolvent_row_sum hp one_pos i
  rw [h.free_eq hp] at h1 h2
  rw [div_one] at h2
  refine le_trans ?_ (add_le_add h2.le h1)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h3 : 0 ≤ h.C i j := by
    rw [← h.free_eq hp]
    exact freeResolvent_nonneg hp i j
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.pos j).le
  rcases le_total (h.C i j) 1 with h4 | h4
  · have := rpow_nonneg h3 ((8:ℝ)/3)
    nlinarith
  · have : h.C i j^2 ≤ h.C i j^((8:ℝ)/3) := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le h4 (by norm_num)
    linarith

theorem solve_sup (h : G.Valid) {S : ℝ} (hS : ∀ i, ∑ j, G.w j * h.C i j^2 ≤ S)
    (u : ι → ℝ) (i : ι) : (solve h u i)^2 ≤ S * G.L2sq u := by
  rw [solve_apply, h.represent]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √(G.w j) * h.C i j)
    (fun j => √(G.w j) * u j)
  have e1 : (∑ j, G.w j * h.C i j * u j) = ∑ j, √(G.w j) * h.C i j * (√(G.w j) * u j) :=
    Finset.sum_congr rfl fun j _ => by
      rw [mul_mul_mul_comm, mul_self_sqrt (h.pos j).le]; ring
  simp only [mul_pow, sq_sqrt (h.pos _).le] at h1
  rw [e1]
  exact h1.trans (mul_le_mul_of_nonneg_right (hS i) (sq_nn h u))

theorem solve_one_two (h : G.Valid) {S : ℝ} (hS : ∀ i, ∑ j, G.w j * h.C i j^2 ≤ S)
    (u : ι → ℝ) : G.L2sq (solve h u) ≤ S * G.L1 u^2 := by
  have h1 (i : ι) : (solve h u i)^2 ≤ G.L1 u * ∑ j, G.w j * |u j| * h.C i j^2 := by
    rw [solve_apply, h.represent]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √(G.w j * |u j|))
      (fun j => √(G.w j * |u j|) * |h.C i j|)
    have hn (j : ι) : 0 ≤ G.w j * |u j| := mul_nonneg (h.pos j).le (abs_nonneg _)
    simp only [mul_pow, sq_sqrt (hn _), sq_abs] at h2
    refine le_trans ?_ h2
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [← mul_assoc, mul_self_sqrt (hn j), abs_mul, abs_mul, abs_of_pos (h.pos j)]
    ring
  have hL : 0 ≤ G.L1 u := h.mass_nn fun _ => abs_nonneg _
  calc _ ≤ ∑ i, G.w i * (G.L1 u * ∑ j, G.w j * |u j| * h.C i j^2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (h.pos i).le
    _ = G.L1 u * ∑ j, G.w j * |u j| * ∑ i, G.w i * h.C j i^2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [← h.C_symm i j]
        ring
    _ ≤ G.L1 u * ∑ j, G.w j * |u j| * S := by
        gcongr with j
        · exact mul_nonneg (h.pos j).le (abs_nonneg _)
        · exact hS j
    _ = _ := by
        rw [← Finset.sum_mul]
        change G.L1 u * (G.L1 u * S) = _
        ring

/-- Supremum bound of the flow. -/
theorem flow_sup (h : G.Valid) {t B : ℝ} (hB : ∀ i, G.kernel (t+t) i i ≤ B) (u : ι → ℝ)
    (i : ι) : (G.flow t u i)^2 ≤ B * G.L2sq u := by
  rw [← h.kernel_action t u i]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √(G.w j) * G.kernel t i j)
    (fun j => √(G.w j) * u j)
  have e1 : kAct G.w (G.kernel t) u i =
      ∑ j, √(G.w j) * G.kernel t i j * (√(G.w j) * u j) :=
    Finset.sum_congr rfl fun j _ => by
      rw [mul_mul_mul_comm, mul_self_sqrt (h.pos j).le]; ring
  simp only [mul_pow, sq_sqrt (h.pos _).le] at h1
  rw [e1]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nn h u))
  refine le_trans (le_of_eq ?_) (hB i)
  rw [← h.kernel_semi]
  exact Finset.sum_congr rfl fun j _ => by rw [h.kernel_symm t j i]; ring

end Bounds

section Family
variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) (q : ℝ)

abbrev slowMesh (p : Counts) := slow (ringMesh P hℓ hT p) q
abbrev slowSite (p : Counts) := slowCells (ringCells P hℓ hT p) q

variable {q}

theorem slowValid (hq : 1 ≤ q) (p : Counts) : (slowMesh P hℓ hT q p).Valid :=
  slow_valid (ringValid P hℓ hT p) (by linarith)

theorem chart_pos : 0 < Physical.chartNash := by
  have h := Latitude.product_pos
  unfold Physical.chartNash; positivity

theorem slow_rows (hq : 1 ≤ q) : ∃ S : ℝ, 0 < S ∧ ∀ p : Counts, ∀ i,
    ∑ j, (slowMesh P hℓ hT q p).w j * (slowValid P hℓ hT hq p).C i j^2 ≤ S := by
  classical
  have hq0 : 0 < q := by linarith
  have hc := chart_pos
  refine ⟨rowConstant (8*√(Physical.chartNash*q^3)), by unfold rowConstant; positivity, fun p i => ?_⟩
  have hn := P.chart_nash p.2.1 (m := p.1.2.1) (N := p.1.2.2)
    (fun x => (P.smoothFactor ℓ hℓ hT).f (P.instant x.1)) (fun _ => P.smooth_bounds hℓ hT _)
  exact row_square _ ((slowValid P hℓ hT hq p).markov (by positivity)
    (slow_nash (ringValid P hℓ hT p) hc.le hn hq)) i

/-- The resolvents and the positive-time heat operators have a common approximation. -/
theorem resolvent_tight (hq : 1 ≤ q) :
    Tight fine fun p => solveOp (slowSite P hℓ hT q p) (slowValid P hℓ hT hq p) := by
  obtain ⟨S,hS,hr⟩ := slow_rows P hℓ hT hq
  have hq0 : 0 < q := by linarith
  exact tight_of_bounds P hℓ hT (fun p => solve (slowValid P hℓ hT hq p)) (C := q) (S := √S)
    hq0.le (sqrt_nonneg _) (fun p u => by
      have h := (solve_energy (slowValid P hℓ hT hq p) u).2
      rw [slow_energy, div_le_iff₀ hq0, mul_comm] at h
      exact h) (fun p u i => by
      rw [sq_sqrt hS.le]
      exact solve_sup (slowValid P hℓ hT hq p) (hr p) u i)

theorem heat_tight {t : ℝ} (ht : 0 < t) :
    Tight fine fun p => heatOp (ringCells P hℓ hT p) t := by
  classical
  let B := Physical.heatConstant * (1 + (t+t)^(-(3:ℝ)/2))
  have hB : 0 < B := by have := Physical.heatConstant_pos; unfold B; positivity
  refine tight_of_bounds P hℓ hT (fun p => (ringMesh P hℓ hT p).flow t) (C := 1/(2*t)) (S := √B)
    (by positivity) (sqrt_nonneg _) (fun p u => ?_) (fun p u i => ?_)
  · have h := flow_energy (ringValid P hℓ hT p) u ht
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact h
  · rw [sq_sqrt hB.le]
    exact flow_sup (ringValid P hℓ hT p) (fun i =>
      (P.chart_heat hℓ hT p.2.1 p.1.2.1 p.1.2.2).heat_bound _ (by positivity) i i) u i

end Family

end Ordered.Charts.RingHeat
end
