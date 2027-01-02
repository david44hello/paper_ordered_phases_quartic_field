-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarFoldRows

/-! The scalar shift on the folded graph, test minus base. The three corrected rows converge at almost every point of the zone and are bounded, so the shift converges to the integral of the flat density. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts Curvature Collars Pressure QuarticField Annular FiniteParts.Flux

section Core
variable (P : Charts.Physical) {v : E} (a : Motion.Axes v) (S : P.HeatFamily (factor P))

/-- The limiting density in the metric volume. -/
def scalarFold_density {b : ℝ} (hb : 0 < b) (x₀ : ℝ) (d H T : Coordinates → ℝ) (z : Coordinates) : ℝ :=
  scalarFold_term P.lam P.mu P.R hb x₀ (P.clock z) (d z) (H z) (T z)

variable (D : Bool → Coordinates → ℝ) in
/-- The values of the two regular rows. -/
def scalarFold_H (x : Coordinates) : ℝ :=
  if h : ∃ L, Tendsto (fun η => common4 P a S η x - yuk4 (P.profile (P.clock x)*η) -
    4*D (P.arc x) x*yuk3 (P.profile (P.clock x)*η)) (𝓝[>] 0) (𝓝 L) then h.choose else 0

def scalarFold_T (x : Coordinates) : ℝ :=
  if h : ∃ L, Tendsto (fun η => yukTri (P.profile (P.clock x)*η) - commonTri P a S η x) (𝓝[>] 0) (𝓝 L)
    then h.choose else 0

theorem scalarFold_term_limit {lam mu R b : ℝ} (hb : 0 < b) {y t δ h q : ℕ → ℝ} {x₀ u D H T : ℝ}
    (hr : 0 < ratio (ramp R hb) x₀ u) (hy : Tendsto y atTop (𝓝 x₀)) (ht : Tendsto t atTop (𝓝 u))
    (hd : Tendsto δ atTop (𝓝 D)) (hh : Tendsto h atTop (𝓝 H)) (hq : Tendsto q atTop (𝓝 T)) :
    Tendsto (fun i => scalarFold_term lam mu R hb (y i) (t i) (δ i) (h i) (q i)) atTop
      (𝓝 (scalarFold_term lam mu R hb x₀ u D H T)) := by
  let U := ramp R hb
  have hρ : Tendsto (fun i => ratio U (y i) (t i)) atTop (𝓝 (ratio U x₀ u)) := by
    have hp : Tendsto (fun i => profile R (t i)) atTop (𝓝 (profile R u)) :=
      ((continuous_profile R).tendsto u).comp ht
    have hχ : Tendsto (fun i => U.χ (t i)) atTop (𝓝 (U.χ u)) := (U.continuous.tendsto u).comp ht
    exact (hp.add (hχ.mul (hy.sub hp))).div hp (show 0 < profile R u from Real.exp_pos _).ne'
  have hF : Tendsto (fun i => dFlat lam mu (ratio U (y i) (t i))) atTop (𝓝 (dFlat lam mu (ratio U x₀ u))) := by
    unfold dFlat
    exact ((tendsto_const_nhds.add ((hρ.pow 2).mul_const _)).sub
      ((hρ.const_mul _).mul (tendsto_const_nhds.sub hρ))).sub
      (((hρ.pow 2).const_mul _).mul (hρ.log hr.ne'))
  have key {k g : ℕ → ℝ} {k₀ g₀ : ℝ} (hk : Tendsto k atTop (𝓝 k₀)) (hg : Tendsto g atTop (𝓝 g₀)) :
      Tendsto (fun i => amount (k i) (g i) (δ i) (h i) (q i)) atTop (𝓝 (amount k₀ g₀ D H T)) := by
    unfold amount
    exact ((((hk.const_mul _).mul (hd.pow 2)).sub (hg.mul hd)).add
      (((hk.pow 2).const_mul _).mul hh)).add (((hk.pow 3).const_mul _).mul hq)
  exact (key (hρ.const_mul lam) (hF.div_const 2)).sub (key tendsto_const_nhds tendsto_const_nhds)

theorem scalarFold_term_bound (lam mu R : ℝ) {b : ℝ} (hb : 0 < b) (hR : 0 < R) (B : ℝ) : ∃ M : ℝ, ∀ y ∈ Icc (1:ℝ) 5,
    ∀ t ∈ Icc 0 (period R), ∀ δ h q : ℝ, |δ| ≤ B → |h| ≤ B → |q| ≤ B →
      |scalarFold_term lam mu R hb y t δ h q| ≤ M := by
  have hc : ContinuousOn (dFlat lam mu) (Icc (1/5) 5) := by
    unfold dFlat
    have hl : ContinuousOn Real.log (Icc (1/5:ℝ) 5) :=
      Real.continuousOn_log.mono fun x hx => ((by norm_num : (0:ℝ) < 1/5).trans_le hx.1).ne'
    fun_prop
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let k := |lam| * 5
  let A := 3*k*B^2 + |D| * B + 12*k^2*B + 288*k^3*B
  refine ⟨A+A,fun y hy t ht δ h q hδ hh hq => ?_⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans hδ
  have key {ρ : ℝ} (hρ : ρ ∈ Icc (1/5:ℝ) 5) : |amount (lam*ρ) (dFlat lam mu ρ/2) δ h q| ≤ A := by
    have h1 : |lam*ρ| ≤ k := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hρ.1],hρ.2⟩) (abs_nonneg _)
    have h2 : |dFlat lam mu ρ/2| ≤ |D| := by
      have h3 := (hD ρ hρ).trans (le_abs_self D)
      rw [Real.norm_eq_abs] at h3
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [abs_nonneg (dFlat lam mu ρ)]
    have hk : 0 ≤ k := by positivity
    unfold amount
    have e1 : |-3*(lam*ρ)*δ^2| ≤ 3*k*B^2 := by
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 3),abs_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num))
        (pow_le_pow_left₀ (abs_nonneg _) hδ 2) (by positivity) (by positivity)
    have e2 : |dFlat lam mu ρ/2*δ| ≤ |D| * B := by
      rw [abs_mul]; exact mul_le_mul h2 hδ (abs_nonneg _) (abs_nonneg _)
    have e3 : |12*(lam*ρ)^2*h| ≤ 12*k^2*B := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 12),abs_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 2) (by norm_num))
        hh (abs_nonneg _) (by positivity)
    have e4 : |288*(lam*ρ)^3*q| ≤ 288*k^3*B := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 288),abs_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 3) (by norm_num))
        hq (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add e1 e2)) e3)) e4)
  exact (abs_sub _ _).trans (add_le_add (key (ratio_mem (ramp R hb) hR hy ht))
    (key ⟨by norm_num,by norm_num⟩))

variable {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {c A₀ : ℝ}
    (Y : ∀ i, P.Folded a (factor P) (n i) c)
    (hY : ∀ i, Thermal.MarkovHeatSemigroup (Y i).G.w (Y i).G.matrix (Y i).G.kernel A₀)
    (hop : ∀ t > 0, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ i,
      (((Y i).cells.embedded t).diff (S.kernel t)).Small (P.coordMeasure (factor P)) (δ i))
include hn hY hop

/-- The graph Green functions converge strongly on pairs. -/
theorem scalarFold_strong : Strong ((P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))) 2
    (Cells.kernel (fun i => (Y i).cells) fun i => (Y i).valid.C) (P.resolvent S) := by
  have hs (t : ℝ) (ht : 0 < t) : Strong ((P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))) 2
      (Cells.kernel (fun i => (Y i).cells) fun i => (Y i).G.kernel t) (S.kernel t).val := by
    obtain ⟨δ,h1,h2⟩ := hop (t/2) (half_pos ht)
    have h3 := (Cells.kernel_limit (fun i => (Y i).cells) (fun i => (Y i).valid) hY
      (fun i => (Charts.Physical.cubic_folded_mass (Y i)).le)
      (fun x => by simp only [(Y _).exact]; exact tendsto_const_nhds) (half_pos ht) h2 h1).2
    rw [S.half _ (half_pos ht),add_halves] at h3
    exact h3
  exact Cells.inverse_limit (fun i => (Y i).cells) (fun i => (Y i).valid) hY (D := 1) zero_le_one
    (fun i j => by rw [(Y i).exact,mul_one]) (P := fun t => (S.kernel t).val) S.measurable hs

variable {D : Bool → Coordinates → ℝ}
    (hD : ∀ s, Converges (P.coordMeasure (factor P))
      (fun i => ((Y i).windowOf (1/4) s).indicator (Y i).delta) ((P.zoneOf (1/4) s).indicator (D s)))
include hD

/-- Pointwise convergence of the three rows along a further subsequence. -/
theorem scalarFold_rows (σ : ℕ → ℕ) (hσ : StrictMono σ) : ∃ τ : ℕ → ℕ, StrictMono τ ∧
    ∀ᵐ x ∂P.coordMeasure (factor P), ∀ s, x ∈ P.zoneOf (1/4) s →
      Tendsto (fun i => (Y (σ (τ i))).delta x) atTop (𝓝 (D s x)) ∧
      (Tendsto (fun i => (Y (σ (τ i))).sf_row4 ((Y (σ (τ i))).vertex x)) atTop
        (𝓝 (scalarFold_H P a S D x)) ∧
        Tendsto (fun η => common4 P a S η x - yuk4 (P.profile (P.clock x)*η) -
          4*D (P.arc x) x*yuk3 (P.profile (P.clock x)*η)) (𝓝[>] 0) (𝓝 (scalarFold_H P a S D x))) ∧
      (Tendsto (fun i => (Y (σ (τ i))).sf_row3 ((Y (σ (τ i))).vertex x)) atTop
        (𝓝 (scalarFold_T P a S x)) ∧
        Tendsto (fun η => yukTri (P.profile (P.clock x)*η) - commonTri P a S η x) (𝓝[>] 0)
          (𝓝 (scalarFold_T P a S x))) := by
  let ν := P.coordMeasure (factor P)
  have hst := scalarFold_strong P a S hn Y hY hop
  obtain ⟨t₁,h₁,e₁⟩ := ((hst.conv (by norm_num)).lim.comp hσ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨t₂,h₂,e₂⟩ := ((hD false).lim.comp (hσ.comp h₁).tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨t₃,h₃,e₃⟩ := ((hD true).lim.comp ((hσ.comp h₁).comp h₂).tendsto_atTop).exists_seq_tendsto_ae
  let τ := t₁ ∘ t₂ ∘ t₃
  have hτ : StrictMono τ := h₁.comp (h₂.comp h₃)
  have hτt : Tendsto (σ ∘ τ) atTop atTop := (hσ.comp hτ).tendsto_atTop
  have hsub : Tendsto (t₂ ∘ t₃) atTop atTop := (h₂.comp h₃).tendsto_atTop
  have hC2 : ∀ᵐ p ∂ν.prod ν, Tendsto (fun i => (Y (σ (τ i))).valid.C ((Y (σ (τ i))).vertex p.1)
      ((Y (σ (τ i))).vertex p.2)) atTop (𝓝 (P.resolvent S p)) := by
    filter_upwards [e₁] with p hp
    exact hp.comp hsub
  have hsym : ∀ᵐ p ∂ν.prod ν, P.resolvent S (p.2,p.1) = P.resolvent S p := by
    have h1 := (Measure.measurePreserving_swap (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hC2
    filter_upwards [hC2,h1] with p h2 h3
    exact tendsto_nhds_unique h3 (h2.congr fun i => ((Y (σ (τ i))).valid.C_symm _ _).symm)
  have hstτ : Strong (ν.prod ν) 2 (Cells.kernel (fun i => (Y (σ (τ i))).cells)
      fun i => (Y (σ (τ i))).valid.C) (P.resolvent S) :=
    ⟨fun i => hst.meas _,fun i => hst.mem _,hst.limit,hst.norm.comp hτt⟩
  have hdel (s : Bool) : ∀ᵐ x ∂ν, Tendsto (fun i => ((Y (σ (τ i))).windowOf (1/4) s).indicator
      (Y (σ (τ i))).delta x) atTop (𝓝 ((P.zoneOf (1/4) s).indicator (D s) x)) := by
    cases s
    · filter_upwards [e₂] with x hx
      exact hx.comp h₃.tendsto_atTop
    · exact e₃
  have hw : 20*width ≤ (1/5:ℝ) := by norm_num [width]
  refine ⟨τ,hτ,?_⟩
  have key (s : Bool) : ∀ᵐ x ∂ν, x ∈ P.zoneOf (1/4) s →
      Tendsto (fun i => (Y (σ (τ i))).delta x) atTop (𝓝 (D s x)) ∧
      (Tendsto (fun i => (Y (σ (τ i))).sf_row4 ((Y (σ (τ i))).vertex x)) atTop
        (𝓝 (scalarFold_H P a S D x)) ∧
        Tendsto (fun η => common4 P a S η x - yuk4 (P.profile (P.clock x)*η) -
          4*D (P.arc x) x*yuk3 (P.profile (P.clock x)*η)) (𝓝[>] 0) (𝓝 (scalarFold_H P a S D x))) ∧
      (Tendsto (fun i => (Y (σ (τ i))).sf_row3 ((Y (σ (τ i))).vertex x)) atTop
        (𝓝 (scalarFold_T P a S x)) ∧
        Tendsto (fun η => yukTri (P.profile (P.clock x)*η) - commonTri P a S η x) (𝓝[>] 0)
          (𝓝 (scalarFold_T P a S x))) := by
    filter_upwards [hdel s,Measure.ae_ae_of_ae_prod hC2,Measure.ae_ae_of_ae_prod hsym,
      P.window_limit_zone a width_pos (width_small P) s (hn.comp hτt) (fun i => Y (σ (τ i))) (1/4)]
      with x h1 h2 hs h3 hx
    have hin : ∀ᶠ i in atTop, x ∈ (Y (σ (τ i))).windowOf (1/4) s := h3.mono fun i h => h.mpr hx
    have hd : Tendsto (fun i => (Y (σ (τ i))).delta x) atTop (𝓝 (D s x)) := by
      rw [indicator_of_mem hx] at h1
      refine h1.congr' ?_
      filter_upwards [hin] with i hi using indicator_of_mem hi _
    have harc : P.arc x = s := hx.2
    refine ⟨hd,?_,?_⟩
    · obtain ⟨⟨hm,hb⟩,hl⟩ := P.sf_four_limit width_pos (width_small P) s (hn.comp hτt)
        (fun i => Y (σ (τ i))) (fun i => hY _) S (ρ := 1/4) (r := 1/40) hw (by norm_num) (by norm_num) hin h2 hd
      have hcut := scalarFold_four_value P a S s (r := 1/40) (by norm_num) (by norm_num) hx hm hb
      have hex : ∃ L, Tendsto (fun η => common4 P a S η x - yuk4 (P.profile (P.clock x)*η) -
          4*D (P.arc x) x*yuk3 (P.profile (P.clock x)*η)) (𝓝[>] 0) (𝓝 L) := by
        rw [harc]; exact ⟨_,hcut⟩
      have hH : Tendsto (fun η => common4 P a S η x - yuk4 (P.profile (P.clock x)*η) -
          4*D (P.arc x) x*yuk3 (P.profile (P.clock x)*η)) (𝓝[>] 0) (𝓝 (scalarFold_H P a S D x)) := by
        rw [scalarFold_H,dite_eq_left hex]; exact hex.choose_spec
      refine ⟨?_,hH⟩
      have he := tendsto_nhds_unique hH (by rw [harc]; exact hcut)
      rw [he]
      exact hl
    · obtain ⟨T,h4,h5⟩ := scalarFold_tri_limit P a S s (hn.comp hτt) (fun i => Y (σ (τ i))) (fun i => hY _)
        hx hin h2 hs hC2 hstτ
      have hex : ∃ L, Tendsto (fun η => yukTri (P.profile (P.clock x)*η) - commonTri P a S η x) (𝓝[>] 0) (𝓝 L) :=
        ⟨T,h5⟩
      have hT : Tendsto (fun η => yukTri (P.profile (P.clock x)*η) - commonTri P a S η x) (𝓝[>] 0)
          (𝓝 (scalarFold_T P a S x)) := by
        rw [scalarFold_T,dite_eq_left hex]; exact hex.choose_spec
      refine ⟨?_,hT⟩
      have he := tendsto_nhds_unique hT h5
      rw [he]
      exact h4
  filter_upwards [key false,key true] with x h1 h2 s
  cases s
  · exact h1
  · exact h2

end Core

section Shift
variable (P : Charts.Physical) {v : E} (a : Motion.Axes v) (S : P.HeatFamily (factor P))
    (hS : P.RingLimit width_pos (width_small _) S) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {c : ℝ}
    (Y : ∀ i, P.Folded a (factor P) (n i) c) (C : ℕ → Cartesian P.R P.lam P.mu)
    (hC : ∀ i, FoldedLaw P a (Y i) (C i)) (hR : 8 ≤ P.R) {b : ℝ} (hb : 0 < b) (hb' : 4 ≤ b)
    {y : ℕ → ℝ} (hy : ∀ i, y i ∈ Icc (1:ℝ) 5) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (1:ℝ) 5)
    (hyx : Tendsto y atTop (𝓝 x₀))
include hS hn hC hR hb' hy hx₀ hyx

theorem scalarFold_core : ∃ d H T : Coordinates → ℝ, FlatValues P a S (busy P hb) d H T ∧
    Integrable (scalarFold_density P hb x₀ d H T) (P.coordMeasure (factor P)) ∧
    Tendsto (fun i => ((C i).law (ramp P.R hb) (hy i) true).shift -
        ((C i).law (ramp P.R hb) (hy i) false).shift) atTop
      (𝓝 (∫ z, scalarFold_density P hb x₀ d H T z ∂P.coordMeasure (factor P))) := by
  let ν := P.coordMeasure (factor P)
  have hr : 0 < P.R := P.radius_pos
  obtain ⟨A₀,-,hheat⟩ := P.folded_heat a width_pos (width_small P) c
  obtain ⟨B₄,h₄⟩ := scalarFold_four_bound P a c A₀
  obtain ⟨B₃,h₃⟩ := scalarFold_tri_bound P a c A₀
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hn.eventually hheat).and ((hn.eventually h₄).and (hn.eventually h₃)))
  let Z (i : ℕ) := Y (i+N)
  have hnN : Tendsto (fun i => n (i+N)) atTop atTop := hn.comp (tendsto_add_atTop_nat N)
  have hZ (i : ℕ) := (hN (i+N) (Nat.le_add_left N i)).1 (Z i)
  have hop := P.folded_limit a width_pos (width_small P) S hS
    (P.generates a width_pos (width_small P) S hS) hnN Z hZ
  choose D _ hD hdiag using fun s => P.cubic_diagonal_zone a width_pos (width_small P) s hnN Z S hZ hop width_zone
  let d (z : Coordinates) := D (P.arc z) z
  let H := scalarFold_H P a S D
  let T := scalarFold_T P a S
  let f (i : ℕ) (z : Coordinates) := scalarFold_site (Z i) hb (y (i+N)) ((Z i).vertex z)
  let g := scalarFold_density P hb x₀ d H T
  have htime (i : ℕ) (j : (Z i).I) : (Z i).time j ∈ Icc 0 (period P.R) :=
    P.zone_height_mem _ (((Z i).member _ _).mp ⟨j,rfl,rfl⟩)
  let B := max B₄ B₃
  obtain ⟨M,hM⟩ := scalarFold_term_bound P.lam P.mu P.R hb hr B
  have hM0 : 0 ≤ |M| := abs_nonneg M
  have hbound (i : ℕ) (z : Coordinates) : ‖f i z‖ ≤ |M| := by
    simp only [f,scalarFold_site]
    split_ifs with hz
    · have hin : (Z i).InnerOf (1/4) ((Z i).copy ((Z i).vertex z)) ((Z i).vertex z) := ⟨rfl,hz⟩
      have hh := hN (i+N) (Nat.le_add_left N i)
      have b1 := hh.2.1 (Z i) (hZ i) _ z hin
      have b2 := hh.2.2 (Z i) (hZ i) _ _ hin
      exact (hM _ (hy (i+N)) _ (htime i _) _ _ _ (b1.1.trans (le_max_left _ _))
        (b1.2.trans (le_max_left _ _)) (b2.trans (le_max_right _ _))).trans (le_abs_self M)
    · rw [norm_zero]; exact hM0
  have hmeas (i : ℕ) : Measurable (f i) := (Z i).cells.step (scalarFold_site (Z i) hb (y (i+N)))
  have hclock (z : Coordinates) : P.clock z ∈ Icc 0 (period P.R) :=
    Ico_subset_Icc_self (AxisCells.rep_mem P.period_pos _)
  have hpoint (σ : ℕ → ℕ) (hσ : StrictMono σ) : ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᵐ z ∂ν, Tendsto (fun i => f (σ (τ i)) z) atTop (𝓝 (g z)) ∧
        (∀ s, z ∈ P.zoneOf (1/4) s → Tendsto (fun η => common4 P a S η z - yuk4 (P.profile (P.clock z)*η) -
            4*D (P.arc z) z*yuk3 (P.profile (P.clock z)*η)) (𝓝[>] 0) (𝓝 (H z)) ∧
          Tendsto (fun η => yukTri (P.profile (P.clock z)*η) - commonTri P a S η z) (𝓝[>] 0) (𝓝 (T z))) := by
    obtain ⟨τ,hτ,h⟩ := scalarFold_rows P a S hnN Z hZ hop hD σ hσ
    have hτt : Tendsto (σ ∘ τ) atTop atTop := (hσ.comp hτ).tendsto_atTop
    refine ⟨τ,hτ,?_⟩
    filter_upwards [h,P.window_limit_zone a width_pos (width_small P) false (hnN.comp hτt)
        (fun i => Z (σ (τ i))) (1/4),
      P.window_limit_zone a width_pos (width_small P) true (hnN.comp hτt) (fun i => Z (σ (τ i))) (1/4)]
      with z h1 h2 h3
    refine ⟨?_,fun s hz => ⟨(h1 s hz).2.1.2,(h1 s hz).2.2.2⟩⟩
    have hwin (s : Bool) : ∀ᶠ i in atTop, z ∈ (Z (σ (τ i))).windowOf (1/4) s ↔ z ∈ P.zoneOf (1/4) s := by
      cases s
      · exact h2
      · exact h3
    by_cases hz : z ∈ P.zoneOf (1/4) (P.arc z)
    · obtain ⟨k1,⟨k2,-⟩,k3,-⟩ := h1 _ hz
      have hl := scalarFold_term_limit (lam := P.lam) (mu := P.mu) hb (R := P.R)
        ((show (0:ℝ) < 1/5 by norm_num).trans_le (ratio_mem (ramp P.R hb) hr hx₀ (hclock z)).1)
        (hyx.comp ((tendsto_add_atTop_nat N).comp hτt))
        (P.time_limit_zone a width_pos (width_small P) (hnN.comp hτt) (fun i => Z (σ (τ i))) z) k1 k2 k3
      refine hl.congr' ?_
      filter_upwards [hwin (P.arc z)] with i hi
      exact (ite_eq_left (hi.mpr hz).2).symm
    · have hg : g z = 0 := by
        have hχ : (ramp P.R hb).χ (P.clock z) = 0 := by
          by_contra h'
          exact hz (busy_zone P hb hb' hR h')
        have hr1 : ratio (ramp P.R hb) x₀ (P.clock z) = 1 := by
          rw [ratio,Mask.patch,hχ,zero_mul,add_zero,
            div_self (show 0 < profile P.R (P.clock z) from Real.exp_pos _).ne']
        change scalarFold_term P.lam P.mu P.R hb x₀ (P.clock z) _ _ _ = 0
        rw [scalarFold_term,hr1,sub_self]
      rw [hg]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hwin false,hwin true] with i e1 e2
      refine (ite_eq_right fun h' => ?_).symm
      let s := (Z (σ (τ i))).copy ((Z (σ (τ i))).vertex z)
      have h5 : z ∈ (Z (σ (τ i))).windowOf (1/4) s := ⟨rfl,h'⟩
      have h6 : z ∈ P.zoneOf (1/4) s := by
        cases hs : s
        · rw [hs] at h5; exact e1.mp h5
        · rw [hs] at h5; exact e2.mp h5
      exact hz (by rw [show P.arc z = s from h6.2]; exact h6)
  obtain ⟨τ₀,-,h₀⟩ := hpoint id strictMono_id
  have hgm : AEStronglyMeasurable g ν := aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => (hmeas (τ₀ i)).aestronglyMeasurable) (h₀.mono fun z h => h.1)
  have hgi : Integrable g ν := Integrable.of_bound hgm |M| (h₀.mono fun z h =>
    le_of_tendsto h.1.norm (Eventually.of_forall fun i => hbound _ z))
  refine ⟨d,H,T,⟨fun s => ?_,?_,?_⟩,hgi,?_⟩
  · filter_upwards [hdiag s] with x hx hz
    have h1 := hx hz
    rwa [show D s x = d x by simp only [d]; rw [show P.arc x = s from hz.2]] at h1
  · filter_upwards [h₀] with x hx hz
    exact (hx.2 _ (busy_zone P hb hb' hR hz)).1
  · filter_upwards [h₀] with x hx hz
    exact (hx.2 _ (busy_zone P hb hb' hR hz)).2
  · have hlim : Tendsto (fun i => ∫ z, f i z ∂ν) atTop (𝓝 (∫ z, g z ∂ν)) := by
      refine tendsto_of_subseq_tendsto fun ns hns => ?_
      obtain ⟨φ,hφ,hφ'⟩ := strictMono_subseq_of_tendsto_atTop hns
      obtain ⟨τ,hτ,h⟩ := hpoint (ns ∘ φ) hφ'
      refine ⟨φ ∘ τ,?_⟩
      exact tendsto_integral_of_dominated_convergence (fun _ => |M|)
        (fun i => (hmeas _).aestronglyMeasurable) (integrable_const _)
        (fun i => ae_of_all _ fun z => hbound _ z) (h.mono fun z hz => hz.1)
    refine (tendsto_add_atTop_iff_nat N).mp (hlim.congr fun i => ?_)
    exact (scalarFold_shift (Z i) (hC (i+N)) (hZ i) hb (hy (i+N))).symm

end Shift

section Main
variable {lam mu : ℝ} {R b : ℝ} {B : Budget} (hB : withConstants B = B) (cylinder : Cylinder R)
    (hl : 0 < lam) {v : E} (e : Motion.Axes v) (hb : 0 < b) (hb' : 4 ≤ b) (hR : 8 ≤ R)
    {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 5)
    (hax : Tendsto a atTop (𝓝 x))
    (S : (metric (cylinder.forBudget B hB) hl mu).HeatFamily
      (factor (metric (cylinder.forBudget B hB) hl mu)))
    (hS : (metric (cylinder.forBudget B hB) hl mu).RingLimit width_pos (width_small _) S)
    {n₀ : ℕ} {c : ℝ}
    (Y : ∀ i, (metric (cylinder.forBudget B hB) hl mu).Folded e
      (factor (metric (cylinder.forBudget B hB) hl mu)) (i+n₀+1) c)
    (C : ℕ → Cartesian R lam mu)
    (hC : ∀ i, FoldedLaw (metric (cylinder.forBudget B hB) hl mu) e (Y i) (C i))
include hb' hR hx hax hS hC

/-- The scalar shift of test minus base on the folded graphs converges to the integral of the flat density. -/
theorem scalarFold_main : ∃ d H T : Coordinates → ℝ,
    FlatValues (metric (cylinder.forBudget B hB) hl mu) e S
      (busy (metric (cylinder.forBudget B hB) hl mu) hb) d H T ∧
    Integrable (flatDensity (cylinder.forBudget B hB) hl hb x mu d H T)
      ((metric (cylinder.forBudget B hB) hl mu).coordMeasure (factor _)) ∧
    Tendsto (fun i => ((C i).law (ramp R hb) (ha i) true).shift -
        ((C i).law (ramp R hb) (ha i) false).shift) atTop
      (𝓝 (∫ y, flatDensity (cylinder.forBudget B hB) hl hb x mu d H T y
        ∂(metric (cylinder.forBudget B hB) hl mu).coordMeasure (factor _))) := by
  let P := metric (cylinder.forBudget B hB) hl mu
  have hn : Tendsto (fun i : ℕ => i+n₀+1) atTop atTop := tendsto_add_atTop_nat (n₀+1)
  obtain ⟨d,H,T,h1,h2,h3⟩ := scalarFold_core P e S hS hn Y C hC hR hb hb' ha hx hax
  have he : flatDensity (cylinder.forBudget B hB) hl hb x mu d H T = scalarFold_density P hb x d H T := by
    funext z
    have hp : profile R (P.clock z) ≠ 0 := (Real.exp_pos _).ne'
    change flatTerm lam mu R (P.clock z) _ _ _ _ - flatTerm lam mu R (P.clock z) _ _ _ _ =
      amount _ _ _ _ _ - amount _ _ _ _ _
    unfold flatTerm
    rw [div_self hp]
    rfl
  refine ⟨d,H,T,h1,?_,?_⟩
  · rw [he]; exact h2
  · rw [he]; exact h3

end Main

end Ordered.Profile.Built
end
