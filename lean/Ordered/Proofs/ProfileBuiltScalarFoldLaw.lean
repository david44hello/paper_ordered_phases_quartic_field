-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarFoldFour
public import Ordered.Proofs.ProfileBuiltScalarValues
public import Ordered.Proofs.ProfileBuiltMatchAttach

/-! The finite identities. The covariance of the Cartesian law is the resolvent of the folded graph, its reference is the lattice Green function, and the change of the scalar shift is an integral of the three corrected rows. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Charts.Physical

/-- The triangle row E − C at a vertex. -/
def Folded.sf_row3 {P : Physical} {v : E} {a : Motion.Axes v} {F : Factor P} {n : ℕ} {C : ℝ} (Y : P.Folded a F n C)
    (i : Y.I) : ℝ :=
  QuarticField.mesh n^6*(∑' z, ∑' y, QuarticField.green n z^2*QuarticField.green n (y-z)^2*QuarticField.green n y^2) -
    ∑ j, ∑ l, Y.G.w j*Y.G.w l*(Y.valid.C i j^2*Y.valid.C j l^2*Y.valid.C l i^2)

end Ordered.Charts.Physical

namespace Ordered.Profile.Built
open Charts Curvature Collars Pressure QuarticField

theorem scalarFold_green {n : ℕ} {g : QuarticField.Site → ℝ} (h : IsGreen (QuarticField.mesh n) g) :
    g = QuarticField.green n := by
  have hm := QuarticField.mesh_pos n
  have hb : ∃ b, ∀ z, |g z| ≤ b := ⟨∑' z, g z,fun z => by
    rw [abs_of_nonneg (h.nonneg z)]
    exact h.summable.le_tsum z fun y _ => h.nonneg y⟩
  have he (z : Lattice) : g z + CubicWindow.lap (QuarticField.mesh n) g z = Walk.hit z 0/QuarticField.mesh n^3 := by
    have h1 := h.equation z
    rw [one_mul] at h1
    rw [CubicWindow.lap_split]
    have hs (k : Fin 3) (b : Bool) : Grid.step z (k,b) = if b then z + Pi.single k 1 else z - Pi.single k 1 := by
      funext j
      by_cases hj : j = k
      · subst hj; cases b <;> simp [Grid.step,sub_eq_add_neg]
      · cases b <;> simp [Grid.step,hj]
    simp only [hs,ite_true,Bool.false_eq_true,ite_false]
    have h2 : (∑ k : Fin 3, ((g z - g (z + Pi.single k 1))/QuarticField.mesh n^2 +
        (g z - g (z - Pi.single k 1))/QuarticField.mesh n^2)) = QuarticField.mesh n^(-2:ℤ) * ∑ d : Fin 3,
        (2*g z - g (z + Pi.single d 1) - g (z - Pi.single d 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [zpow_neg]
      norm_cast
      field_simp
      ring
    rw [h2,h1]
    unfold Walk.hit
    by_cases hz : z = 0
    · simp [hz,zpow_neg]
    · simp [hz]
  have h1 := Cubic.unique hm hb he
  have h2 : CubicWindow.E (QuarticField.mesh n) = (Cubic.reference hm).E :=
    Cubic.unique hm ⟨11664/QuarticField.mesh n,fun z => by
      rw [abs_of_nonneg (CubicWindow.E_nn hm z)]; exact CubicWindow.E_mesh hm z⟩
      (CubicWindow.E_equation hm)
  rw [h1,CubicWindow.green_eq,h2]

variable {P : Charts.Physical} {v : E} {a : Motion.Axes v} {n : ℕ} {c : ℝ}

theorem scalarFold_cov (Y : P.Folded a (factor P) n c) {k : ℕ} {G : Collars.Grid (Fin k)} (e : Fin k ≃ Y.I)
    (hw : ∀ i, G.w i = Y.G.w (e i)) (hF : Free G (fun i j => Y.G.c (e i) (e j))) {A₀ : ℝ}
    (hY : Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀) (i j : Fin k) :
    G.C i j = Y.valid.C (e i) (e j) := by
  let M : Mesh (Fin k) := ⟨G.w,fun i j => Y.G.c (e i) (e j)⟩
  have hv : M.Valid := ⟨hF.positive,hF.symm,hF.nonneg⟩
  have r : Relabel M Y.G e := ⟨hw,fun _ _ _ => rfl⟩
  let D : ScaleEvolution.Physical.Data (Fin k) (1 + ∑ i, G.w i) A₀ 1 := {
    G := M
    valid := hv
    heat := match_heat_relabel r hv hY
    k := fun _ => 1
    residual := fun _ => 0
    lower := one_pos
    lam _ := le_rfl
    upper _ := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hF.positive i).le)
    mass _ := by
      rw [abs_zero]
      exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => (hF.positive i).le)
    vol := le_add_of_nonneg_left zero_le_one
    energy := by
      have h : M.energy (fun _ => 1) = 0 := by simp [Mesh.energy,Mesh.form]
      rw [h]
      exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => (hF.positive i).le) }
  rw [(match_free hF D rfl fun _ _ _ => rfl).2]
  exact r.inverse hv Y.valid i j

/-- Test minus base at one vertex of the zone, in terms of the three corrected rows. -/
def scalarFold_term (lam mu R : ℝ) {b : ℝ} (hb : 0 < b) (y t d H T : ℝ) : ℝ :=
  amount (lam*ratio (ramp R hb) y t) (dFlat lam mu (ratio (ramp R hb) y t)/2) d H T -
    amount (lam*1) (dFlat lam mu 1/2) d H T

/-- The same as a function of the vertex, zero off the zone. -/
def scalarFold_site (Y : P.Folded a (factor P) n c) {b : ℝ} (hb : 0 < b) (y : ℝ) (i : Y.I) : ℝ :=
  if ‖Charts.Physical.lattice n (Y.site i)‖ ∈ Ioo (P.R+1/4) (5*P.R-1/4) then
    scalarFold_term P.lam P.mu P.R hb y (Y.time i) (Y.valid.C i i - QuarticField.green n 0)
      (Y.sf_row4 i) (Y.sf_row3 i) else 0

theorem scalarFold_shift (Y : P.Folded a (factor P) n c) {C : Cartesian P.R P.lam P.mu}
    (hC : FoldedLaw P a Y C) {A₀ : ℝ} (hY : Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀)
    {b : ℝ} (hb : 0 < b) {y : ℝ} (hy : y ∈ Icc (1:ℝ) 5) :
    (C.law (ramp P.R hb) hy true).shift - (C.law (ramp P.R hb) hy false).shift =
      ∫ x, scalarFold_site Y hb y (Y.vertex x) ∂P.coordMeasure (factor P) := by
  obtain ⟨e,hw,hF,hz,ht,-⟩ := hC.label
  obtain ⟨g,hg,hE⟩ := hC.rows
  have hg' := scalarFold_green hg
  subst hg'
  have hcov := scalarFold_cov Y e hw hF hY
  have hint : (∫ x, scalarFold_site Y hb y (Y.vertex x) ∂P.coordMeasure (factor P)) =
      ∑ i, Y.G.w i*scalarFold_site Y hb y i := by
    have h := Y.cells.sum_eq (scalarFold_site Y hb y)
    simp only [Y.exact,one_mul] at h
    exact h
  rw [C.scalar_local (ramp P.R hb) hy,hint,← e.sum_comp]
  have hsub : ∀ i ∈ Finset.univ, i ∉ C.core (ramp P.R hb) →
      Y.G.w (e i)*scalarFold_site Y hb y (e i) = 0 := by
    intro i _ hi
    by_cases h : i ∈ C.zone
    · have hχ : (ramp P.R hb).χ (C.time i) = 0 := by
        by_contra h'
        exact hi (Finset.mem_filter.mpr ⟨h,h'⟩)
      have hr : ratio (ramp P.R hb) y (Y.time (e i)) = 1 := by
        rw [← ht i,ratio,Mask.patch,hχ,zero_mul,add_zero,
          div_self (show 0 < profile P.R (C.time i) from Real.exp_pos _).ne']
      rw [scalarFold_site,ite_eq_left ((hz i).mp h),scalarFold_term,hr,sub_self,mul_zero]
    · rw [scalarFold_site,ite_eq_right fun h' => h ((hz i).mpr h'),mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (C.core (ramp P.R hb))) hsub]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hzone := (Finset.mem_filter.mp hi).1
  rw [hw,scalarFold_site,ite_eq_left ((hz i).mp hzone),scalarFold_term,scalar_amount,scalar_amount]
  have h1 : (graphRows C.G.w C.G.C i).γ - C.E.γ = Y.valid.C (e i) (e i) - QuarticField.green n 0 := by
    rw [hE]
    change C.G.C i i - QuarticField.green n 0 = _
    rw [hcov]
  have h2 : (graphRows C.G.w C.G.C i).h - C.E.h - 4*((graphRows C.G.w C.G.C i).γ - C.E.γ)*C.E.j =
      Y.sf_row4 (e i) := by
    rw [h1,hE]
    change (∑ j, C.G.w j*C.G.C i j^4) - _ - _ = _
    rw [Charts.Physical.Folded.sf_row4,← e.sum_comp]
    simp only [hw,hcov]
    rfl
  have h3 : C.E.t - (graphRows C.G.w C.G.C i).t = Y.sf_row3 (e i) := by
    have hs : (∑ j, ∑ l, Y.G.w j*Y.G.w l*(Y.valid.C (e i) j^2*Y.valid.C j l^2*Y.valid.C l (e i)^2)) =
        ∑ j, ∑ l, C.G.w j*C.G.w l*C.G.C i j^2*C.G.C j l^2*C.G.C l i^2 := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hw,hw,hcov,hcov,hcov]
      ring
    rw [hE,Charts.Physical.Folded.sf_row3,hs]
    rfl
  rw [h2,h1,h3]
  have k1 : C.k (ramp P.R hb) y true i = P.lam*ratio (ramp P.R hb) y (Y.time (e i)) := by
    rw [Cartesian.k,ite_eq_left hzone,Cartesian.parameter,ht]; rfl
  have k2 : C.k (ramp P.R hb) y false i = P.lam*1 := by
    rw [Cartesian.k,ite_eq_left hzone]; rfl
  have b1 : C.b (ramp P.R hb) y true i = dFlat P.lam P.mu (ratio (ramp P.R hb) y (Y.time (e i)))/2 := by
    rw [Cartesian.b,Cartesian.parameter,ht]; rfl
  have b2 : C.b (ramp P.R hb) y false i = dFlat P.lam P.mu 1/2 := rfl
  rw [k1,k2,b1,b2]

end Ordered.Profile.Built
end
