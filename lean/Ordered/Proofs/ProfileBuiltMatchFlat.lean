-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchLaw
public import Ordered.Proofs.ProfileBuiltMatchLattice
public import Ordered.Proofs.LatitudeGeoZone

/-! The Cartesian law of a folded graph. Its residual for the test and for the base, with one exterior mass. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts Curvature Collars Pressure QuarticField

variable (P : Charts.Physical) {v : E} (a : Motion.Axes v) {n : ℕ} {c : ℝ}
  (Y : P.Folded a (factor P) n c)

/-- The labels on both copies of the general zone at distance 1/4. -/
def matchZone (i : Y.I) : Prop := ‖Charts.Physical.lattice n (Y.site i)‖ ∈ Ioo (P.R+1/4) (5*P.R-1/4)

theorem matchZone_iff (i : Y.I) : matchZone P a Y i ↔ Y.InnerOf (1/4) (Y.copy i) i :=
  ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩

theorem matchTime_mem (i : Y.I) : Y.time i ∈ Icc 0 (period P.R) := by
  have hm : ‖Charts.Physical.lattice n (Y.site i)‖ ∈ Icc P.R (5*P.R) := (Y.member _ _).mp ⟨i,rfl,rfl⟩
  have hr := P.radius_pos
  have h₁ : 1 ≤ ‖Charts.Physical.lattice n (Y.site i)‖ / P.R := (one_le_div hr).mpr hm.1
  have h₂ : ‖Charts.Physical.lattice n (Y.site i)‖ / P.R ≤ 5 := (div_le_iff₀ hr).mpr hm.2
  have h₃ := Real.log_nonneg h₁
  have h₄ := Real.log_le_log (zero_lt_one.trans_le h₁) h₂
  have h₅ := mul_nonneg hr.le h₃
  have h₆ := mul_le_mul_of_nonneg_left h₄ hr.le
  have hp : period P.R = 2*(P.R*Real.log 5) := rfl
  have hq : P.period = 2*(P.R*Real.log 5) := rfl
  rw [hp]
  unfold Charts.Physical.Folded.time Charts.Physical.heightTime
  rw [hq]
  split
  · exact ⟨by linarith,by linarith⟩
  · exact ⟨h₅,by linarith⟩

/-- Off the zone the test is the physical profile. -/
theorem match_buffer (hR : 8 ≤ P.R) {b : ℝ} (hb : 0 < b) (hb' : 4 ≤ b) {i : Y.I} (hi : ¬matchZone P a Y i)
    (x : ℝ) (w : Bool) : test (ramp P.R hb) x w (Y.time i) = P.profile (Y.time i) := by
  cases w
  · rfl
  have hm : ‖Charts.Physical.lattice n (Y.site i)‖ ∈ Icc P.R (5*P.R) := (Y.member _ _).mp ⟨i,rfl,rfl⟩
  have hr := P.radius_pos
  set r := ‖Charts.Physical.lattice n (Y.site i)‖
  have hr0 : 0 < r := hr.trans_le hm.1
  have h₁ : 1 ≤ r / P.R := (one_le_div hr).mpr hm.1
  have h₃ := mul_nonneg hr.le (Real.log_nonneg h₁)
  have hq : P.period = 2*halfTime P.R := rfl
  have hp : period P.R = 2*halfTime P.R := rfl
  have hh : halfTime P.R = P.R*Real.log 5 := rfl
  refine ramp_buffer P.R _ hb (le_trans ?_ hb') x
  have key : P.R*Real.log (r/P.R) ≤ 1 ∨ halfTime P.R - P.R*Real.log (r/P.R) ≤ 1 ∧
      0 ≤ halfTime P.R - P.R*Real.log (r/P.R) := by
    by_cases h : P.R + 1/4 < r
    · right
      have h' : 5*P.R - 1/4 ≤ r := not_lt.mp fun h2 => hi ⟨h,h2⟩
      have hl : halfTime P.R - P.R*Real.log (r/P.R) = P.R*Real.log (5*P.R/r) := by
        rw [hh,← mul_sub,← Real.log_div (by norm_num) (by positivity)]
        congr 2
        field_simp
      rw [hl]
      have h₂ : Real.log (5*P.R/r) ≤ 5*P.R/r - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h₄ : 5*P.R/r - 1 ≤ 1/P.R := by
        rw [div_sub_one hr0.ne',div_le_div_iff₀ hr0 hr]
        nlinarith
      refine ⟨?_,mul_nonneg hr.le (Real.log_nonneg ((one_le_div hr0).mpr hm.2))⟩
      calc _ ≤ P.R*(1/P.R) := mul_le_mul_of_nonneg_left (h₂.trans h₄) hr.le
        _ = 1 := by field_simp
    · left
      have h₂ : Real.log (r/P.R) ≤ r/P.R - 1 := Real.log_le_sub_one_of_pos (by positivity)
      calc _ ≤ P.R*(r/P.R - 1) := mul_le_mul_of_nonneg_left h₂ hr.le
        _ = r - P.R := by field_simp
        _ ≤ 1 := by linarith [not_lt.mp h]
  unfold gap Charts.Physical.Folded.time Charts.Physical.heightTime
  rw [hq,hp]
  split
  · rcases key with h | ⟨h,h'⟩
    · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg h₃]
      linarith
    · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      rw [abs_of_nonneg (by linarith)]
      linarith
  · rcases key with h | ⟨h,h'⟩
    · refine (min_le_left _ _).trans ?_
      rw [abs_of_nonneg h₃]
      linarith
    · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      rw [abs_sub_comm,abs_of_nonneg h']
      linarith

def matchLabel : Fin (Fintype.card Y.I) ≃ Y.I := (Fintype.equivFin Y.I).symm

/-- The exterior mass from a cell average of the common limit for the base. -/
def matchBeta (g : Coordinates → ℝ) (i : Y.I) : ℝ :=
  Y.cells.avg g i / 2 + 48 * Y.quartic i * Y.G.row Y.valid.C Y.quartic i

/-- The Cartesian law on a folded graph. -/
def matchCartesian (g : Coordinates → ℝ) : Cartesian P.R P.lam P.mu where
  n := Fintype.card Y.I
  G := ringGaussGrid (w := fun i => Y.G.w (matchLabel P a Y i)) (fun _ => Y.valid.pos _)
    (fun i j => Y.G.c (matchLabel P a Y i) (matchLabel P a Y j))
  prob := ringGauss_prob (k := Fintype.card Y.I) (fun _ => Y.valid.pos _) (fun _ _ => Y.valid.nonneg _ _)
  E :=
    let r := rowsOf (QuarticField.mesh n) (QuarticField.green n)
    ⟨r.γ,r.j,r.h,r.tri⟩
  zone := Finset.univ.filter fun i => matchZone P a Y (matchLabel P a Y i)
  time i := Y.time (matchLabel P a Y i)
  exterior i := Y.quartic (matchLabel P a Y i)
  beta i := matchBeta P a Y g (matchLabel P a Y i)
  ext_pos i := div_pos (mul_pos P.hlam (Real.exp_pos _)) ((factor P).positive _)
  ht i _ := matchTime_mem P a Y _
  hR := P.radius_pos
  coupling := P.hlam

theorem matchCartesian_free (g : Coordinates → ℝ) : Free (matchCartesian P a Y g).G
    (fun i j => Y.G.c (matchLabel P a Y i) (matchLabel P a Y j)) :=
  ringGaussGrid_free (k := Fintype.card Y.I) (fun _ => Y.valid.pos _) (fun _ _ => Y.valid.symm _ _)
    (fun _ _ => Y.valid.nonneg _ _)

theorem matchCartesian_zone (g : Coordinates → ℝ) (i : Fin (Fintype.card Y.I)) :
    i ∈ (matchCartesian P a Y g).zone ↔ matchZone P a Y (matchLabel P a Y i) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

theorem matchCartesian_folded (g : Coordinates → ℝ) : FoldedLaw P a Y (matchCartesian P a Y g) where
  label := ⟨matchLabel P a Y,fun _ => rfl,matchCartesian_free P a Y g,
    fun i => matchCartesian_zone P a Y g i,fun _ => rfl,fun _ => rfl⟩
  rows := ⟨QuarticField.green n,match_green n,rfl⟩

/-- Twice the residual of the folded law with the coupling of the test q. -/
def matchResidual (g : Coordinates → ℝ) (q : ℝ → ℝ) (i : Y.I) : ℝ :=
  let k := Y.quarticOf q
  if matchZone P a Y i then dFlat P.lam P.mu (q (Y.time i) / P.profile (Y.time i)) +
      12 * k i * (Y.valid.C i i - QuarticField.green n 0) +
      96 * Charts.Physical.bracket (k i) (QuarticField.mesh n ^ 3 *
        (∑' z : QuarticField.Site, QuarticField.green n z ^ 3) - Y.G.row Y.valid.C 1 i)
        (Y.G.increment Y.valid.C k i)
  else Y.cells.avg g i + 96 * Y.quartic i *
    (Y.G.increment Y.valid.C k i - Y.G.increment Y.valid.C Y.quartic i)

variable (g : Coordinates → ℝ) (hR : 8 ≤ P.R) {b : ℝ} (hb : 0 < b) (hb' : 4 ≤ b)
  (hf : ∀ i, matchZone P a Y i → (factor P).f (Y.time i) = P.profile (Y.time i))
  {x : ℝ} (hx : x ∈ Icc (1:ℝ) 5)

include hR hb' hf in
/-- The coupling of the law is that of the test on the whole graph. -/
theorem matchCartesian_k (w : Bool) (i : Fin (Fintype.card Y.I)) :
    (matchCartesian P a Y g).k (ramp P.R hb) x w i =
      Y.quarticOf (test (ramp P.R hb) x w) (matchLabel P a Y i) := by
  have hp : 0 < P.profile (Y.time (matchLabel P a Y i)) := Real.exp_pos _
  by_cases hi : matchZone P a Y (matchLabel P a Y i)
  · have h : (matchCartesian P a Y g).k (ramp P.R hb) x w i = P.lam *
        (if w then ratio (ramp P.R hb) x (Y.time (matchLabel P a Y i)) else 1) :=
      ite_eq_left ((matchCartesian_zone P a Y g i).mpr hi)
    rw [h,Charts.Physical.Folded.quarticOf,Charts.Physical.k,hf _ hi]
    cases w
    · change P.lam * 1 = P.lam * P.profile _ / P.profile _
      rw [mul_one,mul_div_cancel_right₀ _ hp.ne']
    · exact mul_div_assoc _ _ _ |>.symm
  · have h : (matchCartesian P a Y g).k (ramp P.R hb) x w i = Y.quartic (matchLabel P a Y i) :=
      ite_eq_right (fun h => hi ((matchCartesian_zone P a Y g i).mp h))
    rw [h,Charts.Physical.Folded.quarticOf,match_buffer P a Y hR hb hb' hi]
    rfl

theorem matchResidual_in (q : ℝ → ℝ) {i : Y.I} (hi : matchZone P a Y i) :
    matchResidual P a Y g q i = dFlat P.lam P.mu (q (Y.time i) / P.profile (Y.time i)) +
      12 * Y.quarticOf q i * (Y.valid.C i i - QuarticField.green n 0) +
      96 * Charts.Physical.bracket (Y.quarticOf q i) (QuarticField.mesh n ^ 3 *
        (∑' z : QuarticField.Site, QuarticField.green n z ^ 3) - Y.G.row Y.valid.C 1 i)
        (Y.G.increment Y.valid.C (Y.quarticOf q) i) := ite_eq_left hi

theorem matchResidual_out (q : ℝ → ℝ) {i : Y.I} (hi : ¬matchZone P a Y i) :
    matchResidual P a Y g q i = Y.cells.avg g i + 96 * Y.quartic i *
      (Y.G.increment Y.valid.C (Y.quarticOf q) i - Y.G.increment Y.valid.C Y.quartic i) :=
  ite_eq_right hi

include hR hb' hf in
theorem matchCartesian_residual (w : Bool)
    (hC : ∀ i l : Fin (Fintype.card Y.I), (matchCartesian P a Y g).G.C i l =
      Y.valid.C (matchLabel P a Y i) (matchLabel P a Y l))
    (i : Fin (Fintype.card Y.I)) :
    2 * ((matchCartesian P a Y g).law (ramp P.R hb) hx w).res i =
      matchResidual P a Y g (test (ramp P.R hb) x w) (matchLabel P a Y i) := by
  let D := matchCartesian P a Y g
  let q := test (ramp P.R hb) x w
  let e := matchLabel P a Y
  let k := Y.quarticOf q
  have hk (i : Fin (Fintype.card Y.I)) : D.k (ramp P.R hb) x w i = k (e i) :=
    matchCartesian_k P a Y g hR hb hb' hf w i
  have hs : ∑ l : Fin (Fintype.card Y.I), D.G.w l * D.k (ramp P.R hb) x w l * D.G.C i l ^ 3 =
      Y.G.row Y.valid.C k (e i) := by
    rw [Mesh.row,← e.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hk,hC]
    rfl
  have hp : 0 < P.profile (Y.time (e i)) := Real.exp_pos _
  have hl := congrFun (D.residual (ramp P.R hb) hx w) i
  by_cases hi : matchZone P a Y (e i)
  · rw [matchResidual_in P a Y g q hi]
    have hq : D.parameter (ramp P.R hb) x w i = q (Y.time (e i)) / P.profile (Y.time (e i)) := by
      cases w
      · exact (div_self hp.ne').symm
      · rfl
    have h₁ : (D.law (ramp P.R hb) hx w).res i = dFlat P.lam P.mu (D.parameter (ramp P.R hb) x w i)/2 +
        6 * D.k (ramp P.R hb) x w i * (D.G.C i i - QuarticField.green n 0) +
        48 * (D.k (ramp P.R hb) x w i ^ 2 * (QuarticField.mesh n ^ 3 *
          ∑' z : QuarticField.Site, QuarticField.green n z ^ 3) - D.k (ramp P.R hb) x w i *
          ∑ l : Fin (Fintype.card Y.I), D.G.w l * D.k (ramp P.R hb) x w l * D.G.C i l ^ 3) :=
      hl.trans (ite_eq_left ((matchCartesian_zone P a Y g i).mpr hi))
    have hsp := Y.G.split_bracket Y.valid.C k (e i) (QuarticField.mesh n ^ 3 *
      ∑' z : QuarticField.Site, QuarticField.green n z ^ 3)
    change 2 * (D.law (ramp P.R hb) hx w).res i = _
    rw [h₁,hs,hk,hC,hq]
    change _ = _ + 12 * k (e i) * _ + 96 * Charts.Physical.bracket (k (e i)) _ _
    rw [← hsp]
    ring
  · rw [matchResidual_out P a Y g q hi]
    have hq : k (e i) = Y.quartic (e i) := by
      have h : q (Y.time (e i)) = P.profile (Y.time (e i)) := match_buffer P a Y hR hb hb' hi x w
      change P.k (q (Y.time (e i))) _ = P.k (P.profile (Y.time (e i))) _
      rw [h]
    have h₁ : D.beta i = Y.cells.avg g (e i) / 2 + 48 * Y.quartic (e i) *
      Y.G.row Y.valid.C Y.quartic (e i) := rfl
    have h₂ := Y.G.increment_eq Y.valid.C k (e i)
    have h₃ := Y.G.increment_eq Y.valid.C Y.quartic (e i)
    have h₄ : (D.law (ramp P.R hb) hx w).res i = D.beta i - 48 * D.k (ramp P.R hb) x w i *
        ∑ l : Fin (Fintype.card Y.I), D.G.w l * D.k (ramp P.R hb) x w l * D.G.C i l ^ 3 :=
      hl.trans (ite_eq_right fun h => hi ((matchCartesian_zone P a Y g i).mp h))
    change 2 * (D.law (ramp P.R hb) hx w).res i = _
    rw [h₄,hs,hk,h₁,hq]
    change _ = _ + 96 * Y.quartic (e i) * (Y.G.increment Y.valid.C k (e i) - _)
    rw [h₂,h₃,hq]
    ring

variable {d A₀ b₀ : ℝ}

/-- The physical graph of a folded mesh with the coupling of a Lipschitz test. -/
def matchFolded (hd : (P.coordMeasure (factor P)).real univ ≤ d) (hu : P.lam*5 ≤ d) (h₀ : 0 < b₀)
    (hb₀ : b₀*25 ≤ P.lam)
    (hY : Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀) {Λ : ℝ} {q : ℝ → ℝ}
    (hq : P.LipProfile Λ q) (he : Y.G.energy (Y.quarticOf q) ≤ d)
    (hr : ∀ i, |matchResidual P a Y g q i| ≤ d) :
    ScaleEvolution.Grid (P.coordMeasure (factor P)) d A₀ b₀ where
  I := Y.I
  mesh := {
    G := Y.G
    valid := Y.valid
    heat := hY
    k := Y.quarticOf q
    residual := matchResidual P a Y g q
    lower := h₀
    lam i := by
      have hf := P.smooth_bounds width_pos (width_small P) (Y.time i)
      have hr := hq.range _ (matchTime_mem P a Y i)
      refine (le_div_iff₀ (zero_lt_one.trans_le hf.1)).mpr ?_
      exact (mul_le_mul_of_nonneg_left hf.2 h₀.le).trans (hb₀.trans
        (le_mul_of_one_le_right P.hlam.le hr.1))
    upper i := by
      have hf := P.smooth_bounds width_pos (width_small P) (Y.time i)
      have hr := hq.range _ (matchTime_mem P a Y i)
      refine (div_le_iff₀ (zero_lt_one.trans_le hf.1)).mpr ?_
      have h₁ := mul_le_mul_of_nonneg_left hr.2 P.hlam.le
      have h₂ : 0 ≤ d := (mul_nonneg P.hlam.le (by norm_num)).trans hu
      exact (h₁.trans hu).trans (le_mul_of_one_le_right h₂ hf.1)
    mass := hr
    vol := by
      have hs := Y.cells.sum_eq (fun _ => 1)
      simp only [Y.exact,mul_one,integral_const,smul_eq_mul] at hs
      exact hs.symm.trans_le hd
    energy := he }
  cells := Y.cells

include hR hb' hf in
/-- The Cartesian law with a test is attached to the folded graph with this test. -/
theorem matchFolded_attached (hd : (P.coordMeasure (factor P)).real univ ≤ d) (hu : P.lam*5 ≤ d)
    (h₀ : 0 < b₀) (hb₀ : b₀*25 ≤ P.lam)
    (hY : Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀) {Λ : ℝ} (w : Bool)
    (hq : P.LipProfile Λ (test (ramp P.R hb) x w))
    (he : Y.G.energy (Y.quarticOf (test (ramp P.R hb) x w)) ≤ d)
    (hr : ∀ i, |matchResidual P a Y g (test (ramp P.R hb) x w) i| ≤ d) :
    Nonempty (MatchAttached ((matchCartesian P a Y g).law (ramp P.R hb) hx w)
      (matchFolded P a Y g hd hu h₀ hb₀ hY hq he hr)) := by
  let H := matchFolded P a Y g hd hu h₀ hb₀ hY hq he hr
  have r : Relabel (⟨(matchCartesian P a Y g).G.w,
      fun i j => Y.G.c (matchLabel P a Y i) (matchLabel P a Y j)⟩ : Mesh (Fin (Fintype.card Y.I)))
      H.mesh.G (matchLabel P a Y) := ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  exact ⟨{
    J := fun i j => Y.G.c (matchLabel P a Y i) (matchLabel P a Y j)
    free := matchCartesian_free P a Y g
    e := matchLabel P a Y
    w := r.mass
    c := r.off
    k := matchCartesian_k P a Y g hR hb hb' hf w
    res := matchCartesian_residual P a Y g hR hb hb' hf hx w
      (match_cov (matchCartesian_free P a Y g) H (matchLabel P a Y) r) }⟩

end Ordered.Profile.Built
end
