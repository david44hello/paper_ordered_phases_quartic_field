-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileAssembly

/-!
# Counting and separating the two layers of each annulus

Sections 18 to 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Profile

open Filter Topology MeasureTheory Set

open Ordered.Collars Ordered.Curvature Ordered.Pressure

variable {R H w b x : ℝ}

/-- Each radial shell contains all sites within mesh distance 1/8 of a
separating sphere. For a mesh of step ≤ 1/8 this includes the exterior
nearest neighbors across either side. -/
def shell (r : ℝ) := {z : Space | |‖z‖ - r| ≤ 1/8}

def layers (R d : ℝ) := shell (R+d) ∪ shell (5*R-d)

def cube (z : Space) (w : ℝ) := {y : Space | ∀ i, |y i - z i| ≤ w/2}

def cost (w : ℝ) := 76/(w/4)^3

/-- Periodic maximum distance ≥ w, written without choosing lifts. -/
def Far (H w : ℝ) (x y : Space) :=
  ∀ m : Fin 3 → ℤ, ∃ i, w ≤ |x i - y i + (m i:ℝ)*H|

theorem shell_packing (hr : 1 ≤ R) {r : ℝ} (hlo : R ≤ r) (hhi : r ≤ 5*R)
    (hw : 0 < w) (hw' : w ≤ 1/4) {S : Finset Space} (hs : ↑S ⊆ shell r)
    (hd : Set.PairwiseDisjoint (S : Set Space) (fun z => Metric.ball z (w/4))) :
    (S.card:ℝ) ≤ cost w * R^2 := by
  let A := Metric.ball (0:Space) (r+1/2)
  let B := Metric.ball (0:Space) (r-1/2)
  have hsub : (⋃ z ∈ S, Metric.ball z (w/4)) ⊆ A \ B := by
    intro y hy
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp hy
    have he : |‖z‖-r| ≤ 1/8 := hs hz
    rw [Metric.mem_ball,dist_eq_norm] at hyz
    have hb := (abs_norm_sub_norm_le y z).trans_lt hyz
    simp only [A,B,Set.mem_sdiff,Metric.mem_ball,dist_zero_right,not_lt]
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_lt.mp hb).1,(abs_lt.mp hb).2]
  have hv := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset sdiff_subset measure_ball_ne_top)
  have hBA : B ⊆ A := Metric.ball_subset_ball (by linarith)
  rw [measureReal_sdiff hBA Metric.isOpen_ball.measurableSet,
    measureReal_biUnion_finset hd (fun _ _ => Metric.isOpen_ball.measurableSet)] at hv
  have vol (z : Space) (u : ℝ) (hu : 0 ≤ u) :
      volume.real (Metric.ball z u) = u^3*(Real.pi*4/3) := by
    rw [measureReal_def,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal hu,ENNReal.toReal_ofReal (by positivity)]
  simp only [A,B,vol _ (w/4) (by positivity),vol _ (r+1/2) (by linarith),
    vol _ (r-1/2) (by linarith),Finset.sum_const,nsmul_eq_mul] at hv
  have hh : (S.card:ℝ)*(w/4)^3 ≤ (r+1/2)^3-(r-1/2)^3 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<Real.pi*4/3 by positivity)
    rw [sub_mul,mul_assoc]
    exact hv
  rw [cost,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (R-1),pow_le_pow_left₀ (show 0 ≤ r by linarith) hhi 2]

theorem shell_cover (hr : 1 ≤ R) {r : ℝ} (hlo : R ≤ r) (hhi : r ≤ 5*R)
    (hw : 0 < w) (hw' : w ≤ 1/4) :
    ∃ S : Finset Space, ↑S ⊆ shell r ∧ (S.card:ℝ) ≤ cost w * R^2 ∧
      ∀ x ∈ shell r, ∃ z ∈ S, x ∈ cube z w := by
  classical
  let pack (S : Finset Space) := ↑S ⊆ shell r ∧
    Set.PairwiseDisjoint (S : Set Space) (fun z => Metric.ball z (w/4))
  let sizes := {n : ℕ | ∃ S : Finset Space, pack S ∧ S.card = n}
  have hn : sizes.Nonempty := ⟨0,∅,by simp [pack]⟩
  have hb : BddAbove sizes := by
    obtain ⟨m,hm⟩ := exists_nat_gt (cost w * R^2)
    refine ⟨m,?_⟩
    rintro _ ⟨S,hS,rfl⟩
    exact_mod_cast ((shell_packing hr hlo hhi hw hw' hS.1 hS.2).trans hm.le)
  obtain ⟨S,hS,he⟩ := Nat.sSup_mem hn hb
  refine ⟨S,hS.1,shell_packing hr hlo hhi hw hw' hS.1 hS.2,fun x hx => ?_⟩
  by_contra! h
  have hfar (z) (hz : z ∈ S) : w/2 ≤ dist x z := by
    by_contra! he'
    apply h z hz
    intro i
    change |(x-z) i| ≤ _
    rw [← Real.norm_eq_abs]
    rw [dist_eq_norm] at he'
    exact (PiLp.norm_apply_le (x-z) i).trans he'.le
  have hx' : x ∉ S := by
    intro hm
    have := hfar _ hm
    rw [dist_self] at this
    linarith
  have hi : pack (insert x S) := by
    unfold pack
    rw [Finset.coe_insert]
    refine ⟨insert_subset hx hS.1,?_⟩
    rw [Set.pairwiseDisjoint_insert_of_notMem hx']
    refine ⟨hS.2, fun y hy => Metric.ball_disjoint_ball ?_⟩
    linarith [hfar y hy]
  have hm := le_csSup hb (show (insert x S).card ∈ sizes from ⟨_,hi,rfl⟩)
  rw [Finset.card_insert_of_notMem hx',he] at hm
  omega

/-- The 3D Euclidean norm is at most twice the maximum coordinate norm. -/
theorem sup_bound {u v : Space} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, |u i-v i| ≤ d) : ‖u-v‖ ≤ 2*d := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
  simp only [Real.norm_eq_abs,PiLp.sub_apply,sq_abs,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin] at *
  norm_num at hh
  linarith [sq_nonneg d]

theorem norm_bound {z : Space} {d : ℝ} (hd : 0 ≤ d) (hz : z ∈ layers R d) :
    ‖z‖ ≤ 5*R + 1/8 ∨ 2*R ≤ d := by
  rcases hz with hz | hz
  · have h := (abs_le.mp (show |‖z‖-(R+d)| ≤ 1/8 from hz)).2
    by_cases h' : 2*R ≤ d
    · exact Or.inr h'
    exact Or.inl (by linarith)
  · exact Or.inl (by linarith [(abs_le.mp (show |‖z‖-(5*R-d)| ≤ 1/8 from hz)).2])

theorem layer_gap (hr : 1 ≤ R) {z y : Space}
    (hz : z ∈ layers R 2) (hy : y ∈ layers R (1/2)) : 5/4 ≤ ‖z-y‖ := by
  have h := abs_le.mp (abs_norm_sub_norm_le z y)
  simp only [layers,shell,mem_union,mem_ofPred_eq,abs_le] at hz hy
  rcases hz with hz | hz <;> rcases hy with hy | hy <;> linarith

theorem cube_far (hr : 1 ≤ R) (hH : 16*R ≤ H) (hw : 0 < w) (hw' : w ≤ 1/4)
    {z y u : Space} (hz : z ∈ layers R 2) (hy : y ∈ layers R (1/2))
    (hu : u ∈ cube z w) : Far H w u y := by
  intro m
  by_contra! hm
  have hnu : ‖u-z‖ ≤ w := by
    have hh := sup_bound (show (0:ℝ) ≤ w/2 by positivity) hu
    linarith
  have uz : ‖z‖ ≤ 5*R+1/8 := by
    simp only [layers,shell,mem_union,mem_ofPred_eq,abs_le] at hz
    rcases hz with h | h <;> linarith
  have uy := (norm_bound (by norm_num : (0:ℝ) ≤ 1/2) hy).resolve_right (by linarith)
  have he (i : Fin 3) : m i = 0 := by
    have hu' : |u i| ≤ ‖u‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le u i
    have hy' : |y i| ≤ ‖y‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le y i
    have h0 := abs_lt.mp (hm i)
    have h₁ := abs_le.mp (abs_norm_sub_norm_le u z)
    have h₂ := abs_le.mp hu'
    have h₃ := abs_le.mp hy'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have hn : (m i:ℝ) ≤ -1 := by exact_mod_cast (show m i ≤ -1 by omega)
      linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ H by linarith)]
    · have hn : (1:ℝ) ≤ m i := by exact_mod_cast (show 1 ≤ m i by omega)
      linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ H by linarith)]
  have hd := sup_bound (u := u) (v := y) hw.le (fun i => by simpa [he i] using (hm i).le)
  have hh := norm_sub_le_norm_sub_add_norm_sub z u y
  rw [norm_sub_rev z u] at hh
  linarith [layer_gap hr hz hy]

/-- Both second layers of one auxiliary torus share the same cover.
The estimate on separation includes all periodic images of the pins. -/
theorem layer_cover (hr : 1 ≤ R) (hH : 16*R ≤ H) (hw : 0 < w) (hw' : w ≤ 1/4) :
    ∃ S : Finset Space, (S.card:ℝ) ≤ 2*cost w*R^2 ∧
      (∀ x ∈ layers R 2, ∃ z ∈ S, x ∈ cube z w) ∧
      (∀ z ∈ S, ∀ x ∈ cube z w, ∀ y ∈ layers R (1/2), Far H w x y) := by
  classical
  obtain ⟨A,hA,hA',a⟩ := shell_cover (r := R+2) hr (by linarith) (by linarith) hw hw'
  obtain ⟨B,hB,hB',b⟩ := shell_cover (r := 5*R-2) hr (by linarith) (by linarith) hw hw'
  refine ⟨A ∪ B,?_,?_,?_⟩
  · have hs : ((A ∪ B).card:ℝ) ≤ (A.card:ℝ)+B.card := by
      exact_mod_cast Finset.card_union_le A B
    linarith
  · rintro x (hx | hx)
    · obtain ⟨z,hz,h⟩ := a x hx
      exact ⟨z,Finset.mem_union_left _ hz,h⟩
    · obtain ⟨z,hz,h⟩ := b x hx
      exact ⟨z,Finset.mem_union_right _ hz,h⟩
  · intro z hz x hx y hy
    have h : z ∈ layers R 2 := (Finset.mem_union.mp hz).imp (fun h => hA h) (fun h => hB h)
    exact cube_far hr hH hw hw' h hy hx

/-- A collar of cylinder width b protects at least b in physical radius.
This uses the rising coordinate, including the reflected time. -/
theorem radial_support (hr : 0 < R) (hb : 0 < b) (v : Bool) {r : ℝ}
    (h : radial R hb x v r ≠ 1) : R+b < r ∧ r < 5*R-b := by
  have hh : R < r ∧ r < 5*R := by
    by_contra! hn
    exact h (radial_unit hr hb v (or_iff_not_imp_left.mpr (fun ht => hn (lt_of_not_ge ht))))
  have h₁ : 1 < r/R := (lt_div_iff₀ hr).mpr (by linarith [hh.1])
  have h₂ : r/R < 5 := (div_lt_iff₀ hr).mpr (by linarith [hh.2])
  have ht : clock R r = R * Real.log (r/R) := by
    rw [clock,min_eq_right h₂.le,max_eq_right h₁.le]
  have hd : b < gap R (arc R v (clock R r)) :=
    lt_of_not_ge fun he => h (buffered_ratio hb he)
  obtain ⟨hp,hq⟩ := clock_mem hr r
  have hb' : b < clock R r ∧ b < halfTime R - clock R r := by
    simp only [gap,lt_min_iff] at hd
    have hl := halfTime_pos hr
    cases v
    · simp only [arc,Bool.false_eq_true,ite_false,abs_of_nonneg hp,
        abs_of_nonpos (sub_nonpos.mpr hq)] at hd
      exact ⟨hd.1,by linarith [hd.2.1]⟩
    · simp only [arc,ite_true,period] at hd
      have hh₁ := hd.2.1
      have hh₂ := hd.2.2
      rw [abs_of_nonneg (by linarith)] at hh₁
      rw [abs_of_nonpos (by linarith)] at hh₂
      constructor <;> linarith
  have hh₁ : clock R r ≤ r-R := by
    rw [ht]
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (zero_lt_one.trans h₁)) hr.le).trans_eq ?_
    field_simp
  have hh₂ : halfTime R - clock R r ≤ 5*R-r := by
    rw [halfTime,ht,← mul_sub,← Real.log_div (by norm_num) (zero_lt_one.trans h₁).ne']
    have hr' := hr.trans hh.1
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (show 0 < 5/(r/R) by positivity)) hr.le) ?_
    rw [div_div_eq_mul_div]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.1.le) (sub_nonneg.mpr hh.2.le)]
  constructor <;> linarith [hb'.1,hb'.2]

theorem layers_unchanged (hr : 1 ≤ R) (hb : 4 ≤ b) (v : Bool) {z : Space}
    (hz : z ∈ layers R 2 ∪ layers R (1/2)) :
    radial R (show 0 < b by linarith) x v ‖z‖ = 1 := by
  by_contra hn
  have hm := radial_support (zero_lt_one.trans_le hr) (show 0 < b by linarith) v hn
  simp only [layers,shell,mem_union,mem_ofPred_eq,abs_le] at hz
  rcases hz with ((h|h)|(h|h)) <;> linarith [hm.1,hm.2]

/-- Four separating spheres in all, two on each of the two tori. -/
def boxBudget (w : ℝ) := 4 * cost w

def Covers (H R w : ℝ) (S : Finset Space) :=
  (∀ x ∈ layers R 2, ∃ z ∈ S, x ∈ cube z w) ∧
    (∀ z ∈ S, ∀ x ∈ cube z w, ∀ y ∈ layers R (1/2), Far H w x y)

/-- Use the fixed distance theorem only on an admissible set of boxes.
No bound on the number of boxes is a property of this input. -/
structure PinLaw (Ω : Type) (u H R w κ : ℝ) where
  n : ℕ
  torus : Measure (Fin n → ℝ)
  pinned : Ω → Measure (Fin n → ℝ)
  insertion : (Fin n → ℝ) → ℝ
  nonneg : ∀ x, 0 ≤ insertion x
  finite : Integrable insertion torus
  integral : (∫ x, insertion x ∂torus) = u
  fixedDistance : ∀ S : Finset Space, Covers H R w S → ∀ ω s, MeasurableSet s →
    pinned ω s ≤ ENNReal.ofReal (Real.exp (κ * S.card)) * torus s

def PinLaw.layer {Ω : Type} {u κ : ℝ} (P : PinLaw Ω u H R w κ) {S : Finset Space}
    (h : Covers H R w S) : Layer Ω u κ :=
  ⟨S.card,P.n,P.torus,P.pinned,P.insertion,P.nonneg,P.finite,P.integral,P.fixedDistance S h⟩

variable {ε V B D κ : ℝ} {A X Y : Bool → Law}

/-- Domain Markov input on a mesh small enough for the prescribed
layers. The restrictions are applied separately under base and test. -/
structure PinData (A X Y : Bool → Law) (ε V B D H R w κ : ℝ) where
  chart : Pair A ε V B D
  left : Pair X ε V B D
  right : Pair Y ε V B D
  Ω : Type
  measurable : MeasurableSpace Ω
  ν : Measure Ω
  prob : IsProbabilityMeasure ν
  first : PinLaw Ω left.value H R w κ
  second : PinLaw Ω right.value H R w κ
  disintegrate : (∫ ω, (∫ y, first.insertion y ∂first.pinned ω) *
    (∫ y, second.insertion y ∂second.pinned ω) ∂ν) = chart.value

theorem PinData.separation (P : PinData A X Y ε V B D H R w κ)
    (hr : 1 ≤ R) (hH : 16*R ≤ H) (hw : 0 < w) (hw' : w ≤ 1/4)
    {N : ℝ} (hN : boxBudget w ≤ N) : Nonempty (Separation A X Y ε V B D R κ N) := by
  obtain ⟨S,hc,hcover⟩ := layer_cover hr hH hw hw'
  refine ⟨⟨P.chart,P.left,P.right,P.Ω,P.measurable,P.ν,P.prob,
    P.first.layer (S := S) hcover,P.second.layer (S := S) hcover,?_,P.disintegrate⟩⟩
  change (S.card:ℝ) + S.card ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hN (sq_nonneg R))
  unfold boxBudget
  linarith

theorem buffers_from_geometry {lam mu : ℝ} {L : Lattices lam mu} {hH : 0 < H}
    {budget : Budget} {P : Cubes L hH} {a : ℕ → ℝ}
    {hb : 0 < b} {ha : ∀ i, a i ∈ Icc (1:ℝ) 5} {C : ℕ → Cartesian R lam mu}
    (hr : 1 ≤ R) (hh : 16*R ≤ H) (hw : 0 < w) (hw' : w ≤ 1/4)
    (hN : boxBudget w ≤ budget.boxes)
    (h : ∀ᶠ i in atTop, Nonempty (PinData ((C i).law (ramp R hb) (ha i))
      ((P.T i).auxiliary (zero_lt_one.trans_le hr) hb (ha i) P.hl mu false)
      ((P.T i).auxiliary (zero_lt_one.trans_le hr) hb (ha i) P.hl mu true)
      (P.T i).ε V B D H R w budget.perBox)) :
    BufferInput budget P (zero_lt_one.trans_le hr) hb ha C V B D :=
  h.mono fun _ hi => hi.some.separation hr hh hw hw' hN

end Ordered.Profile
