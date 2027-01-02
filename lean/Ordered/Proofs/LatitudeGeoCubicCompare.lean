-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicFlat

/-! Comparison of the graph Green function with the lattice Green function in a flat ball, by the maximum principle. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Set
open scoped Topology Classical
namespace Ordered.CubicWindow
open Charts Thermal
namespace Flat

variable {I : Type*} [Fintype I] {G : Mesh I} {h : ℝ} {site : I → Lattice} {on : I → Prop}
  {Z : Set Lattice} (X : Flat G h site on Z) {A : ℝ}

omit [Fintype I] in
theorem room_move {i : I} {r s t : ℝ} (hr : Room h site Z i r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t ≤ r)
    {j : I} (hj : gap h (center h site i) (site j) ≤ t^2) : Room h site Z j s := by
  intro z hz
  apply hr
  have h1 := gap_move (d := center h site i) hs ht hz hj
  exact h1.trans_le (pow_le_pow_left₀ (by linarith) hst 2)

theorem gap_next {c : Fin 3 → ℝ} {r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) {z : Lattice} (hz : gap h c z < r^2) (d : Cubic.Direction) :
    gap h c (Grid.step z d) < (r+h)^2 := by
  obtain ⟨k,b⟩ := d
  have h1 := abs_le_of_sq_le_sq ((coord_le h c z k).trans hz.le) hr
  obtain ⟨h2,h3⟩ := abs_le.mp h1
  rw [gap_step]
  cases b <;> simp <;> nlinarith

/-- The error of the comparison. -/
def error (h : ℝ) (site : I → Lattice) (on : I → Prop) (C : I → I → ℝ) (i : I) (z : Lattice) : ℝ :=
  lift site on (C i) z - E h (z - site i)

omit [Fintype I] in
theorem lap_translate (u : Lattice → ℝ) (p z : Lattice) : lap h (fun x => u (x - p)) z = lap h u (z - p) := by
  unfold lap
  apply Finset.sum_congr rfl
  intro d _
  have : Grid.step z d - p = Grid.step (z - p) d := by
    funext k
    by_cases hk : k = d.1
    · simp only [Pi.sub_apply,Grid.step,ite_eq_left hk]
      ring
    · simp only [Pi.sub_apply,Grid.step,ite_eq_right hk]
  simp only [this]

def compareConst (A ρ : ℝ) : ℝ := max (farConst A (ρ/4)) (34992/ρ)

include X

theorem error_equation (g : G.Valid) {i : I} (hi : on i) {z : Lattice} (hz : z ∈ Z) :
    error h site on g.C i z + lap h (error h site on g.C i) z = 0 := by
  have hp := X.pos
  obtain ⟨j,hj,rfl⟩ := X.node z hz
  have h1 : g.C i j + G.lap (g.C i) j = G.delta i j := by
    have h2 := congrFun (g.solve (G.delta i)) j
    have h3 : g.iso.symm (G.delta i) = g.C i := funext fun k => g.C_symm i k
    rw [h3] at h2
    exact h2
  rw [X.row (g.C i) hj hz] at h1
  have h4 : lap h (error h site on g.C i) (site j) = lap h (lift site on (g.C i)) (site j) -
      lap h (E h) (site j - site i) := by
    rw [← lap_translate (E h) (site i) (site j),← lap_sub]
    rfl
  have h5 := E_equation hp (site j - site i)
  have h6 : G.delta i j = Walk.hit (site j - site i) 0/h^3 := by
    unfold Mesh.delta Walk.hit
    by_cases hij : j = i
    · subst j
      rw [ite_eq_left rfl,ite_eq_left (sub_self _),X.weight i hj hz,one_div]
    · have : ¬site j - site i = 0 := fun h0 => hij (X.inj _ _ hj hi (sub_eq_zero.mp h0))
      rw [ite_eq_right hij,ite_eq_right this,zero_div]
  rw [h4,error,X.lift_at _ hj]
  linarith

variable (hp : MarkovHeatSemigroup G.w G.matrix G.kernel A)
include hp

omit X in
theorem compare_nn {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ compareConst A ρ := by
  have : 0 ≤ 34992/ρ := by positivity
  exact this.trans (le_max_right _ _)

theorem layer (g : G.Valid) {i j : I} (hi : on i) (hj : on j) {ρ : ℝ} (hρ : 0 < ρ) (hh : h ≤ ρ/4)
    (hroom : Room h site Z i (2*ρ)) (h1 : (ρ-h)^2 ≤ gap h (center h site i) (site j))
    (h2 : gap h (center h site i) (site j) ≤ (ρ+h)^2) : g.C i j ≤ farConst A (ρ/4) := by
  have hpos := X.pos
  apply X.green_far hp g hi hj (by positivity)
  · exact room_move hroom (by positivity) (le_refl 0) (by linarith) (by rw [gap_self]; norm_num)
  · exact room_move hroom (by positivity) (by positivity : 0 ≤ ρ+h) (by linarith) h2
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) h1
    linarith

/-- The difference of the two Green functions is bounded in the ball. -/
theorem compare (g : G.Valid) {i : I} (hi : on i) {ρ : ℝ} (hρ : 0 < ρ) (hh : h ≤ ρ/4)
    (hroom : Room h site Z i (2*ρ)) (z : Lattice) (hz : gap h (center h site i) z < ρ^2) :
    |error h site on g.C i z| ≤ compareConst A ρ := by
  have hpos := X.pos
  let c := center h site i
  let S := (gap_finite hpos c (ρ^2)).toFinset
  have hS (x) : x ∈ S ↔ gap h c x < ρ^2 := by simp [S]
  have hSZ (x) (hx : x ∈ S) : x ∈ Z := hroom x (((hS x).mp hx).trans_le
    (pow_le_pow_left₀ hρ.le (by linarith) 2))
  have hM : 0 ≤ compareConst A ρ := compare_nn hp hρ
  have hb (x : Lattice) (hx : x ∈ S) (d : Cubic.Direction) (hd : Grid.step x d ∉ S) :
      |error h site on g.C i (Grid.step x d)| ≤ compareConst A ρ := by
    obtain ⟨j,hj,hs⟩ := X.next x (hSZ x hx) d
    have h1 : ρ^2 ≤ gap h c (site j) := by
      rw [hs]
      exact not_lt.mp fun hlt => hd ((hS _).mpr hlt)
    have h2 : gap h c (site j) ≤ (ρ+h)^2 := by
      rw [hs]
      exact (gap_next hpos hρ.le ((hS x).mp hx) d).le
    have h3 := X.layer hp g hi hj hρ hh hroom
      ((pow_le_pow_left₀ (by linarith) (by linarith) 2).trans h1) h2
    have h4 := green_nn hp g i j
    have h5 : ‖pt h (site j - site i)‖^2 = gap h c (site j) := by
      rw [← gap_origin]
      apply Finset.sum_congr rfl
      intro k _
      simp [c,center]
      ring
    have h6 : ρ ≤ ‖pt h (site j - site i)‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rwa [h5]
    have h7 := E_near hpos (le_refl 0) (site j - site i) (pt h (site j - site i)) fun k => by
      simp [pt_apply]
    have h8 : E h (site j - site i) ≤ 34992/ρ := by
      rw [le_div_iff₀ hρ]
      refine (mul_le_mul_of_nonneg_left h6 (E_nn hpos _)).trans ?_
      linarith
    have h9 := E_nn hpos (site j - site i)
    have m1 : farConst A (ρ/4) ≤ compareConst A ρ := le_max_left _ _
    have m2 : 34992/ρ ≤ compareConst A ρ := le_max_right _ _
    rw [← hs,error,X.lift_at _ hj,abs_le]
    constructor <;> linarith
  have hsum (u : Lattice → ℝ) (x : Lattice) : ∑ d, (1/h^2)*(u x - u (Grid.step x d)) = lap h u x :=
    Finset.sum_congr rfl fun d _ => by ring
  have hx := (hS z).mpr hz
  rw [abs_le]
  constructor
  · have := maximum (nb := Grid.step) (c := fun _ _ => 1/h^2) (A := S) (fun _ _ _ => by positivity)
      (fun x => -error h site on g.C i x) hM (fun x hx => by
        rw [hsum fun x => -error h site on g.C i x]
        have h1 := X.error_equation g hi (hSZ x hx)
        have h2 := lap_mul h (-1) (error h site on g.C i) x
        simp only [neg_mul,one_mul] at h2
        rw [h2]
        linarith) (fun x hx d => by
        by_cases hd : Grid.step x d ∈ S
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr (by linarith [(abs_le.mp (hb x hx d hd)).1]))) z hx
    linarith
  · exact maximum (nb := Grid.step) (c := fun _ _ => 1/h^2) (A := S) (fun _ _ _ => by positivity)
      (error h site on g.C i) hM (fun x hx => by
        rw [hsum]
        exact (X.error_equation g hi (hSZ x hx)).le) (fun x hx d => by
        by_cases hd : Grid.step x d ∈ S
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr (abs_le.mp (hb x hx d hd)).2)) z hx

/-- The graph Green function is bounded outside the ball, also on the other copy. -/
theorem outside (g : G.Valid) {i : I} (hi : on i) {ρ : ℝ} (hρ : 0 < ρ) (hh : h ≤ ρ/4)
    (hroom : Room h site Z i (2*ρ)) (j : I) (hj : ¬Near h site on i ρ j) :
    g.C i j ≤ compareConst A ρ := by
  have hpos := X.pos
  let S := univ.filter fun j => ¬Near h site on i ρ j
  refine maximum (nb := fun _ k => k) (c := fun j k => G.c j k/G.w j) (A := S)
    (fun j _ k => div_nonneg (g.nonneg j k) (g.pos j).le) (g.C i) (compare_nn hp hρ) ?_ ?_ j (by simp [S,hj])
  · intro k hk
    have hki : k ≠ i := by
      rintro rfl
      have : ¬Near h site on k ρ k := by simpa [S] using hk
      exact this ⟨hi,by rw [gap_self]; positivity⟩
    have h2 := congrFun (g.solve (G.delta i)) k
    have h3 : g.iso.symm (G.delta i) = g.C i := funext fun k => g.C_symm i k
    rw [h3] at h2
    change g.C i k + G.lap (g.C i) k = G.delta i k at h2
    have h4 : G.delta i k = 0 := by simp [Mesh.delta,hki]
    have h5 : ∑ l, G.c k l/G.w k*(g.C i k - g.C i l) = G.lap (g.C i) k := by
      rw [Mesh.lap,Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h5,h2,h4]
  · intro k hk l
    have hk' : ¬Near h site on i ρ k := by simpa [S] using hk
    by_cases hl : Near h site on i ρ l
    · have hlZ : site l ∈ Z := hroom _ (hl.2.trans_le (pow_le_pow_left₀ hρ.le (by linarith) 2))
      by_cases hc : G.c k l = 0
      · exact Or.inl (by rw [hc,zero_div])
      · right; right
        rw [← g.symm k l,X.edge l k hl.1 hlZ] at hc
        obtain ⟨hkon,d,hd⟩ : on k ∧ ∃ d, Grid.step (site l) d = site k := by
          by_contra hn
          exact hc (ite_eq_right hn)
        have h1 : ρ^2 ≤ gap h (center h site i) (site k) := not_lt.mp fun hlt => hk' ⟨hkon,hlt⟩
        refine (X.layer hp g hi hl.1 hρ hh hroom ?_ ?_).trans (le_max_left _ _)
        · by_contra! h2
          have h3 := gap_next hpos (by linarith : 0 ≤ ρ-h) h2 d
          rw [hd,sub_add_cancel] at h3
          linarith
        · exact hl.2.le.trans (pow_le_pow_left₀ hρ.le (by linarith) 2)
    · exact Or.inr (Or.inl (by simp [S,hl]))

/-- The regular part is Lipschitz near the first point, uniformly in the spacing. -/
theorem regular (g : G.Valid) {i : I} (hi : on i) {ρ : ℝ} (hρ : 0 < ρ) (hh : h ≤ ρ/4)
    (hroom : Room h site Z i (2*ρ)) (z y : Lattice) (hz : gap h (center h site i) z < (ρ/4)^2)
    (hy : gap h (center h site i) y < (ρ/4)^2) :
    |error h site on g.C i y - error h site on g.C i z| ≤
      32*compareConst A ρ/ρ * ∑ j, |h * y j - h * z j| := by
  have h4 : 4*(ρ/4) = ρ := by ring
  have := lipschitz X.pos hh (compare_nn hp hρ) (error h site on g.C i) (center h site i)
    (fun x hx => X.error_equation g hi (hroom x (by
      rw [h4] at hx
      exact hx.trans_le (pow_le_pow_left₀ hρ.le (by linarith) 2))))
    (fun x hx => X.compare hp g hi hρ hh hroom x (by rwa [h4] at hx)) z y hz hy
  refine this.trans_eq ?_
  congr 1
  field_simp
  ring

omit hp in
/-- At the diagonal. -/
theorem diagonal_error (g : G.Valid) {i : I} (hi : on i) : error h site on g.C i (site i) = g.C i i - E h 0 := by
  rw [error,X.lift_at _ hi,sub_self]

end Flat
end Ordered.CubicWindow
end
