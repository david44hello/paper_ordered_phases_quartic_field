-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicSum
public import Ordered.Proofs.LatitudeHeatTail
public import Ordered.Proofs.LatitudeHeatResolvent

/-! A finite graph with a region in which it is the cubic lattice. Transport of rows to the lattice, exterior mass of the walk and the Green function away from the diagonal. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Set
open scoped Topology Classical
namespace Ordered.CubicWindow
open Charts Thermal

variable {I : Type*} [Fintype I]

/-- The vertices with `on` carry lattice labels. On labels in Z the graph is the cubic lattice. -/
structure Flat (G : Mesh I) (h : ℝ) (site : I → Lattice) (on : I → Prop) (Z : Set Lattice) : Prop where
  pos : 0 < h
  node : ∀ z ∈ Z, ∃ j, on j ∧ site j = z
  next : ∀ z ∈ Z, ∀ d, ∃ j, on j ∧ site j = Grid.step z d
  inj : ∀ i j, on i → on j → site i = site j → i = j
  weight : ∀ i, on i → site i ∈ Z → G.w i = h^3
  edge : ∀ i j, on i → site i ∈ Z → G.c i j = if on j ∧ ∃ d, Grid.step (site i) d = site j then h else 0

namespace Flat
variable {G : Mesh I} {h : ℝ} {site : I → Lattice} {on : I → Prop} {Z : Set Lattice}
  (X : Flat G h site on Z)

/-- A function on the graph read on the lattice. -/
def lift (site : I → Lattice) (on : I → Prop) (u : I → ℝ) (z : Lattice) : ℝ :=
  if hz : ∃ j, on j ∧ site j = z then u hz.choose else 0

include X

theorem lift_at (u : I → ℝ) {j : I} (hj : on j) : lift site on u (site j) = u j := by
  have hz : ∃ k, on k ∧ site k = site j := ⟨j,hj,rfl⟩
  rw [lift,dite_eq_left hz]
  exact congrArg u (X.inj _ _ hz.choose_spec.1 hj hz.choose_spec.2)

theorem row (u : I → ℝ) {i : I} (hi : on i) (hz : site i ∈ Z) :
    G.lap u i = lap h (lift site on u) (site i) := by
  have hp := X.pos
  choose nb hon hs using X.next (site i) hz
  have hn : Function.Injective nb := fun d e hde => Grid.step_inj (site i) (by rw [← hs d,← hs e,hde])
  have hsum : ∑ j, G.c i j * (u i - u j) = ∑ d, h * (u i - u (nb d)) := by
    rw [← Finset.sum_image (s := univ) (g := nb) (f := fun j => h*(u i - u j)) fun _ _ _ _ e => hn e]
    symm
    refine (Finset.sum_congr rfl fun j hj => ?_).trans (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_)
    · obtain ⟨d,-,rfl⟩ := Finset.mem_image.mp hj
      rw [X.edge i _ hi hz,ite_eq_left ⟨hon d,d,(hs d).symm⟩]
    · rw [X.edge i j hi hz,ite_eq_right,zero_mul]
      rintro ⟨h1,d,h2⟩
      exact hj (Finset.mem_image.mpr ⟨d,mem_univ _,X.inj _ _ (hon d) h1 ((hs d).trans h2)⟩)
  rw [Mesh.lap,hsum,X.weight i hi hz,lap,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  rw [X.lift_at u hi,← hs d,X.lift_at u (hon d)]
  field_simp

/-- The coordinates of a vertex. -/
def center (h : ℝ) (site : I → Lattice) (i : I) : Fin 3 → ℝ := fun k => h * site i k

omit X [Fintype I] in
theorem gap_self (h : ℝ) (site : I → Lattice) (i : I) : gap h (center h site i) (site i) = 0 := by
  simp [gap,center]

def Room (h : ℝ) (site : I → Lattice) (Z : Set Lattice) (i : I) (r : ℝ) : Prop :=
  ∀ z, gap h (center h site i) z < r^2 → z ∈ Z

/-- Vertices in a ball around i. -/
def Near (h : ℝ) (site : I → Lattice) (on : I → Prop) (i : I) (r : ℝ) (j : I) : Prop :=
  on j ∧ gap h (center h site i) (site j) < r^2

theorem generator_cutoff (g : G.Valid) (i : I) {r : ℝ} (hr : 0 < r) (hroom : Room h site Z i r) (k : I) :
    G.generator (fun j => if Near h site on i r j then gap h (center h site i) (site j)/r^2 else 1) k ≤ 6/r^2 := by
  have hp := X.pos
  let c := center h site i
  let ψ : I → ℝ := fun j => if Near h site on i r j then gap h c (site j)/r^2 else 1
  have h1 (j : I) : ψ j ≤ 1 := by
    unfold ψ
    split
    · rename_i hj
      exact (div_le_one (by positivity)).mpr hj.2.le
    · exact le_rfl
  have h2 (j : I) (hj : on j) : ψ j ≤ gap h c (site j)/r^2 := by
    unfold ψ
    split
    · exact le_rfl
    · rename_i hn
      exact (one_le_div (by positivity)).mpr (not_lt.mp fun hlt => hn ⟨hj,hlt⟩)
  rw [G.generator_apply]
  by_cases hk : Near h site on i r k
  · have hz := hroom _ hk.2
    rw [X.row ψ hk.1 hz]
    have h3 : lap h (fun z => (r^2)⁻¹*gap h c z) (site k) ≤ lap h (lift site on ψ) (site k) := by
      apply Finset.sum_le_sum
      intro d _
      apply div_le_div_of_nonneg_right _ (sq_nonneg h)
      obtain ⟨j,hj,hs⟩ := X.next (site k) hz d
      rw [X.lift_at ψ hk.1,← hs,X.lift_at ψ hj]
      have h4 := h2 j hj
      have h5 : ψ k = gap h c (site k)/r^2 := ite_eq_left hk
      rw [h5,div_eq_inv_mul]
      rw [div_eq_inv_mul] at h4
      linarith
    rw [lap_mul,lap_gap hp.ne'] at h3
    have : (r^2)⁻¹*(-6) = -(6/r^2) := by ring
    linarith
  · have h3 : ψ k = 1 := ite_eq_right hk
    have h4 : 0 ≤ G.lap ψ k := by
      refine div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (g.nonneg k j) ?_) (g.pos k).le
      rw [h3]
      linarith [h1 j]
    have : 0 ≤ 6/r^2 := by positivity
    change -G.lap ψ k ≤ _
    linarith

/-- Mass of the walk outside a flat ball, by the second moment. -/
theorem exterior (g : G.Valid) (i : I) (hi : on i) {r : ℝ} (hr : 0 < r) (hroom : Room h site Z i r)
    {s : ℝ} (hs : 0 < s) :
    ∑ j, G.w j * G.kernel s i j * (if Near h site on i r j then 0 else 1) ≤ 6/r^2*s := by
  have hd := g.flow_drift _ (X.generator_cutoff g i hr hroom) i hs
  have h0 : (if Near h site on i r i then gap h (center h site i) (site i)/r^2 else 1) = 0 := by
    rw [ite_eq_left ⟨hi,by rw [gap_self]; positivity⟩,gap_self,zero_div]
  rw [h0,zero_add] at hd
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hd
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (g.pos j).le (g.kernel_nn hs.le i j))
  dsimp only
  split
  · exact div_nonneg (gap_nn _ _ _) (sq_nonneg r)
  · exact le_rfl

variable {A : ℝ} (hp : MarkovHeatSemigroup G.w G.matrix G.kernel A)
include hp

theorem heat_far (g : G.Valid) {i j : I} (hi : on i) (hj : on j) {r : ℝ} (hr : 0 < r)
    (hri : Room h site Z i r) (hrj : Room h site Z j r)
    (hd : (2*r)^2 ≤ gap h (center h site i) (site j)) {s : ℝ} (hs : 0 < s) :
    G.kernel (s+s) i j ≤ A*(1+s^(-(3:ℝ)/2))*(12/r^2*s) := by
  let B := A*(1+s^(-(3:ℝ)/2))
  have hB : 0 ≤ B := by have := hp.hA₀; positivity
  have hb (x y : I) : G.kernel s x y ≤ B := hp.heat_bound s hs x y
  have hn (x y : I) := g.kernel_nn hs.le x y
  have h1 := X.exterior g i hi hr hri hs
  have h2 := X.exterior g j hj hr hrj hs
  rw [← g.kernel_semi]
  have hsep (k : I) : ¬(Near h site on i r k ∧ Near h site on j r k) := by
    rintro ⟨⟨-,h3⟩,⟨-,h4⟩⟩
    have h5 := square_add (a := fun k' => h * site j k' - h * site k k')
      (b := fun k' => h * site k k' - h * site i k') hr.le hr.le (by
        refine lt_of_eq_of_lt (Finset.sum_congr rfl fun k' _ => ?_) h4
        unfold center
        ring) h3.le
    have h6 : gap h (center h site i) (site j) < (r+r)^2 := by
      refine lt_of_eq_of_lt (Finset.sum_congr rfl fun k' _ => ?_) h5
      unfold center
      ring
    rw [← two_mul] at h6
    linarith
  calc
    _ ≤ ∑ k, (B*(G.w k * G.kernel s i k * (if Near h site on i r k then 0 else 1)) +
        B*(G.w k * G.kernel s j k * (if Near h site on j r k then 0 else 1))) := by
      apply Finset.sum_le_sum
      intro k _
      have hw := (g.pos k).le
      have a1 := mul_nonneg hw (hn i k)
      have a2 := mul_nonneg hw (hn j k)
      rw [g.kernel_symm s k j]
      by_cases hk : Near h site on i r k
      · have hk' : ¬Near h site on j r k := fun hx => hsep k ⟨hk,hx⟩
        rw [ite_eq_left hk,ite_eq_right hk']
        calc
          _ = G.w k * G.kernel s j k * G.kernel s i k := by ring
          _ ≤ G.w k * G.kernel s j k * B := mul_le_mul_of_nonneg_left (hb i k) a2
          _ = _ := by ring
      · rw [ite_eq_right hk]
        have a3 : 0 ≤ B*(G.w k * G.kernel s j k * (if Near h site on j r k then 0 else 1)) :=
          mul_nonneg hB (mul_nonneg a2 (by split <;> norm_num))
        have := mul_le_mul_of_nonneg_left (hb j k) a1
        linarith
    _ = B*(∑ k, G.w k * G.kernel s i k * (if Near h site on i r k then 0 else 1)) +
        B*(∑ k, G.w k * G.kernel s j k * (if Near h site on j r k then 0 else 1)) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _ ≤ B*(6/r^2*s) + B*(6/r^2*s) := add_le_add (mul_le_mul_of_nonneg_left h1 hB) (mul_le_mul_of_nonneg_left h2 hB)
    _ = _ := by unfold B; ring

/-- Constant of the Green function at distance 2r. -/
def farConst (A r : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), 18*A/r^2*(Real.exp (-1*t)*(t+t^(-(1:ℝ)/2)))

omit [Fintype I] X hp in
theorem far_int (A r : ℝ) :
    IntegrableOn (fun t : ℝ => 18*A/r^2*(Real.exp (-1*t)*(t+t^(-(1:ℝ)/2)))) (Ioi 0) := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1:ℝ)) (p := 1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1:ℝ)/2) (p := 1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num)
  refine ((h1.add h2).congr_fun (fun t _ => ?_) measurableSet_Ioi).const_mul _
  simp only [Pi.add_apply,Real.rpow_one]
  ring

theorem green_far (g : G.Valid) {i j : I} (hi : on i) (hj : on j) {r : ℝ} (hr : 0 < r)
    (hri : Room h site Z i r) (hrj : Room h site Z j r)
    (hd : (2*r)^2 ≤ gap h (center h site i) (site j)) : g.C i j ≤ farConst A r := by
  rw [← Mesh.Valid.free_eq hp g]
  have hA := hp.hA₀
  have hb (t : ℝ) (ht : 0 < t) : Real.exp (-1*t)*G.kernel t i j ≤
      18*A/r^2*(Real.exp (-1*t)*(t+t^(-(1:ℝ)/2))) := by
    have h1 := X.heat_far hp g hi hj hr hri hrj hd (half_pos ht)
    rw [add_halves] at h1
    have hx : 0 < √t := Real.sqrt_pos.mpr ht
    have h2 : (t/2)^(-(3:ℝ)/2)*t ≤ 3*t^(-(1:ℝ)/2) := by
      rw [rpow_three (half_pos ht),rpow_one ht,Real.sqrt_div ht.le]
      have h3 : √2^3 ≤ 3 := by
        have h4 : √2^2 = 2 := Real.sq_sqrt (by norm_num)
        have h5 : √2 ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
        calc
          √2^3 = √2^2*√2 := by ring
          _ ≤ 3 := by rw [h4]; linarith
      have h4 : ((√t/√2)^3)⁻¹*t = √2^3*(√t)⁻¹ := by
        have : t = √t*√t := (Real.mul_self_sqrt ht.le).symm
        nth_rw 2 [this]
        field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have h6 : G.kernel t i j ≤ 18*A/r^2*(t+t^(-(1:ℝ)/2)) := by
      refine h1.trans ?_
      have h7 : 0 ≤ t^(-(1:ℝ)/2) := by positivity
      have h8 : (1+(t/2)^(-(3:ℝ)/2))*t ≤ 3*(t+t^(-(1:ℝ)/2)) := by linarith
      calc
        _ = 6*A/r^2*((1+(t/2)^(-(3:ℝ)/2))*t) := by ring
        _ ≤ 6*A/r^2*(3*(t+t^(-(1:ℝ)/2))) := mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = _ := by ring
    calc
      _ ≤ Real.exp (-1*t)*(18*A/r^2*(t+t^(-(1:ℝ)/2))) := mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
      _ = _ := by ring
  have hc : Continuous fun t => G.kernel t i j :=
    continuous_iff_continuousAt.mpr fun t => (hp.hasDeriv i j t).continuousAt
  have hint : IntegrableOn (fun t => Real.exp (-1*t)*G.kernel t i j) (Ioi 0) := by
    refine (far_int A r).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (g.kernel_nn (le_of_lt ht) i j))]
    exact hb t ht
  exact setIntegral_mono_on hint (far_int A r) measurableSet_Ioi hb

omit X in
theorem green_nn (g : G.Valid) (i j : I) : 0 ≤ g.C i j := by
  rw [← Mesh.Valid.free_eq hp g]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.exp_pos _).le (g.kernel_nn (le_of_lt ht) i j)

end Flat
end Ordered.CubicWindow
end
