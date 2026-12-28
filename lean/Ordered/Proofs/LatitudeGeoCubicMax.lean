-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsWalk
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Std.Tactic.BVDecide.Normalize.Bool

/-! Maximum principle and Lipschitz estimate for the mass-one lattice equation. The Lipschitz estimate uses a reflection and a quadratic barrier. -/
@[expose] public section
noncomputable section
open Finset
namespace Ordered.CubicWindow
open Charts

/-- A finite maximum principle for the mass-one equation. -/
theorem maximum {S D : Type*} [Fintype D] (nb : S → D → S) (c : S → D → ℝ)
    (A : Finset S) (hc : ∀ z ∈ A, ∀ d, 0 ≤ c z d) (u : S → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ z ∈ A, u z + ∑ d, c z d * (u z - u (nb z d)) ≤ 0)
    (hb : ∀ z ∈ A, ∀ d, c z d = 0 ∨ nb z d ∈ A ∨ u (nb z d) ≤ B) : ∀ z ∈ A, u z ≤ B := by
  by_contra! h
  obtain ⟨p,hp,h₀⟩ := h
  obtain ⟨z,hz,hm⟩ := A.exists_max_image u ⟨p,hp⟩
  have hbig : B < u z := h₀.trans_le (hm p hp)
  have hs : 0 ≤ ∑ d, c z d * (u z - u (nb z d)) := Finset.sum_nonneg fun d _ => by
    rcases hb z hz d with h | h | h
    · simp [h]
    · exact mul_nonneg (hc z hz d) (sub_nonneg.mpr (hm _ h))
    · exact mul_nonneg (hc z hz d) (by linarith)
  linarith [hu z hz]

/-- The positive lattice Laplacian. -/
def lap (h : ℝ) (u : Lattice → ℝ) (z : Lattice) : ℝ :=
  ∑ d : Cubic.Direction, (u z - u (Grid.step z d)) / h^2

/-- Squared Euclidean distance of a scaled lattice point from c. -/
def gap (h : ℝ) (c : Fin 3 → ℝ) (y : Lattice) : ℝ := ∑ j, (h * y j - c j)^2

theorem gap_nn (h : ℝ) (c : Fin 3 → ℝ) (y : Lattice) : 0 ≤ gap h c y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coord_le (h : ℝ) (c : Fin 3 → ℝ) (y : Lattice) (k : Fin 3) :
    (h * y k - c k)^2 ≤ gap h c y :=
  Finset.single_le_sum (f := fun j => (h * y j - c j)^2) (fun _ _ => sq_nonneg _) (mem_univ k)

theorem gap_finite {h : ℝ} (hh : 0 < h) (c : Fin 3 → ℝ) (r : ℝ) :
    {y : Lattice | gap h c y < r}.Finite := by
  refine (Set.Finite.pi' (t := fun j : Fin 3 =>
    Set.Icc ⌊(c j - (|r|+1))/h⌋ ⌈(c j + (|r|+1))/h⌉) fun j => Set.finite_Icc _ _).subset ?_
  intro y hy j
  have h1 := (coord_le h c y j).trans_lt hy
  have h2 : |h * y j - c j| ≤ |r|+1 := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith [le_abs_self r, abs_nonneg r]
  obtain ⟨h3,h4⟩ := abs_le.mp h2
  constructor
  · exact Int.floor_le_iff.mpr ((div_le_iff₀ hh).mpr (by linarith) |>.trans_lt (lt_add_one _))
  · exact Int.le_ceil_iff.mpr ((sub_one_lt _).trans_le ((le_div_iff₀ hh).mpr (by linarith)))

theorem step_same (z : Lattice) (k : Fin 3) (b : Bool) :
    Grid.step z (k,b) k = z k + (if b then 1 else -1) := by simp [Grid.step]

theorem step_other (z : Lattice) {j k : Fin 3} (h : j ≠ k) (b : Bool) :
    Grid.step z (k,b) j = z j := by simp [Grid.step,h]

theorem gap_step (h : ℝ) (c : Fin 3 → ℝ) (z : Lattice) (k : Fin 3) (b : Bool) :
    gap h c (Grid.step z (k,b)) = gap h c z +
      ((if b then 1 else -1) * (2*h*(h * z k - c k)) + h^2) := by
  have he (j : Fin 3) : (h * ((Grid.step z (k,b) j : ℤ) : ℝ) - c j)^2 = (h * z j - c j)^2 +
      if j = k then ((if b then 1 else -1) * (2*h*(h * z k - c k)) + h^2) else 0 := by
    by_cases hj : j = k
    · subst j
      rw [step_same]
      cases b <;> simp <;> ring
    · rw [step_other z hj]
      simp [hj]
  simp only [gap,he,Finset.sum_add_distrib]
  simp

theorem lap_split (h : ℝ) (u : Lattice → ℝ) (z : Lattice) :
    lap h u z = ∑ k : Fin 3, ((u z - u (Grid.step z (k,true)))/h^2 +
      (u z - u (Grid.step z (k,false)))/h^2) := by
  simp [lap,Fintype.sum_prod_type]

theorem lap_gap {h : ℝ} (hh : h ≠ 0) (c : Fin 3 → ℝ) (z : Lattice) : lap h (gap h c) z = -6 := by
  have hs (k : Fin 3) : (gap h c z - gap h c (Grid.step z (k,true)))/h^2 +
      (gap h c z - gap h c (Grid.step z (k,false)))/h^2 = -2 := by
    rw [gap_step,gap_step]
    simp
    field_simp
    ring
  rw [lap_split]
  simp only [hs]
  norm_num

/-- The barrier of the reflection argument. -/
def barrier (h : ℝ) (c : Fin 3 → ℝ) (k : Fin 3) (r : ℝ) (y : Lattice) : ℝ :=
  gap h c y / r^2 + 8*((h * y k - c k)/r) - 4*((h * y k - c k)/r)^2

theorem lap_barrier {h r : ℝ} (hh : h ≠ 0) (hr : r ≠ 0) (c : Fin 3 → ℝ) (k : Fin 3) (z : Lattice) :
    lap h (barrier h c k r) z = 2/r^2 := by
  have hs (j : Fin 3) : ((barrier h c k r z - barrier h c k r (Grid.step z (j,true)))/h^2 +
      (barrier h c k r z - barrier h c k r (Grid.step z (j,false)))/h^2) =
      -2/r^2 + if j = k then 8/r^2 else 0 := by
    unfold barrier
    rw [gap_step,gap_step]
    by_cases hj : j = k
    · subst j
      rw [step_same,step_same]
      simp
      field_simp
      ring
    · rw [step_other z (Ne.symm hj),step_other z (Ne.symm hj)]
      simp [hj]
      field_simp
      ring
  rw [lap_split]
  simp only [hs,Finset.sum_add_distrib]
  simp
  ring

/-- Reflection in the plane of coordinate k with 2y = p. -/
def flip (k : Fin 3) (p : ℤ) (y : Lattice) : Lattice := Function.update y k (p - y k)

theorem flip_step (k : Fin 3) (p : ℤ) (y : Lattice) (j : Fin 3) (b : Bool) :
    flip k p (Grid.step y (j,b)) = Grid.step (flip k p y) (j,if j = k then !b else b) := by
  funext i
  by_cases hi : i = k
  · subst i
    by_cases hj : j = k
    · subst j
      cases b <;> simp [flip,Grid.step] <;> ring
    · simp [flip,Grid.step,Ne.symm hj]
  · by_cases hj : i = j
    · subst i
      simp [flip,Grid.step,hi]
    · simp [flip,Grid.step,hi,hj]

theorem lap_flip (h : ℝ) (k : Fin 3) (p : ℤ) (u : Lattice → ℝ) (y : Lattice) :
    lap h (fun x => u (flip k p x)) y = lap h u (flip k p y) := by
  rw [lap_split,lap_split]
  apply Finset.sum_congr rfl
  intro j _
  simp only [flip_step]
  by_cases hj : j = k
  · simp [hj]
    ring
  · simp [hj]

theorem gap_flip (h : ℝ) (c : Fin 3 → ℝ) (k : Fin 3) (p : ℤ) (hc : 2*c k = h*p) (y : Lattice) :
    gap h c (flip k p y) = gap h c y := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = k
  · rw [hj]
    simp only [flip,Function.update_self]
    push_cast
    have : h * (p - y k) - c k = -(h * y k - c k) := by linarith
    rw [this,neg_sq]
  · simp [flip,hj]

theorem lap_sub (h : ℝ) (u v : Lattice → ℝ) (z : Lattice) :
    lap h (fun x => u x - v x) z = lap h u z - lap h v z := by
  simp only [lap,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lap_mul (h a : ℝ) (u : Lattice → ℝ) (z : Lattice) :
    lap h (fun x => a * u x) z = a * lap h u z := by
  simp only [lap,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- One-sided Lipschitz bound along a coordinate, by reflection. -/
theorem reflected {h r M : ℝ} (hh : 0 < h) (hhr : h ≤ r) (hM : 0 ≤ M) (u : Lattice → ℝ)
    (c : Fin 3 → ℝ) (k : Fin 3) (p : ℤ) (hc : 2*c k = h*p)
    (hu : ∀ y, gap h c y < r^2 → u y + lap h u y = 0)
    (hb : ∀ y, gap h c y < (r+h)^2 → |u y| ≤ M)
    (y : Lattice) (hy : gap h c y < r^2) (hp : c k < h * y k) :
    u y - u (flip k p y) ≤ 2*M*barrier h c k r y := by
  have hr : 0 < r := hh.trans_le hhr
  let v := fun x => u x - u (flip k p x)
  let w := fun x => v x - 2*M*barrier h c k r x
  let A := (gap_finite hh c (r^2)).toFinset.filter (fun x => c k < h * x k)
  have hA (x) : x ∈ A ↔ gap h c x < r^2 ∧ c k < h * x k := by simp [A]
  suffices hw : ∀ x ∈ A, w x ≤ 0 by
    have := hw y ((hA y).mpr ⟨hy,hp⟩)
    change u y - u (flip k p y) - 2*M*barrier h c k r y ≤ 0 at this
    linarith
  by_contra! hn
  obtain ⟨q,hq,h₀⟩ := hn
  obtain ⟨x,hx,hm⟩ := A.exists_max_image w ⟨q,hq⟩
  have hpos : 0 < w x := h₀.trans_le (hm q hq)
  obtain ⟨hx1,hx2⟩ := (hA x).mp hx
  have he : w x + lap h w x = -(2*M*(barrier h c k r x + 2/r^2)) := by
    have h1 := hu x hx1
    have h2 := hu (flip k p x) (by rw [gap_flip h c k p hc]; exact hx1)
    have h3 : lap h w x = lap h u x - lap h u (flip k p x) - 2*M*(2/r^2) := by
      rw [show w = fun x => v x - 2*M*barrier h c k r x from rfl,lap_sub,lap_mul,
        lap_barrier hh.ne' hr.ne',show v = fun x => u x - u (flip k p x) from rfl,lap_sub,
        lap_flip]
    rw [h3]
    change u x - u (flip k p x) - 2*M*barrier h c k r x + _ = _
    linear_combination h1 - h2
  let t := (h * x k - c k)/r
  have ht : 0 < t := div_pos (by linarith) hr
  have hxr : h * x k - c k < r := by
    have := (coord_le h c x k).trans_lt hx1
    exact lt_of_pow_lt_pow_left₀ 2 hr.le this
  have ht1 : t < 1 := (div_lt_one hr).mpr hxr
  have hbx : t^2 + 8*t - 4*t^2 ≤ barrier h c k r x := by
    have : t^2 ≤ gap h c x / r^2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (coord_le h c x k) (by positivity)
    change _ ≤ gap h c x / r^2 + 8*t - 4*t^2
    linarith
  have hterm (d : Cubic.Direction) :
      -(if d = (k,false) then 2*M*(3/2*(h^2/r^2)) else 0) ≤ w x - w (Grid.step x d) := by
    have hnn : 0 ≤ (if d = (k,false) then 2*M*(3/2*(h^2/r^2)) else 0) := by
      split <;> positivity
    obtain ⟨j,b⟩ := d
    let x' := Grid.step x (j,b)
    change _ ≤ w x - w x'
    have hgx : gap h c x' < (r+h)^2 := by
      have h1 := gap_step h c x j b
      have h2 : |h * x j - c j| ≤ r :=
        abs_le_of_sq_le_sq ((coord_le h c x j).trans hx1.le) hr.le
      obtain ⟨h3,h4⟩ := abs_le.mp h2
      change gap h c x' = _ at h1
      rw [h1]
      cases b <;> simp <;> nlinarith
    have hvx : v x' ≤ 2*M := by
      have h1 := hb x' hgx
      have h2 := hb (flip k p x') (by rw [gap_flip h c k p hc]; exact hgx)
      change u x' - u (flip k p x') ≤ _
      linarith [(abs_le.mp h1).2,(abs_le.mp h2).1]
    rcases lt_trichotomy (c k) (h * x' k) with hl | hl | hl
    · by_cases hin : gap h c x' < r^2
      · linarith [hm x' ((hA x').mpr ⟨hin,hl⟩)]
      · have hbar : 1 ≤ barrier h c k r x' := by
          have h1 : 1 ≤ gap h c x' / r^2 := (one_le_div (by positivity)).mpr (not_lt.mp hin)
          let s := (h * x' k - c k)/r
          have hs : 0 < s := div_pos (by linarith) hr
          have hs2 : s < 2 := by
            rw [div_lt_iff₀ hr]
            have := lt_of_pow_lt_pow_left₀ 2 (by linarith) ((coord_le h c x' k).trans_lt hgx)
            linarith
          change 1 ≤ gap h c x' / r^2 + 8*s - 4*s^2
          nlinarith
        have : w x' ≤ 0 := by
          change v x' - 2*M*barrier h c k r x' ≤ 0
          nlinarith
        linarith
    · have hf : flip k p x' = x' := by
        have : p - x' k = x' k := by
          have : (p:ℝ) = 2 * x' k := by
            apply mul_left_cancel₀ hh.ne'
            linarith
          have : p = 2 * x' k := by exact_mod_cast this
          omega
        simp only [flip,this,Function.update_eq_self]
      have : w x' ≤ 0 := by
        change u x' - u (flip k p x') - 2*M*barrier h c k r x' ≤ 0
        have hb0 : 0 ≤ barrier h c k r x' := by
          unfold barrier
          rw [← hl]
          simp only [sub_self,zero_div]
          have := div_nonneg (gap_nn h c x') (sq_nonneg r)
          linarith
        rw [hf]
        nlinarith
      linarith
    · -- the reflected neighbor
      have hj : j = k := by
        by_contra hj
        have : x' k = x k := step_other x (Ne.symm hj) b
        rw [this] at hl
        linarith
      subst j
      have hx' : x' k = x k + (if b then 1 else -1) := step_same x k b
      have hbf : b = false := by
        cases b with
        | false => rfl
        | true =>
          simp only [ite_true] at hx'
          rw [hx'] at hl
          push_cast at hl
          nlinarith
      subst b
      simp only [Bool.false_eq_true,ite_false] at hx'
      have hint : p = 2 * x k - 1 := by
        rw [hx'] at hl
        push_cast at hl
        have h1 : (p:ℝ) < 2 * x k := by nlinarith
        have h2 : (2 * x k - 2 : ℝ) < p := by nlinarith
        have h3 : p < 2 * x k := by exact_mod_cast h1
        have h4 : 2 * x k - 2 < p := by exact_mod_cast h2
        omega
      have hxf : x' = flip k p x := by
        funext i
        by_cases hi : i = k
        · subst i
          rw [hx']
          simp [flip]
          omega
        · change Grid.step x (k,false) i = _
          rw [step_other x hi]
          simp [flip,hi]
      have hff : flip k p x' = x := by
        rw [hxf]
        simp [flip]
      have htv : t = h/(2*r) := by
        have : (p:ℝ) = 2 * x k - 1 := by exact_mod_cast hint
        change (h * x k - c k)/r = _
        rw [this] at hc
        rw [show h * x k - c k = h/2 by linarith]
        field_simp
      have hs' : (h * x' k - c k)/r = -t := by
        rw [hx']
        push_cast
        have : (p:ℝ) = 2 * x k - 1 := by exact_mod_cast hint
        rw [this] at hc
        change _ = -((h * x k - c k)/r)
        rw [← neg_div]
        congr 1
        linarith
      have hbar' : barrier h c k r x' = barrier h c k r x - 16*t := by
        unfold barrier
        rw [hs',hxf,gap_flip h c k p hc]
        change _ = gap h c x / r^2 + 8*t - 4*t^2 - 16*t
        ring
      have hvx' : v x' = - v x := by
        change u x' - u (flip k p x') = -(u x - u (flip k p x))
        rw [hff,← hxf]
        ring
      have hvp : 2*M*barrier h c k r x < v x := by
        change 0 < v x - 2*M*barrier h c k r x at hpos
        linarith
      have hsq : h^2/r^2 = 4*t^2 := by
        rw [htv]
        field_simp
        norm_num
      rw [ite_eq_left rfl,hsq]
      change _ ≤ (v x - 2*M*barrier h c k r x) - (v x' - 2*M*barrier h c k r x')
      rw [hvx',hbar']
      have := mul_le_mul_of_nonneg_left hbx hM
      nlinarith
  have hsum : -(2*M*(3/2)/r^2) ≤ lap h w x := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset Cubic.Direction))
      fun d _ => div_le_div_of_nonneg_right (hterm d) (sq_nonneg h)
    refine le_trans (le_of_eq ?_) h1
    simp only [← Finset.sum_div,Finset.sum_neg_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    field_simp
  have hbn : 0 ≤ barrier h c k r x := le_trans (by nlinarith) hbx
  have hk : 2*M*(barrier h c k r x + 2/r^2) = 2*M*barrier h c k r x + 2*M*2/r^2 := by ring
  have h1 : 2*M*(3/2)/r^2 ≤ 2*M*2/r^2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [hk] at he
  have : 0 ≤ 2*M*barrier h c k r x := by positivity
  linarith

theorem square_add {a b : Fin 3 → ℝ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : ∑ j, a j^2 < s^2) (hb : ∑ j, b j^2 ≤ t^2) : ∑ j, (a j + b j)^2 < (s+t)^2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq univ a b
  have h0 : 0 ≤ ∑ j, a j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 0 ≤ ∑ j, b j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : (∑ j, a j * b j) ≤ s*t := by
    apply le_of_sq_le_sq _ (mul_nonneg hs ht)
    calc
      _ ≤ _ := hc
      _ ≤ s^2 * t^2 := mul_le_mul ha.le hb h1 (sq_nonneg s)
      _ = _ := by ring
  have h3 : ∑ j, (a j + b j)^2 = ∑ j, a j^2 + 2*(∑ j, a j * b j) + ∑ j, b j^2 := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h3]
  nlinarith

theorem gap_move {h : ℝ} {c d : Fin 3 → ℝ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {y : Lattice}
    (hy : gap h c y < s^2) (hd : ∑ j, (c j - d j)^2 ≤ t^2) : gap h d y < (s+t)^2 := by
  have := square_add hs ht hy hd
  simpa [gap] using this

/-- Lipschitz bound along one coordinate. -/
theorem along {h r M : ℝ} (hh : 0 < h) (hhr : h ≤ r) (hM : 0 ≤ M) (u : Lattice → ℝ)
    (z : Lattice) (k : Fin 3) (q : ℤ) (hq : z k < q) (hqr : h*(q - z k) < 2*r)
    (hu : ∀ y, gap h (Function.update (fun j => h * z j) k (h*(z k + q)/2)) y < r^2 →
      u y + lap h u y = 0)
    (hb : ∀ y, gap h (Function.update (fun j => h * z j) k (h*(z k + q)/2)) y < (r+h)^2 → |u y| ≤ M) :
    |u (Function.update z k q) - u z| ≤ 8*M/r * (h*(q - z k)) := by
  have hr : 0 < r := hh.trans_le hhr
  let c : Fin 3 → ℝ := Function.update (fun j => h * z j) k (h*(z k + q)/2)
  let y : Lattice := Function.update z k q
  have hq' : (z k : ℝ) < q := by exact_mod_cast hq
  have hck : c k = h*(z k + q)/2 := by simp [c]
  have hc : 2*c k = h*((z k + q : ℤ) : ℝ) := by rw [hck]; push_cast; ring
  have hyk : h * (y k : ℝ) - c k = h*(q - z k)/2 := by
    rw [hck]
    simp only [y,Function.update_self]
    ring
  have hg : gap h c y = (h*(q - z k)/2)^2 := by
    rw [gap,Finset.sum_eq_single k]
    · rw [hyk]
    · intro j _ hj
      simp [c,y,hj]
    · simp
  have hpos : 0 < h*(q - z k) := mul_pos hh (by linarith)
  have hgr : gap h c y < r^2 := by
    rw [hg]
    exact pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  have hf : flip k (z k + q) y = z := by
    funext j
    by_cases hj : j = k
    · subst j
      simp [flip,y]
    · simp [flip,y,hj]
  have hbar : barrier h c k r y ≤ 4/r * (h*(q - z k)) := by
    rw [barrier,hg,hyk]
    have : (h*(q - z k)/2)^2/r^2 + 8*(h*(q - z k)/2/r) - 4*(h*(q - z k)/2/r)^2 =
        4/r * (h*(q - z k)) - 3*(h*(q - z k)/2/r)^2 := by
      field_simp
      ring
    rw [this]
    linarith [sq_nonneg (h*(q - z k)/2/r)]
  have hlt : c k < h * y k := by linarith
  have hm := mul_le_mul_of_nonneg_left hbar (by positivity : 0 ≤ 2*M)
  have h1 := reflected hh hhr hM u c k (z k + q) hc hu hb y hgr hlt
  have h2 := reflected hh hhr hM (fun x => -u x) c k (z k + q) hc
    (fun x hx => by
      have h3 : lap h (fun x => -u x) x = -lap h u x := by
        have := lap_mul h (-1) u x
        simpa using this
      rw [h3]
      linarith [hu x hx])
    (fun x hx => by rw [abs_neg]; exact hb x hx) y hgr hlt
  rw [hf] at h1 h2
  have he : 2*M*(4/r * (h*(q - z k))) = 8*M/r * (h*(q - z k)) := by ring
  rw [he] at hm
  change |u y - u z| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem along_abs {h r M : ℝ} (hh : 0 < h) (hhr : h ≤ r) (hM : 0 ≤ M) (u : Lattice → ℝ)
    (c : Fin 3 → ℝ) (hu : ∀ y, gap h c y < (4*r)^2 → u y + lap h u y = 0)
    (hb : ∀ y, gap h c y < (4*r)^2 → |u y| ≤ M)
    (z : Lattice) (k : Fin 3) (q : ℤ) (hz : ∀ j, |h * z j - c j| < r) (hq : |h * q - c k| < r) :
    |u (Function.update z k q) - u z| ≤ 8*M/r * |h*q - h*z k| := by
  have hr : 0 < r := hh.trans_le hhr
  have key (z : Lattice) (q : ℤ) (hz : ∀ j, |h * z j - c j| < r) (hq : |h * q - c k| < r)
      (hlt : z k < q) : |u (Function.update z k q) - u z| ≤ 8*M/r * (h*(q - z k)) := by
    have hzk := abs_lt.mp (hz k)
    have hqk := abs_lt.mp hq
    have hd : ∑ j, (Function.update (fun j => h * (z j:ℝ)) k (h*(z k + q)/2) j - c j)^2 ≤ (2*r)^2 := by
      have hj (j : Fin 3) : (Function.update (fun j => h * (z j:ℝ)) k (h*(z k + q)/2) j - c j)^2 ≤ r^2 := by
        apply sq_le_sq'
        · by_cases hj : j = k
          · subst j; simp; linarith
          · simp [hj]; linarith [(abs_lt.mp (hz j)).1]
        · by_cases hj : j = k
          · subst j; simp; linarith
          · simp [hj]; linarith [(abs_lt.mp (hz j)).2]
      refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
      simp
      nlinarith
    refine along hh hhr hM u z k q hlt (by linarith) (fun y hy => hu y ?_) (fun y hy => hb y ?_)
    · have := gap_move hr.le (by linarith : 0 ≤ 2*r) hy hd
      exact this.trans (pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num))
    · have := gap_move (by linarith) (by linarith : 0 ≤ 2*r) hy hd
      exact this.trans_le (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  rcases lt_trichotomy (z k) q with hl | hl | hl
  · have h1 := key z q hz hq hl
    have : (z k:ℝ) < q := by exact_mod_cast hl
    rwa [← mul_sub,abs_of_pos (mul_pos hh (by linarith))]
  · rw [← hl]
    simp
  · have hw : ∀ j, |h * ((Function.update z k q j : ℤ):ℝ) - c j| < r := by
      intro j
      by_cases hj : j = k
      · subst j; simpa using hq
      · simpa [hj] using hz j
    have h1 := key (Function.update z k q) (z k) hw (hz k) (by simpa using hl)
    have : (q:ℝ) < z k := by exact_mod_cast hl
    simp only [Function.update_idem,Function.update_eq_self,Function.update_self] at h1
    rw [abs_sub_comm,abs_sub_comm (h*(q:ℝ)),← mul_sub,abs_of_pos (mul_pos hh (by linarith))]
    exact h1

/-- Interior Lipschitz estimate for bounded solutions of the mass-one lattice equation. -/
theorem lipschitz {h r M : ℝ} (hh : 0 < h) (hhr : h ≤ r) (hM : 0 ≤ M) (u : Lattice → ℝ)
    (c : Fin 3 → ℝ) (hu : ∀ y, gap h c y < (4*r)^2 → u y + lap h u y = 0)
    (hb : ∀ y, gap h c y < (4*r)^2 → |u y| ≤ M)
    (z y : Lattice) (hz : gap h c z < r^2) (hy : gap h c y < r^2) :
    |u y - u z| ≤ 8*M/r * ∑ j, |h * y j - h * z j| := by
  have hr : 0 < r := hh.trans_le hhr
  have hco {x : Lattice} (hx : gap h c x < r^2) (j : Fin 3) : |h * x j - c j| < r :=
    abs_lt_of_sq_lt_sq ((coord_le h c x j).trans_lt hx) hr.le
  let z1 := Function.update z 0 (y 0)
  let z2 := Function.update z1 1 (y 1)
  have h1z (j : Fin 3) : |h * z1 j - c j| < r := by
    fin_cases j
    · simpa [z1] using hco hy 0
    · simpa [z1] using hco hz 1
    · simpa [z1] using hco hz 2
  have h2z (j : Fin 3) : |h * z2 j - c j| < r := by
    fin_cases j
    · simpa [z1,z2] using hco hy 0
    · simpa [z1,z2] using hco hy 1
    · simpa [z1,z2] using hco hz 2
  have a1 := along_abs hh hhr hM u c hu hb z 0 (y 0) (hco hz) (hco hy 0)
  have a2 := along_abs hh hhr hM u c hu hb z1 1 (y 1) h1z (hco hy 1)
  have a3 := along_abs hh hhr hM u c hu hb z2 2 (y 2) h2z (hco hy 2)
  have e3 : Function.update z2 2 (y 2) = y := by
    funext j
    fin_cases j <;> simp [z1,z2]
  have b2 : z1 1 = z 1 := by simp [z1]
  have b3 : z2 2 = z 2 := by simp [z1,z2]
  rw [e3,b3] at a3
  rw [b2] at a2
  change |u z1 - u z| ≤ _ at a1
  change |u z2 - u z1| ≤ _ at a2
  rw [Fin.sum_univ_three,mul_add,mul_add]
  have := abs_add_three (u z1 - u z) (u z2 - u z1) (u y - u z2)
  rw [show u z1 - u z + (u z2 - u z1) + (u y - u z2) = u y - u z by ring] at this
  linarith

end Ordered.CubicWindow
end
