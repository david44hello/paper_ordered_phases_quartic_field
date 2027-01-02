-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsNet

/-!
# The two cubic regions of the Voronoi mesh
Only the ordinary
rectangular volume and surface area laws are used in the chart.
-/

@[expose] public section
noncomputable section

open Set Metric

namespace Ordered.Charts

abbrev Axis := Fin 3
def box (l u : Axis → ℝ) := {y : Space | ∀ i, l i ≤ y i ∧ y i ≤ u i}

namespace Grid

variable {h : ℝ} {z w : Lattice}

def lower (h : ℝ) (z : Lattice) (i : Axis) := point h z i - h / 2
def upper (h : ℝ) (z : Lattice) (i : Axis) := point h z i + h / 2
def lo (h : ℝ) (z w : Lattice) (i : Axis) := max (lower h z i) (lower h w i)
def hi (h : ℝ) (z w : Lattice) (i : Axis) := min (upper h z i) (upper h w i)

theorem cube_box (h : ℝ) (z : Lattice) : cube h z = box (lower h z) (upper h z) := by
  ext x
  simp only [cube, box, lower, upper, mem_ofPred_eq, abs_le]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem inter_box (h : ℝ) (z w : Lattice) :
    cube h z ∩ cube h w = box (lo h z w) (hi h z w) := by
  rw [cube_box, cube_box]
  ext x
  simp only [box, lo, hi, mem_inter_iff, mem_ofPred_eq, max_le_iff, le_min_iff]
  grind

lemma step_size (hh : 0 < h) (hd : dist (point h z) (point h w) < 2 * h) (i : Axis) :
    dist (point h z i) (point h w i) = if z i = w i then 0 else h := by
  split
  · rename_i he
    simp [point, he]
  · rename_i hn
    have hu : dist (point h z i) (point h w i) < 2 * h := by
      refine lt_of_le_of_lt (le_of_sq_le_sq ?_ dist_nonneg) hd
      rw [EuclideanSpace.dist_sq_eq]
      exact Finset.single_le_sum (f := fun j => dist (point h z j) (point h w j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.dist_eq] at hu ⊢
    change |h * (z i : ℝ) - h * w i| < 2 * h at hu
    rw [← mul_sub, abs_mul, abs_of_pos hh, mul_comm] at hu
    have hi : |z i - w i| < (2 : ℤ) := by exact_mod_cast (lt_of_mul_lt_mul_right hu hh.le)
    have he : |z i - w i| = 1 := by
      have hn' := Int.one_le_abs (sub_ne_zero.mpr hn)
      omega
    have he' : |(z i : ℝ) - w i| = 1 := by exact_mod_cast he
    change |h * (z i : ℝ) - h * w i| = h
    rw [← mul_sub, abs_mul, abs_of_pos hh, he', mul_one]

lemma side_length (hh : 0 < h) (hd : dist (point h z) (point h w) < 2 * h) (i : Axis) :
    hi h z w i - lo h z w i = if z i = w i then h else 0 := by
  have hs := step_size hh hd i
  rw [Real.dist_eq] at hs
  unfold hi lo lower upper
  rcases le_total (point h z i) (point h w i) with he | he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at hs
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    split at hs <;> simp_all only [ite_true, ite_false] <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at hs
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    split at hs <;> simp_all only [ite_true, ite_false] <;> linarith

theorem dist_one_axis (hh : 0 < h) (hd : dist (point h z) (point h w) < 2 * h)
    {i : Axis} (hn : z i ≠ w i) :
    dist (point h z) (point h w) = h ↔ ∀ j, j ≠ i → z j = w j := by
  have he := EuclideanSpace.dist_sq_eq (point h z) (point h w)
  simp only [step_size hh hd] at he
  constructor
  · intro eq j hj
    by_contra hne
    have hle : (∑ r ∈ ({i,j} : Finset Axis), (if z r = w r then 0 else h)^2) ≤
        ∑ r : Axis, (if z r = w r then 0 else h)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    simp [Ne.symm hj, hn, hne] at hle
    rw [eq] at he
    simp at he
    nlinarith
  · intro ha
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by simp [ha j hj]),
      ite_eq_right hn] at he
    exact (sq_eq_sq₀ dist_nonneg hh.le).mp he

end Grid

namespace Atlas

variable {X : Type*} [MetricSpace X] {A : Atlas X} {h : ℝ}
  {vol area : Set X → ℝ} {b : Bool}

/-- This only asks for the local metric volume of axis-aligned rectangles
and the local surface area of rectangles lying in a coordinate plane,
including degenerate ones. No Voronoi or mesh data enter. -/
structure Rectangles (A : Atlas X) (vol area : Set X → ℝ) : Prop where
  empty : area ∅ = 0
  volume : ∀ {d S l u}, S ⊆ A.zone d → A.coord d '' S = box l u →
    l ≤ u → vol S = ∏ i, (u i - l i)
  surface : ∀ {d S l u} (i : Axis), S ⊆ A.zone d → A.coord d '' S = box l u →
    l ≤ u → l i = u i → area S = ∏ j ∈ Finset.univ.erase i, (u j - l j)

variable (N : Net h (A.seeds h))

theorem site_volume (H : A.Rectangles vol area) (hh : 0 < h) (hg : 4*h ≤ A.gap)
    {x : X} (hx : A.Inside b x (4*h)) (hc : x ∈ N.centers) : vol (N.cell x) = h ^ 3 := by
  obtain ⟨z, hz⟩ := only_grid N hh (by linarith) (by linarith) hx hc
  have hs : N.cell x ⊆ A.zone b := by rw [exact_cell N hh hg hx hz]; exact inter_subset_left
  have he := cell_image N hh hg hx hz
  rw [Grid.cube_box] at he
  rw [H.volume hs he (by intro i; unfold Grid.lower Grid.upper; linarith)]
  simp [Grid.upper, Grid.lower, show ∀ a : ℝ, a + h/2 - (a - h/2) = h from
    fun a => by ring]

theorem shared_area (H : A.Rectangles vol area) (hh : 0 < h) (hg : 4*h ≤ A.gap)
    {x y : X} (hx : A.Inside b x (4*h)) (hy : A.Inside b y (4*h))
    (hc : x ∈ N.centers) (hc' : y ∈ N.centers) (hn : x ≠ y) (hd : dist x y < 2*h) :
    area (N.cell x ∩ N.cell y) = if dist x y = h then h ^ 2 else 0 := by
  obtain ⟨z, hz⟩ := only_grid N hh (by linarith) (by linarith) hx hc
  obtain ⟨w, hw⟩ := only_grid N hh (by linarith) (by linarith) hy hc'
  have hs : N.cell x ⊆ A.zone b := by rw [exact_cell N hh hg hx hz]; exact inter_subset_left
  have ht : N.cell y ⊆ A.zone b := by rw [exact_cell N hh hg hy hw]; exact inter_subset_left
  have him := (A.injOn b).image_inter hs ht
  rw [cell_image N hh hg hx hz, cell_image N hh hg hy hw, Grid.inter_box] at him
  have hne : z ≠ w := fun e => hn (A.injOn b hx.mem hy.mem (by rw [hz, hw, e]))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have heq := A.flat hx.mem hy.mem (.inl (by linarith))
  rw [heq, hz, hw] at hd ⊢
  have hle : Grid.lo h z w ≤ Grid.hi h z w := by
    intro j
    apply sub_nonneg.mp
    rw [Grid.side_length hh hd]
    split <;> positivity
  have hi' := Grid.side_length hh hd i
  rw [ite_eq_right hi] at hi'
  rw [H.surface i (inter_subset_left.trans hs) him hle (sub_eq_zero.mp hi').symm]
  simp only [Grid.side_length hh hd]
  split
  · rename_i eq
    have ha := (Grid.dist_one_axis hh hd hi).mp eq
    rw [Finset.prod_congr rfl (g := fun _ => h)
      (fun j hj => ite_eq_left (ha j (Finset.mem_erase.mp hj).1))]
    simp
  · rename_i hn'
    rw [Grid.dist_one_axis hh hd hi] at hn'
    push Not at hn'
    obtain ⟨j, hj, hne'⟩ := hn'
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) (ite_eq_right hne')

/-- The mesh prescription gives h for a nearest-neighbor edge and zero
for every other edge, including corner and edge contacts. -/
theorem conductance (H : A.Rectangles vol area) (hh : 0 < h) (hg : 6*h ≤ A.gap)
    (i j : N.centers) (hx : A.Inside b i (6*h)) :
    (N.mesh vol area).c i j = if dist (i : X) (j : X) = h then h else 0 := by
  change area (N.cell i ∩ N.cell j) / dist (i : X) (j : X) = _
  by_cases he : (i : X) = j
  · simp [he]
  by_cases hd : dist (i : X) (j : X) < 2*h
  · have hi := hx.near (y := i.val) (s := 4*h) hg
      (by rw [dist_self]; linarith) (by rw [dist_self]; linarith)
    have hj := hx.near (y := j.val) (s := 4*h) hg (by linarith) (by linarith)
    rw [shared_area N H hh (by linarith) hi hj i.property j.property he hd]
    split
    · rename_i e
      rw [e]; field_simp
    · simp
  · have hemp : N.cell i ∩ N.cell j = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun hne => hd (N.nearby hne))
    rw [hemp, H.empty, zero_div, ite_eq_right (by linarith)]

end Atlas

namespace Grid

def step (z : Lattice) (d : Axis × Bool) (i : Axis) :=
  if i = d.1 then z i + (if d.2 then 1 else -1) else z i

theorem step_inj (z : Lattice) : Function.Injective (step z) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  have h := congrFun he i
  by_cases hij : i = j
  · subst j
    cases a <;> cases b <;> simp_all [step]
  · cases a <;> simp [step, hij] at h

theorem step_dist {h : ℝ} (hh : 0 < h) (z : Lattice) (d : Axis × Bool) :
    dist (point h z) (point h (step z d)) = h := by
  apply (sq_eq_sq₀ dist_nonneg hh.le).mp
  rw [EuclideanSpace.dist_sq_eq, Finset.sum_eq_single_of_mem d.1 (Finset.mem_univ _)
    (fun j _ hj => by simp [point, step, hj])]
  rw [Real.dist_eq, sq_abs]
  rcases d with ⟨i, a⟩
  cases a <;> simp [point, step] <;> ring

theorem exists_step {h : ℝ} (hh : 0 < h) {z w : Lattice}
    (he : dist (point h z) (point h w) = h) : ∃ d, w = step z d := by
  have hn : z ≠ w := fun e => by subst w; simp [hh.ne'.symm] at he
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have hd : dist (point h z) (point h w) < 2*h := by linarith
  have ha := (dist_one_axis hh hd hi).mp he
  have hs := step_size hh hd i
  rw [ite_eq_right hi, Real.dist_eq] at hs
  change |h * (z i : ℝ) - h * w i| = h at hs
  rw [← mul_sub, abs_mul, abs_of_pos hh] at hs
  have hu : |(z i : ℝ) - w i| = 1 :=
    mul_left_cancel₀ hh.ne' (hs.trans (mul_one h).symm)
  have hu' : |z i - w i| = 1 := by exact_mod_cast hu
  have hv := abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp hu'
  refine ⟨(i, decide (z i < w i)), ?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    simp [step]
    split <;> omega
  · simp [step, hj, ha j hj]

end Grid

/-- A direction in the standard six-point stencil selects one distinct
neighbor, and every neighbor with positive conductance is selected. -/
theorem Atlas.six {X : Type*} [MetricSpace X] {A : Atlas X} {h : ℝ} {b : Bool}
    (N : Net h (A.seeds h)) {vol area : Set X → ℝ} (H : A.Rectangles vol area)
    (hh : 0 < h) (hg : 6*h ≤ A.gap) (i : N.centers) (hx : A.Inside b i (6*h)) :
    ∃ z : Lattice, A.coord b i = Grid.point h z ∧
      ∃ e : (Axis × Bool) ≃ {j : N.centers // 0 < (N.mesh vol area).c i j},
        ∀ d, A.coord b (e d).val = Grid.point h (Grid.step z d) := by
  obtain ⟨z, hz⟩ := only_grid N hh (by linarith) (by linarith) hx i.property
  refine ⟨z, hz, ?_⟩
  let S := {j : N.centers // 0 < (N.mesh vol area).c i j}
  have he : ∀ d : Axis × Bool, ∃ j : S, j.val.val ∈ A.zone b ∧
      A.coord b j.val = Grid.point h (Grid.step z d) := by
    intro d
    have hd : dist (A.coord b i) (Grid.point h (Grid.step z d)) = h := by
      rw [hz, Grid.step_dist hh]
    obtain ⟨y, hy, hyz⟩ := hx.euclid (mem_ball.mpr
      (by rw [dist_comm, hd]; linarith :
        dist (Grid.point h (Grid.step z d)) (A.coord b i) < 6*h))
    let j : N.centers := ⟨y, N.contains ⟨b, hy, _, hyz⟩⟩
    have hj : dist (i : X) (j : X) = h := by
      rw [← hyz] at hd
      exact (A.flat hx.mem hy (.inr (by linarith))).trans hd
    have hp : 0 < (N.mesh vol area).c i j := by rw [conductance N H hh hg i j hx, ite_eq_left hj]; exact hh
    exact ⟨⟨j, hp⟩, hy, hyz⟩
  choose e emem ecoord using he
  have hinj : Function.Injective e := by
    intro d d' ed
    have eq := ecoord d
    rw [ed, ecoord] at eq
    apply Grid.step_inj z
    by_contra hn
    have hle := Grid.separated hh hn
    rw [eq, dist_self] at hle
    exact hh.not_ge hle
  have hsurj : Function.Surjective e := by
    intro j
    have hj := j.property
    rw [conductance N H hh hg i j.val hx] at hj
    split at hj
    · rename_i hd
      have hy := hx.near (y := j.val.val) (s := h) hg (by linarith) (by linarith)
      obtain ⟨w, hw⟩ := only_grid N hh (by linarith) le_rfl hy j.val.property
      rw [A.flat hx.mem hy.mem (.inl (by linarith)), hz, hw] at hd
      obtain ⟨d, rfl⟩ := Grid.exists_step hh hd
      exact ⟨d, Subtype.ext (Subtype.ext (A.injOn b (emem d) hy.mem ((ecoord d).trans hw.symm)))⟩
    · exact (lt_irrefl _ hj).elim
  exact ⟨Equiv.ofBijective e ⟨hinj, hsurj⟩, ecoord⟩

end Ordered.Charts
