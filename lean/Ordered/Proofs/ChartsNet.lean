-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsGreen
public import Mathlib.SetTheory.ZFC.PSet

/-!
# Seeded nets and their Voronoi cells
The distance here is
the distance of the ambient compact metric space, including all shortcuts.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology

namespace Ordered.Charts

variable {X : Type*} [MetricSpace X] {h : ℝ} {seed : Set X}

def Spaced (h : ℝ) (s : Set X) := s.Pairwise fun x y => h ≤ dist x y

/-- A finite extension of the seeds with strict covering radius h. -/
structure Net (h : ℝ) (seed : Set X) where
  centers : Set X
  finite : centers.Finite
  contains : seed ⊆ centers
  spaced : Spaced h centers
  cover : ∀ x, ∃ i ∈ centers, dist x i < h

theorem Spaced.finite [CompactSpace X] (hh : 0 < h) {s : Set X} (hs : Spaced h s) :
    s.Finite := by
  obtain ⟨t, -, ht, hc⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X))
    (half_pos hh)
  have hex : ∀ x : s, ∃ y : t, dist (x : X) (y : X) < h/2 := by
    intro x
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hc (mem_univ x.val))
    obtain ⟨hyt, hy⟩ := mem_iUnion.mp hy
    exact ⟨⟨y, hyt⟩, hy⟩
  choose g hg using hex
  have hginj : Function.Injective g := by
    intro x y he
    by_contra hn
    have hxy := hs x.property y.property (fun h => hn (Subtype.ext h))
    have h1 := hg x
    rw [he] at h1
    have h2 := hg y
    rw [dist_comm] at h2
    linarith [dist_triangle (x : X) (g y : X) (y : X)]
  let _ := ht.fintype
  exact Set.finite_coe_iff.mp (Finite.of_injective g hginj)

theorem exists_net [CompactSpace X] (hh : 0 < h) (hs : Spaced h seed) :
    Nonempty (Net h seed) := by
  obtain ⟨s, hsub, hmax⟩ := zorn_subset_nonempty {t : Set X | Spaced h t}
      (by
        intro c hc hchain _
        refine ⟨⋃₀ c, ?_, fun t ht => subset_sUnion_of_mem ht⟩
        intro x hx y hy hne
        obtain ⟨a, ha, hxa⟩ := mem_sUnion.mp hx
        obtain ⟨b, hb, hyb⟩ := mem_sUnion.mp hy
        rcases hchain.total ha hb with hab | hba
        · exact (show Spaced h b from hc hb) (hab hxa) hyb hne
        · exact (show Spaced h a from hc ha) hxa (hba hyb) hne)
      seed hs
  have hsp : Spaced h s := hmax.1
  refine ⟨s, hsp.finite hh, hsub, hsp, ?_⟩
  intro x
  by_contra! hn
  have hi : Spaced h (insert x s) := by
    intro i hi j hj hne
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · exact (hne rfl).elim
    · exact hn _ hj
    · rw [dist_comm]; exact hn _ hi
    · exact hsp hi hj hne
  have hx : x ∈ s := hmax.2 hi (subset_insert x s) (mem_insert x s)
  simpa [hh.not_ge] using hn x hx

namespace Net

variable (N : Net h seed)

instance : Fintype N.centers := N.finite.fintype

def cell (i : X) := {x : X | ∀ j ∈ N.centers, dist x i ≤ dist x j}

theorem cell_isClosed (i : X) : IsClosed (N.cell i) := by
  simp only [cell, ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)

theorem cells_cover (x : X) : ∃ i ∈ N.centers, x ∈ N.cell i := by
  obtain ⟨i, hi, -⟩ := N.cover x
  obtain ⟨j, hj, hmin⟩ := N.finite.toFinset.exists_min_image (dist x)
    ⟨i, N.finite.mem_toFinset.mpr hi⟩
  exact ⟨j, N.finite.mem_toFinset.mp hj, fun k hk => hmin k (N.finite.mem_toFinset.mpr hk)⟩

theorem inner_ball {i : X} (hi : i ∈ N.centers) : closedBall i (h/2) ⊆ N.cell i := by
  intro x hx j hj
  by_cases he : i = j
  · exact le_of_eq (congrArg _ he)
  have hji := N.spaced hj hi (Ne.symm he)
  rw [mem_closedBall] at hx
  linarith [dist_triangle j x i, dist_comm x j]

theorem outer_ball (i : X) : N.cell i ⊆ ball i h := by
  intro x hx
  obtain ⟨j, hj, hd⟩ := N.cover x
  exact (hx j hj).trans_lt hd

theorem nearby {i j : X} (hij : (N.cell i ∩ N.cell j).Nonempty) : dist i j < 2 * h := by
  obtain ⟨x, hx, hy⟩ := hij
  have hi := mem_ball.mp (N.outer_ball i hx)
  have hj := mem_ball.mp (N.outer_ball j hy)
  linarith [dist_triangle i x j, dist_comm i x]

/-- Metric volume of cells and surface area divided by center distance.
On the diagonal the distance is zero and Lean's division gives zero. -/
def mesh (vol area : Set X → ℝ) : Mesh N.centers where
  w i := vol (N.cell i)
  c i j := area (N.cell i ∩ N.cell j) / dist (i : X) (j : X)

theorem valid_mesh {vol area : Set X → ℝ}
    (hv : ∀ i ∈ N.centers, 0 < vol (N.cell i)) (ha : ∀ A, 0 ≤ area A) :
    (N.mesh vol area).Valid := by
  refine ⟨fun i => hv i i.property, ?_, ?_⟩
  · intro i j
    simp only [mesh, inter_comm (N.cell j.val), dist_comm j.val]
  · intro i j
    exact div_nonneg (ha _) dist_nonneg

end Net

abbrev Space := EuclideanSpace ℝ (Fin 3)

namespace Grid

def point (h : ℝ) (z : Lattice) : Space := WithLp.toLp 2 (fun i => h * z i)
def cube (h : ℝ) (z : Lattice) := {x : Space | ∀ i, |x i - point h z i| ≤ h / 2}
def nearest (h : ℝ) (x : Space) : Lattice := fun i => round (x i / h)

lemma sep_axis (hh : 0 < h) {z w : Lattice} {i : Fin 3} (hn : z i ≠ w i) :
    h ≤ |point h z i - point h w i| := by
  have h1 : (1 : ℝ) ≤ |(z i : ℝ) - w i| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
  change h ≤ |h * z i - h * w i|
  rw [← mul_sub, abs_mul, abs_of_pos hh]
  exact le_mul_of_one_le_right hh.le h1

lemma separated (hh : 0 < h) {z w : Lattice} (hn : z ≠ w) :
    h ≤ dist (point h z) (point h w) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  refine le_trans (sep_axis hh hi) ?_
  apply le_of_sq_le_sq _ dist_nonneg
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq]
  exact Finset.single_le_sum (f := fun j => |point h z j - point h w j| ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem round_mem (hh : 0 < h) (x : Space) : x ∈ cube h (nearest h x) := by
  intro i
  have he : x i - point h (nearest h x) i = h * (x i / h - ↑(round (x i / h))) := by
    change x i - h * ↑(round (x i / h)) = _
    field_simp
  rw [he, abs_mul, abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left (abs_sub_round _) hh.le).trans_eq (by ring)

/-- The squared covering radius is 3 h² / 4. -/
theorem radius_sq {z : Lattice} {x : Space} (hx : x ∈ cube h z) :
    dist x (point h z) ^ 2 ≤ 3 * h ^ 2 / 4 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq]
  calc
    _ ≤ ∑ _i : Fin 3, (h / 2) ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ = _ := by simp; ring

theorem radius (hh : 0 < h) {z : Lattice} {x : Space} (hx : x ∈ cube h z) :
    dist x (point h z) < h := by
  nlinarith [radius_sq hx]

theorem axis_min (hh : 0 < h) {x : Space} {z : Lattice} (hx : x ∈ cube h z)
    (w : Lattice) (i : Fin 3) :
    dist (x i) (point h z i) ≤ dist (x i) (point h w i) := by
  by_cases he : z i = w i
  · simp [point, he]
  have hd := sep_axis hh he
  rw [← Real.dist_eq] at hd
  have hi := hx i
  rw [← Real.dist_eq] at hi
  linarith [dist_triangle (point h z i) (x i) (point h w i), dist_comm (x i) (point h z i)]

theorem cube_min (hh : 0 < h) {x : Space} {z : Lattice} (hx : x ∈ cube h z)
    (w : Lattice) : dist x (point h z) ≤ dist x (point h w) := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (axis_min hh hx w i) 2

theorem mem_of_le_round (hh : 0 < h) {x : Space} {z : Lattice}
    (hx : dist x (point h z) ≤ dist x (point h (nearest h x))) : x ∈ cube h z := by
  intro i
  by_contra! hi
  have hs := pow_le_pow_left₀ dist_nonneg hx 2
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq] at hs
  refine (not_lt.mpr hs) (Finset.sum_lt_sum
    (fun j _ => pow_le_pow_left₀ dist_nonneg (axis_min hh (round_mem hh x) z j) 2)
    ⟨i, Finset.mem_univ _, ?_⟩)
  apply pow_lt_pow_left₀ _ dist_nonneg (by norm_num)
  rw [Real.dist_eq, Real.dist_eq]
  exact (round_mem hh x i).trans_lt hi

end Grid

/-- Two separate copies of a Euclidean chart. The short-distance condition
is local in both metrics. The two images may coincide in Euclidean space. -/
structure Atlas (X : Type*) [MetricSpace X] where
  zone : Bool → Set X
  coord : Bool → X → Space
  gap : ℝ
  positive : 0 < gap
  apart : ∀ {b d x y}, b ≠ d → x ∈ zone b → y ∈ zone d → gap ≤ dist x y
  flat : ∀ {b x y}, x ∈ zone b → y ∈ zone b →
    (dist x y < gap ∨ dist (coord b x) (coord b y) < gap) →
    dist x y = dist (coord b x) (coord b y)

namespace Atlas

variable (A : Atlas X) {b : Bool} {x y : X}

def seeds (h : ℝ) := {i : X | ∃ d, i ∈ A.zone d ∧ ∃ z, A.coord d i = Grid.point h z}

/-- Both a metric and a coordinate buffer. -/
structure Inside (b : Bool) (x : X) (r : ℝ) : Prop where
  mem : x ∈ A.zone b
  ambient : ball x r ⊆ A.zone b
  euclid : ball (A.coord b x) r ⊆ A.coord b '' A.zone b

variable {A}

theorem Inside.near {r s : ℝ} (hx : A.Inside b x r) (hr : r ≤ A.gap)
    (hd : dist x y < r) (hs : dist x y + s ≤ r) : A.Inside b y s := by
  have hy := hx.ambient (mem_ball.mpr ((dist_comm y x).trans_lt hd))
  have he := A.flat hx.mem hy (.inl (hd.trans_le hr))
  refine ⟨hy, fun w hw => hx.ambient (mem_ball.mpr ?_),
    fun w hw => hx.euclid (mem_ball.mpr ?_)⟩
  · linarith [mem_ball.mp hw, dist_triangle w y x, dist_comm x y]
  · linarith [mem_ball.mp hw, dist_triangle w (A.coord b y) (A.coord b x),
      dist_comm (A.coord b x) (A.coord b y)]

theorem injOn (A : Atlas X) (b : Bool) : InjOn (A.coord b) (A.zone b) := by
  intro i hi j hj he
  have ht : dist (A.coord b i) (A.coord b j) = 0 := dist_eq_zero.mpr he
  exact dist_eq_zero.mp ((A.flat hi hj (.inr (ht.trans_lt A.positive))).trans ht)

theorem spaced (A : Atlas X) (hh : 0 < h) (hg : h ≤ A.gap) : Spaced h (A.seeds h) := by
  rintro i ⟨b, hi, z, hz⟩ j ⟨d, hj, w, hw⟩ hn
  by_cases e : b = d
  · subst d
    by_contra! hlt
    rw [A.flat hi hj (.inl (hlt.trans_le hg)), hz, hw] at hlt
    have hne : z ≠ w := fun e => hn (A.injOn b hi hj (by rw [hz, hw, e]))
    exact (Grid.separated hh hne).not_gt hlt
  · exact hg.trans (A.apart e hi hj)

theorem exists_family [CompactSpace X] (A : Atlas X) (hh : 0 < h) (hg : h ≤ A.gap) :
    Nonempty (Net h (A.seeds h)) :=
  exists_net hh (A.spaced hh hg)

variable (N : Net h (A.seeds h))

theorem rounded {r : ℝ} (hh : 0 < h) (hr : h ≤ r) (hx : A.Inside b x r) :
    ∃ i ∈ N.centers, i ∈ A.zone b ∧ A.coord b i =
      Grid.point h (Grid.nearest h (A.coord b x)) := by
  obtain ⟨i, hi, he⟩ := hx.euclid (mem_ball.mpr
    ((dist_comm _ _).trans_lt ((Grid.radius hh (Grid.round_mem hh (A.coord b x))).trans_le hr)))
  exact ⟨i, N.contains ⟨b, hi, _, he⟩, hi, he⟩

/-- No additional vertices are possible at buffered points. -/
theorem only_grid {r : ℝ} (hh : 0 < h) (hg : h ≤ A.gap) (hr : h ≤ r)
    (hx : A.Inside b x r) (hc : x ∈ N.centers) :
    ∃ z, A.coord b x = Grid.point h z := by
  obtain ⟨i, hi, hz, he⟩ := rounded N hh hr hx
  have hd : dist (A.coord b x) (A.coord b i) < h := by
    rw [he]; exact Grid.radius hh (Grid.round_mem hh _)
  have e : x = i := by
    by_contra hn
    exact (N.spaced hc hi hn).not_gt ((A.flat hx.mem hz (.inr (hd.trans_le hg))).trans_lt hd)
  exact ⟨_, e.symm ▸ he⟩

/-- Exact intrinsic cell in the smaller chart. Both inclusions are needed,
as a closer site could a priori have come from outside the Euclidean chart. -/
theorem exact_cell (hh : 0 < h) (hg : 4 * h ≤ A.gap) (hx : A.Inside b x (4 * h))
    {z : Lattice} (hz : A.coord b x = Grid.point h z) :
    N.cell x = A.zone b ∩ A.coord b ⁻¹' Grid.cube h z := by
  ext y
  constructor
  · intro hy
    have hd := mem_ball.mp (N.outer_ball x hy)
    have hd' : dist x y < h := (dist_comm ..).trans_lt hd
    have hb := hx.near (s := h) hg (by linarith : dist x y < 4 * h) (by linarith)
    obtain ⟨j, hj, hjb, hjz⟩ := rounded N hh le_rfl hb
    refine ⟨hb.mem, Grid.mem_of_le_round hh ?_⟩
    have hjd : dist (A.coord b y) (A.coord b j) < h := by
      rw [hjz]; exact Grid.radius hh (Grid.round_mem hh _)
    rw [← hz, ← hjz, ← A.flat hb.mem hx.mem (.inl (by linarith)),
      ← A.flat hb.mem hjb (.inr (by linarith))]
    exact hy j hj
  · rintro ⟨hy, hyz⟩ j hj
    change A.coord b y ∈ Grid.cube h z at hyz
    have hd : dist (A.coord b y) (A.coord b x) < h := by rw [hz]; exact Grid.radius hh hyz
    have he := A.flat hy hx.mem (.inr (by linarith))
    by_contra! hn
    have dj : dist x j < 2 * h := by linarith [dist_triangle x y j, dist_comm x y]
    have hb := hx.near (s := h) hg (by linarith : dist x j < 4 * h) (by linarith)
    obtain ⟨w, hw⟩ := only_grid N hh (by linarith) le_rfl hb hj
    rw [A.flat hy hb.mem (.inl (by linarith)), he, hw, hz] at hn
    exact (Grid.cube_min hh hyz w).not_gt hn

theorem cell_image (hh : 0 < h) (hg : 4 * h ≤ A.gap) (hx : A.Inside b x (4 * h))
    {z : Lattice} (hz : A.coord b x = Grid.point h z) :
    A.coord b '' N.cell x = Grid.cube h z := by
  rw [exact_cell N hh hg hx hz]
  ext u
  constructor
  · rintro ⟨y, ⟨-, hy⟩, rfl⟩
    exact hy
  · intro hu
    have hd : dist u (A.coord b x) < h := by rw [hz]; exact Grid.radius hh hu
    obtain ⟨y, hy, rfl⟩ := hx.euclid (mem_ball.mpr (by linarith : dist u (A.coord b x) < 4*h))
    exact ⟨y, ⟨hy, hu⟩, rfl⟩

end Atlas

end Ordered.Charts
