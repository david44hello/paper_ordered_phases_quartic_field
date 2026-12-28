-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeTail

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Uniform bounds on the lower-degree terms from the nonzero images -/

open Module MeasureTheory

theorem summable_width_geom {d : ℝ} (hd : 0 < d) :
    Summable (fun k : ℤ => Cube.width k * geom d k) := by
  have he := exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  have h₀ := summable_geometric_of_lt_one (exp_pos (-d)).le he
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
    (r := exp (-d)) (by rwa [Real.norm_eq_abs, abs_of_pos (exp_pos _)])
  have hs := (h₀.add h₁).div_const (1 - exp (-d))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [Cube.width, geom, mul_div_assoc', add_mul, Pi.add_apply] using! hs

namespace Meridian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Meridian E) {b R P : ℝ}

def major (P R : ℝ) (x : E) (k : ℤ) := ∑ i,
  ((1 / (M.band i).a) * geom (P * (M.band i).slope R) k * ‖x‖ * ‖x‖)

theorem major_nonneg (hP : 0 < P) (hR : 0 < R) (x : E) (k : ℤ) :
    0 ≤ M.major P R x k :=
  sum_nonneg fun i _ => mul_nonneg (mul_nonneg (mul_nonneg
    (one_div_nonneg.mpr (M.band i).ha.le)
    (geom_nonneg (mul_pos hP ((M.band i).slope_pos hR)) k)) (norm_nonneg _)) (norm_nonneg _)

theorem summable_major (hP : 0 < P) (hR : 0 < R) (x : E) :
    Summable (fun k => Cube.width k * M.major P R x k) := by
  simp_rw [major, mul_sum]
  refine summable_sum fun i _ => ?_
  have h := summable_width_geom (mul_pos hP ((M.band i).slope_pos hR))
  exact (((h.mul_left (1/(M.band i).a)).mul_right ‖x‖).mul_right ‖x‖).congr
    (fun _ => by ring)

def imageConstant (P R : ℝ) (x : E) := ∑' k, Cube.width k * M.major P R x k

def imageTerm (g : Grid b R) (P : ℝ) (x : E) (k : ℤ) :=
  if k ∈ basic g.m then M.gridCorrection g P k x x else 0

theorem imageTerm_bound (g : Grid b R) (hP : 0 < P) (x : E) (k : ℤ) :
    ‖M.imageTerm g P x k‖ ≤ M.major P R x k := by
  unfold imageTerm
  split
  next hk => exact M.entry_bound _ _ x x (fun i => (M.band i).image_bound g hP hk)
  · rw [norm_zero]
    exact M.major_nonneg hP g.R_pos _ _

theorem diagonal (g : Grid b R) (P : ℝ) (n : ℕ) (x : E) :
    M.gridCov g P n 0 0 x x - M.gridVariance g n x = ∑ k ∈ low n, M.imageTerm g P x k := by
  rw [gridCov, gridVariance, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ basic g.m
  · simp only [imageTerm, hk, ↓reduceIte, mul_zero, cos_zero, one_mul, abs_zero,
      gridCorrection, gridLoop, gridLine, entry, Band.gridImage, image, line,
      Band.rate, sub_mul, sum_sub_distrib]
  · simp [hk, imageTerm]

theorem image_sum_bound (g : Grid b R) (hP : 0 < P) (x : E) (s : Finset ℤ)
    {r : ℝ} (hr : 0 ≤ r) (hs : ∀ k ∈ s, 1 ≤ r * Cube.width k) :
    |∑ k ∈ s, M.imageTerm g P x k| ≤ M.imageConstant P R x * r := by
  rw [← Real.norm_eq_abs, imageConstant, mul_comm]
  have hh := M.summable_major hP g.R_pos x
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hh.sum_le_tsum s (fun k _ => mul_nonneg (Cube.width_pos _).le
      (M.major_nonneg hP g.R_pos x k))) hr)
  rw [mul_sum]
  refine sum_le_sum fun k hk => (M.imageTerm_bound g hP x k).trans ?_
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (M.major_nonneg hP g.R_pos x k) (hs k hk)

theorem image_sum_tail (g : Grid b R) (hP : 0 < P) (x : E) {n m : ℕ} (hn : n ≤ m) :
    |(∑ k ∈ low m, M.imageTerm g P x k) - ∑ k ∈ low n, M.imageTerm g P x k| ≤
      M.imageConstant P R x * (1/2:ℝ)^n := by
  have hlo : low n ⊆ low m := by
    intro k hk
    rw [mem_low] at hk ⊢
    exact hk.trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 16) hn)
  rw [← sum_sdiff_eq_sub hlo]
  refine M.image_sum_bound g hP x _ (by positivity) (fun k hk => ?_)
  have h := (mem_sdiff.mp hk).2
  rw [mem_low, not_le] at h
  have h' : (16:ℝ)^n < |(k:ℝ)| := by exact_mod_cast h
  have ht : (2:ℝ)^n ≤ 16^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [div_pow, one_pow, one_div, one_le_inv_mul₀ (by positivity)]
  unfold Cube.width
  linarith

end Meridian

namespace GaussianSites

variable {T : Type} [MeasurableSpace T] {X : Interaction} {F G : GaussianSites T X}

def imageSize (C : ℝ) := C + 7*C^2 + 6*C^3

theorem ImageBounds.of_variances {δ C : ℝ} (hd : 0 < δ) (hc : 0 ≤ C)
    (hL : F.L = G.L) (hJ : F.J = G.J) (hd' : F.d = G.d)
    (hl : ∀ t, |F.L t| ≤ C) (hq : ∀ t, |quadratic (F.L t) (F.J t) (F.d t)| ≤ C)
    (hf : ∀ t, |F.K t t - F.v t| ≤ C) (hg : ∀ t, |G.K t t - G.v t| ≤ C)
    (ht : ∀ t, |(F.K t t - F.v t) - (G.K t t - G.v t)| ≤ C * δ) :
    F.ImageBounds G δ (imageSize C) := by
  have h₁ : C + 6*C^2 ≤ imageSize C := by
    unfold imageSize
    linarith [sq_nonneg C, pow_nonneg hc 3]
  have h₂ : 6*C^3 + C^2 ≤ imageSize C := by
    unfold imageSize
    linarith [sq_nonneg C]
  refine ⟨hL,fun t => (hl t).trans (by linarith [sq_nonneg C]), ?_, ?_, ?_⟩
  · intro t
    unfold correction
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<6)]
    refine (add_le_add (hq t) (mul_le_mul
      (mul_le_mul_of_nonneg_left (hl t) (by norm_num : (0:ℝ) ≤ 6)) (hf t)
      (abs_nonneg _) (by positivity))).trans ?_
    linarith
  · intro t
    rw [correction, correction, ← hL, ← hJ, ← hd', add_sub_add_left_eq_sub,
      ← mul_sub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<6)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hl t) (by norm_num : (0:ℝ) ≤ 6))
      (ht t) (abs_nonneg _) (by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_right h₁ hd.le, mul_nonneg hc hd.le]
  · intro t
    let x := F.K t t - F.v t
    let y := G.K t t - G.v t
    have he : F.offset t - G.offset t =
        (3 * F.L t * (x+y) + quadratic (F.L t) (F.J t) (F.d t)) * (x-y) := by
      unfold offset x y
      rw [← hL, ← hJ, ← hd']
      ring
    have hs : |x+y| ≤ C+C := (abs_add_le _ _).trans (add_le_add (hf t) (hg t))
    rw [he, abs_mul]
    have ha : |3 * F.L t * (x+y) + quadratic (F.L t) (F.J t) (F.d t)| ≤
        3 * C * (C+C) + C := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3)]
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (hl t) (by norm_num))
        hs (abs_nonneg _) (by positivity)) (hq t)
    refine (mul_le_mul ha (ht t) (abs_nonneg _) (by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_right h₂ hd.le]

variable {U : ℕ → Interaction} {Y : Interaction} {A : ∀ i, GaussianSites T (U i)}
  {D : GaussianSites T Y}

theorem Converges.correction (h : Converges A D) (t : T) :
    Tendsto (fun i => (A i).correction t) atTop (𝓝 (D.correction t)) := by
  unfold GaussianSites.correction quadratic
  exact ((((h.L t).const_mul 48).mul (h.J t)).add ((h.d t).div_const 2)).add
    (((h.L t).const_mul 6).mul ((h.K t t).sub (h.v t)))

theorem Converges.offset (h : Converges A D) (t : T) :
    Tendsto (fun i => (A i).offset t) atTop (𝓝 (D.offset t)) := by
  unfold GaussianSites.offset quadratic
  have he := (h.K t t).sub (h.v t)
  exact (((h.L t).const_mul 3).mul (he.pow 2)).add
    (((((h.L t).const_mul 48).mul (h.J t)).add ((h.d t).div_const 2)).mul he)

theorem Converges.images {A' : ∀ i, GaussianSites T (U i)} {D' : GaussianSites T Y}
    (h : Converges A D) (h' : Converges A' D') {δ B : ℝ}
    (hi : ∀ i, (A i).ImageBounds (A' i) δ B) : D.ImageBounds D' δ B := by
  constructor
  · funext t
    exact tendsto_nhds_unique (h.L t) ((h'.L t).congr' (Eventually.of_forall
      (fun i => congrFun (hi i).same.symm t)))
  · exact fun t => le_of_tendsto (h.L t).abs (Eventually.of_forall fun i => (hi i).leading t)
  · exact fun t => le_of_tendsto (h.correction t).abs (Eventually.of_forall fun i => (hi i).quad t)
  · exact fun t => le_of_tendsto ((h.correction t).sub (h'.correction t)).abs
      (Eventually.of_forall fun i => (hi i).quad_diff t)
  · exact fun t => le_of_tendsto ((h.offset t).sub (h'.offset t)).abs
      (Eventually.of_forall fun i => (hi i).zero_diff t)

end GaussianSites

namespace Rings.Realizes

variable {T ι E : Type} [MeasurableSpace T] [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Rings T ι E} {M : Meridian E}
  {b R P : ℝ} {ν : Measure T} {U : ℕ → Interaction} {Y : Interaction} {g : ℕ → Grid b R}
  (W : G.Realizes M ν g P U Y)

theorem images (hm : Tendsto (fun i => (g i).m) atTop atTop) (hP : 0 < P) :
    ∃ B, ∀ n m : ℕ, n ≤ m →
      (∀ i, (W.grid m i).ImageBounds (W.grid n i) ((1/2:ℝ)^n) B) ∧
      (W.limit m).ImageBounds (W.limit n) ((1/2:ℝ)^n) B := by
  let Q (i : ℕ) (r : ι) :=
    quadratic (G.vol * G.L r) (M.gridJ (g i) G.x G.w G.L r) (G.vol * G.d r)
  have hq (r : ι) : Tendsto (fun i => |Q i r|) atTop
      (𝓝 |quadratic (G.vol * G.L r) (M.contJ G.x G.w G.L r) (G.vol * G.d r)|) :=
    (((M.tendsto_J hm G.x G.w G.L r).const_mul _).add tendsto_const_nhds).abs
  obtain ⟨q,hQ⟩ := (tendsto_finsetSum univ fun r _ => hq r).bddAbove_range
  obtain ⟨a,ha⟩ := Set.finite_range (fun r => M.imageConstant P R (G.x r)) |>.bddAbove
  let C := |G.A| + |a| + |q|
  have hC : 0 ≤ C := by unfold C; positivity
  have h₁ (r : ι) : M.imageConstant P R (G.x r) ≤ C := by
    unfold C
    linarith [ha (Set.mem_range_self r), le_abs_self a, abs_nonneg G.A, abs_nonneg q]
  have he (i k : ℕ) (t : T) :
      (W.grid k i).K t t - (W.grid k i).v t =
        ∑ j ∈ low k, M.imageTerm (g i) P (G.x (G.ring t)) j := by
    rw [(W.grid_data k i).K, sub_self, sub_self, (W.grid_data k i).v, M.diagonal]
  have h₂ (i k : ℕ) (t : T) : |(W.grid k i).K t t - (W.grid k i).v t| ≤ C := by
    rw [he]
    have ht := M.image_sum_bound (g i) hP (G.x (G.ring t)) (low k)
      (show (0:ℝ) ≤ 1 by norm_num) (fun j _ => by simp [Cube.width])
    rw [mul_one] at ht
    exact ht.trans (h₁ _)
  refine ⟨GaussianSites.imageSize C,fun n m hn => ?_⟩
  have hi (i : ℕ) : (W.grid m i).ImageBounds (W.grid n i) ((1/2:ℝ)^n)
      (GaussianSites.imageSize C) := by
    let H := W.grid_data m i
    let L := W.grid_data n i
    refine GaussianSites.ImageBounds.of_variances (by positivity) hC
      (funext fun t => (H.L t).trans (L.L t).symm)
      (funext fun t => (H.J t).trans (L.J t).symm)
      (funext fun t => (H.d t).trans (L.d t).symm) ?_ ?_ (h₂ i m) (h₂ i n) ?_
    · intro t
      rw [H.L, abs_of_pos (G.ha.trans_le (G.coeff _).1)]
      unfold C
      linarith [(G.coeff (G.ring t)).2, le_abs_self G.A, abs_nonneg a, abs_nonneg q]
    · intro t
      rw [H.L, H.J, H.d]
      have ht : |Q i (G.ring t)| ≤ q :=
        (single_le_sum (f := fun r => |Q i r|) (fun _ _ => abs_nonneg _)
          (mem_univ (G.ring t))).trans (hQ (Set.mem_range_self i))
      exact ht.trans (by unfold C; linarith [le_abs_self q, abs_nonneg G.A, abs_nonneg a])
    · intro t
      rw [he, he]
      exact (M.image_sum_tail (g i) hP _ hn).trans
        (mul_le_mul_of_nonneg_right (h₁ _) (by positivity))
  exact ⟨hi, (W.fixed hm hP m).conv.images (W.fixed hm hP n).conv hi⟩

/-- Standard analytic and realization inputs for a single period.
The image estimates have already been proved from the mode formulas. -/
structure Inputs : Prop where
  cross_grid : ∀ i n, 1 ≤ n → ∀ m, n ≤ m →
    (W.grid m i).Coupled (W.grid n i) (W.grid n i).selfCov
  cross_limit : ∀ n, 1 ≤ n → ∀ m, n ≤ m →
    (W.limit m).Coupled (W.limit n) (W.limit n).selfCov
  rows : ∃ H, ∀ n, 1 ≤ n → ∀ m, n ≤ m →
    (∀ i, (W.grid m i).Rows (W.grid n i) ν ((1/2:ℝ)^n) H) ∧
    (W.limit m).Rows (W.limit n) ν ((1/2:ℝ)^n) H
  grid_value : ∀ i, (U i).V =ᵐ[(U i).μ] (U i).cutoffValue
  limit_value : Y.V =ᵐ[Y.μ] Y.cutoffValue
  grid_chaos : ∀ i, (U i).Hypercontractive
  limit_chaos : Y.Hypercontractive

theorem Inputs.estimates {W : G.Realizes M ν g P U Y} (h : W.Inputs)
    (hm : Tendsto (fun i => (g i).m) atTop atTop) (hP : 0 < P) : W.Estimates := by
  obtain ⟨B,hb⟩ := W.images hm hP
  obtain ⟨H,hh⟩ := h.rows
  refine ⟨⟨B,H,fun i => ?_,?_⟩,h.grid_value,h.limit_value,h.grid_chaos,h.limit_chaos⟩
  · exact ⟨h.cross_grid i,fun n _ m hnm => (hb n m hnm).1 i,
      fun n hn m hnm => (hh n hn m hnm).1 i⟩
  · exact ⟨h.cross_limit,fun n _ m hnm => (hb n m hnm).2,
      fun n hn m hnm => (hh n hn m hnm).2⟩

end Rings.Realizes

end Ordered.Longitude
