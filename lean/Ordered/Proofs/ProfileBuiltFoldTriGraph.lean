-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFoldTriTail
public import Ordered.Proofs.ProfileBuiltFoldTriMesh

/-! The triangle row of the folded graph as an integral over pairs, with its uniform bound. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts Curvature Collars Pressure QuarticField

variable (P : Charts.Physical) {v : E} (a : Motion.Axes v) (s : Bool)

theorem foldTri_width : 20*width ≤ (1/5:ℝ) := by norm_num [width]

theorem foldTri_green (n : ℕ) : QuarticField.green n = Dyadic.lat (QuarticField.mesh n) :=
  (scalarFold_green (Flat.kernel_massive one_pos (QuarticField.mesh_pos n))).symm

variable {P a}

/-- A function of two vertices as an integral. -/
theorem foldTri_pairs {n : ℕ} {c : ℝ} (Y : P.Folded a (factor P) n c) (K : Y.I → Y.I → ℝ) :
    Integrable (fun p : Coordinates × Coordinates => K (Y.vertex p.1) (Y.vertex p.2))
      ((P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))) ∧
    ∫ p, K (Y.vertex p.1) (Y.vertex p.2) ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P)) =
      ∑ j, ∑ l, Y.G.w j*(Y.G.w l*K j l) := by
  have hm : Measurable (fun p : Coordinates × Coordinates => K (Y.vertex p.1) (Y.vertex p.2)) := Y.cells.measurable_pair K
  have hi : Integrable (fun p : Coordinates × Coordinates => K (Y.vertex p.1) (Y.vertex p.2))
      ((P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (∑ j, ∑ l, |K j l|) (ae_of_all _ fun p => ?_)
    exact (Finset.single_le_sum (f := fun l => |K (Y.vertex p.1) l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (Y.vertex p.2))).trans (Finset.single_le_sum (f := fun j => ∑ l, |K j l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ (Y.vertex p.1)))
  refine ⟨hi,?_⟩
  have h1 (F : Y.I → ℝ) : ∫ y, F (Y.vertex y) ∂P.coordMeasure (factor P) = ∑ i, Y.G.w i*F i := by
    have h := Y.cells.sum_eq F
    simp only [Y.exact,one_mul] at h
    exact h
  rw [integral_prod _ hi]
  refine (integral_congr_ae (ae_of_all _ fun x => h1 (K (Y.vertex x)))).trans
    ((h1 fun j => ∑ l, Y.G.w l*K j l).trans ?_)
  exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _

/-- The triangle row is the tail of the lattice minus the integral of the subtracted summand. -/
theorem foldTri_mesh {n : ℕ} {c : ℝ} (Y : P.Folded a (factor P) n c) (hm : 4*QuarticField.mesh n ≤ 1/1000) {i : Y.I}
    (hx : Y.InnerOf (1/4) s i) : Y.sf_row3 i = foldTri_tail (QuarticField.mesh n) (1/160) -
      ∫ p, P.tri_cell width_pos (width_small P) s Y (1/160) i (Y.vertex p.1) (Y.vertex p.2)
        ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P)) := by
  let h := QuarticField.mesh n
  have hh : 0 < h := QuarticField.mesh_pos n
  have X := P.sf_flat width_pos (width_small P) foldTri_width s Y (by linarith)
  have hR := P.sf_room width_pos (width_small P) s Y (r := 1/160) (ρ₁ := 1/5) (by norm_num) (by norm_num) hx
  let N := Finset.univ.filter (P.tri_inside width_pos (width_small P) s Y (1/160) i)
  let e (j l : Y.I) := CubicWindow.E h (Y.site j - Y.site i)^2*CubicWindow.E h (Y.site l - Y.site j)^2*
    CubicWindow.E h (Y.site l - Y.site i)^2
  have hE : Dyadic.lat h = CubicWindow.E h := (foldTri_green n).symm.trans (CubicWindow.green_eq n)
  let B := (CubicWindow.gap_finite hh 0 ((1/160)^2)).toFinset
  have hB (z : Flat.Z) : z ∈ B ↔ foldTri_near h (1/160) z := by
    simp [B,foldTri_near,CubicWindow.gap]
  have hs := foldTri_split hh B hB
  have hball : ∑ z ∈ B, ∑ y ∈ B, h^6*(Dyadic.lat h z^2*Dyadic.lat h (y-z)^2*Dyadic.lat h y^2) =
      ∑ j ∈ N, ∑ l ∈ N, h^6*e j l := by
    rw [X.ball_sum hR fun z => ∑ y ∈ B, h^6*(Dyadic.lat h z^2*Dyadic.lat h (y-z)^2*Dyadic.lat h y^2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [X.ball_sum hR fun y => h^6*(Dyadic.lat h (Y.site j - Y.site i)^2*
      Dyadic.lat h (y-(Y.site j - Y.site i))^2*Dyadic.lat h y^2)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [e,hE,sub_sub_sub_cancel_right]
  rw [hball] at hs
  let T (j l : Y.I) := Y.valid.C i j^2*Y.valid.C j l^2*Y.valid.C l i^2
  have tin {j l : Y.I} (h' : P.tri_inside width_pos (width_small P) s Y (1/160) i j ∧
      P.tri_inside width_pos (width_small P) s Y (1/160) i l) :
      P.tri_cell width_pos (width_small P) s Y (1/160) i j l = T j l - e j l := congrArg (T j l - ·) (ite_eq_left h')
  have tout {j l : Y.I} (h' : ¬(P.tri_inside width_pos (width_small P) s Y (1/160) i j ∧
      P.tri_inside width_pos (width_small P) s Y (1/160) i l)) :
      P.tri_cell width_pos (width_small P) s Y (1/160) i j l = T j l - 0 := congrArg (T j l - ·) (ite_eq_right h')
  have hc : (∑ j, ∑ l, Y.G.w j*(Y.G.w l*P.tri_cell width_pos (width_small P) s Y (1/160) i j l)) =
      (∑ j, ∑ l, Y.G.w j*Y.G.w l*(Y.valid.C i j^2*Y.valid.C j l^2*Y.valid.C l i^2)) - ∑ j ∈ N, ∑ l ∈ N, h^6*e j l := by
    rw [Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P.tri_inside width_pos (width_small P) s Y (1/160) i j
    · rw [ite_eq_left hj,Finset.sum_filter,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : P.tri_inside width_pos (width_small P) s Y (1/160) i l
      · rw [ite_eq_left hl,tin ⟨hj,hl⟩,X.weight j hj.1 (hR _ hj.2),X.weight l hl.1 (hR _ hl.2)]
        change h^3*(h^3*(T j l - e j l)) = h^3*h^3*T j l - h^6*e j l
        ring
      · rw [ite_eq_right hl,tout fun h' => hl h'.2]
        change Y.G.w j*(Y.G.w l*(T j l - 0)) = Y.G.w j*Y.G.w l*T j l - 0
        ring
    · rw [ite_eq_right hj,sub_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [tout fun h' => hj h'.1]
      change Y.G.w j*(Y.G.w l*(T j l - 0)) = Y.G.w j*Y.G.w l*T j l
      ring
  rw [(foldTri_pairs Y (P.tri_cell width_pos (width_small P) s Y (1/160) i)).2,hc,Charts.Physical.Folded.sf_row3,
    foldTri_green]
  change h^6*_ - _ = _
  rw [hs]
  ring

/-- For every base point the three places of almost all pairs are distinct. -/
theorem foldTri_distinct (x : Coordinates) : ∀ᵐ p ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P)),
    P.place a p.1 ≠ P.place a x ∧ P.place a p.2 ≠ P.place a x ∧ P.place a p.2 ≠ P.place a p.1 := by
  have h (x : Coordinates) : ∀ᵐ y ∂P.coordMeasure (factor P), P.place a y ≠ P.place a x := by
    filter_upwards [P.sf_distinct false a (factor P) x,P.sf_distinct true a (factor P) x] with y h0 h1
    rcases hs : P.arc y with _ | _
    · exact h0 hs
    · exact h1 hs
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := P.coordMeasure (factor P)) (ν := P.coordMeasure (factor P))).ae (h x)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := P.coordMeasure (factor P)) (ν := P.coordMeasure (factor P))).ae (h x)
  have hp := P.place_measurable a
  have hS : MeasurableSet {p : Coordinates × Coordinates | P.place a p.2 ≠ P.place a p.1} :=
    (measurableSet_eq_fun (hp.comp measurable_snd) (hp.comp measurable_fst)).compl
  have h3 : ∀ᵐ p ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P)), P.place a p.2 ≠ P.place a p.1 :=
    (Measure.ae_prod_iff_ae_ae hS).mpr (ae_of_all _ fun y => h y)
  filter_upwards [h1,h2,h3] with p a b c
  exact ⟨a,b,c⟩

theorem foldTri_square {n : ℕ} {c A₀ : ℝ} (Y : P.Folded a (factor P) n c)
    (hY : Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀) :
    ∫ p, Y.valid.C (Y.vertex p.1) (Y.vertex p.2)^2 ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P)) ≤
      (P.coordMeasure (factor P)).real univ*(7*A₀) := by
  rw [(foldTri_pairs Y fun j l => Y.valid.C j l^2).2]
  have hr (j : Y.I) : ∑ l, Y.G.w l*Y.valid.C j l^2 ≤ 7*A₀ := by
    have h := Ordered.Thermal.Varying.row_bound hY j
    rw [Y.valid.free_eq hY] at h
    exact h
  have hw : ∑ j, Y.G.w j = (P.coordMeasure (factor P)).real univ := by
    have h := Y.cells.sum_eq fun _ => 1
    simp only [Y.exact,mul_one,integral_const,smul_eq_mul] at h
    exact h.symm
  rw [← hw,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hr j) (Y.valid.pos j).le

/-- The summand splits into a dominated part and a bounded multiple of the square of the middle edge. -/
theorem foldTri_dominated {n : ℕ} {c A₀ : ℝ} (Y : P.Folded a (factor P) n c)
    (hY : Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀) (hm : 4*QuarticField.mesh n ≤ 1/1000)
    {x : Coordinates} (hx : Y.InnerOf (1/4) s (Y.vertex x)) :
    ∀ᵐ p ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P)),
      ‖P.tri_cell width_pos (width_small P) s Y (1/160) (Y.vertex x) (Y.vertex p.1) (Y.vertex p.2) -
        P.tri_outside width_pos (width_small P) s Y (1/160) (Y.vertex x) (Y.vertex p.1) (Y.vertex p.2)*
          Y.valid.C (Y.vertex p.1) (Y.vertex p.2)^2‖ ≤ 6*Charts.Physical.triConst A₀^6*P.tri_major a x p := by
  filter_upwards [foldTri_distinct (a := a) x] with p hp
  exact P.tri_cell_bound width_pos (width_small P) s Y hY foldTri_width hm hx hp.1 hp.2.1 hp.2.2

variable (P a)

/-- The uniform bound of the triangle row. -/
theorem scalarFold_tri_bound (c A₀ : ℝ) : ∃ B : ℝ, ∀ᶠ n in atTop, ∀ Y : P.Folded a (factor P) n c,
    Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀ → ∀ s i, Y.InnerOf (1/4) s i →
      |Y.sf_row3 i| ≤ B := by
  obtain ⟨B,hB,hM⟩ := P.tri_major_uniform a (factor P)
  obtain ⟨T,hT⟩ := foldTri_tail_bounded (r := 1/160) (by norm_num)
  let V := (P.coordMeasure (factor P)).real univ
  let K := Charts.Physical.triConst A₀
  refine ⟨T + (6*K^6*B + K^4*(V*(7*A₀))),?_⟩
  have hs : Tendsto QuarticField.mesh atTop (𝓝 0) := Charts.Physical.cubic_mesh_limit
  filter_upwards [hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4000))] with n hn Y hY s i hi
  have hm : 4*QuarticField.mesh n ≤ 1/1000 := by linarith
  obtain ⟨x,rfl⟩ : ∃ x, Y.vertex x = i := by
    by_contra! hn
    have h1 := Y.cells.mass i
    have h2 : {x | Y.cells.site x = i} = ∅ := by
      ext x; exact iff_of_false (hn x) (Set.notMem_empty x)
    rw [h2,measureReal_empty,mul_zero] at h1
    exact (Y.valid.pos i).ne' h1
  let μ := (P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))
  let o (p : Coordinates × Coordinates) := P.tri_outside width_pos (width_small P) s Y (1/160) (Y.vertex x) (Y.vertex p.1) (Y.vertex p.2)*
    Y.valid.C (Y.vertex p.1) (Y.vertex p.2)^2
  let f (p : Coordinates × Coordinates) := P.tri_cell width_pos (width_small P) s Y (1/160) (Y.vertex x) (Y.vertex p.1) (Y.vertex p.2)
  have hf : Integrable f μ := (foldTri_pairs Y (P.tri_cell width_pos (width_small P) s Y (1/160) (Y.vertex x))).1
  have ho : Integrable o μ := (foldTri_pairs Y fun j l => P.tri_outside width_pos (width_small P) s Y (1/160) (Y.vertex x) j l*Y.valid.C j l^2).1
  have hC : Integrable (fun p : Coordinates × Coordinates => Y.valid.C (Y.vertex p.1) (Y.vertex p.2)^2) μ :=
    (foldTri_pairs Y fun j l => Y.valid.C j l^2).1
  have hK : 0 ≤ K := (P.triConst_parts width_pos (width_small P) Y hY).1
  have b1 : |∫ p, (f p - o p) ∂μ| ≤ 6*K^6*B := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hM x).1.const_mul (6*K^6)) (foldTri_dominated s Y hY hm hi)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hM x).2 (by positivity)
  have b2 : |∫ p, o p ∂μ| ≤ K^4*(V*(7*A₀)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hC.const_mul (K^4)) (ae_of_all _ fun p => ?_)).trans ?_
    · rw [norm_mul,Real.norm_of_nonneg (sq_nonneg (Y.valid.C _ _))]
      exact mul_le_mul_of_nonneg_right (P.tri_outside_bound width_pos (width_small P) s Y hY foldTri_width hm hi _ _) (sq_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (foldTri_square Y hY) (by positivity)
  have he : ∫ p, f p ∂μ = (∫ p, (f p - o p) ∂μ) + ∫ p, o p ∂μ := by rw [integral_sub hf ho]; ring
  rw [foldTri_mesh s Y hm hi]
  change |_ - ∫ p, f p ∂μ| ≤ _
  rw [he]
  refine (abs_sub _ _).trans (add_le_add (hT _ (QuarticField.mesh_pos n)) ((abs_add_le _ _).trans (add_le_add b1 b2)))

end Ordered.Profile.Built
end
