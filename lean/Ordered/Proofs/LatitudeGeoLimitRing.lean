-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoLimitPoly
public import Ordered.Proofs.LatitudeGeoChart

/-! The ring graphs identify the heat of any graph family with the same limit resolvent. Their resolvents converge in Hilbert–Schmidt norm to the resolvent of the heat family. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal RealInnerProductSpace
namespace Ordered.Charts.RingHeat

section Kernels
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem hs_norm {k : X × X → ℝ} (hk : MemLp k 2 (μ.prod μ)) (T : Space μ →L[ℝ] Space μ)
    (hT : ∀ g : Space μ, ⇑(T g) =ᵐ[μ] fun x => ∫ y, k (x,y) * g y ∂μ) :
    ‖T‖ ≤ ‖hk.toLp k‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro g
  apply le_of_sq_le_sq _ (by positivity)
  have hi : Integrable (fun p => k p^2) (μ.prod μ) := hk.integrable_sq
  have hn : ‖hk.toLp k‖^2 = ∫ x, ∫ y, k (x,y)^2 ∂μ ∂μ := by
    rw [Heat.Kernel.sq_norm, ← integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp] with p hp
    rw [hp]
  rw [mul_pow, hn, Heat.Kernel.sq_norm, ← integral_mul_const]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hi.integral_prod_left.mul_const _)
  have hs : ∀ᵐ x ∂μ, AEStronglyMeasurable (fun y => k (x,y)) μ :=
    hk.aestronglyMeasurable.prodMk_left
  filter_upwards [hT g, hi.prod_right_ae, hs] with x hx h1 h2
  have h3 : MemLp (fun y => k (x,y)) 2 μ := (memLp_two_iff_integrable_sq h2).mpr h1
  have h4 : (∫ y, k (x,y) * g y ∂μ) = ⟪h3.toLp _, g⟫ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h3.coeFn_toLp] with y hy
    rw [hy, Real.inner_apply]
  have h5 : ‖h3.toLp _‖^2 = ∫ y, k (x,y)^2 ∂μ := by
    rw [Heat.Kernel.sq_norm]
    apply integral_congr_ae
    filter_upwards [h3.coeFn_toLp] with y hy
    rw [hy]
  change (T g) x ^ 2 ≤ (∫ y, k (x,y)^2 ∂μ) * ‖g‖^2
  rw [hx, h4, ← h5, ← mul_pow]
  exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))

theorem small_mono {A : Heat.Kernel X} {a b : ℝ} (h : A.Small μ a) (hab : |a| ≤ b) :
    A.Small μ b := fun v hv hb => (h v hv hb).trans (mul_le_mul_of_nonneg_right
      (by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2)
      (integral_nonneg fun _ => sq_nonneg _))

theorem act_int (A : Heat.Kernel X) {v : X → ℝ} (hv : Measurable v) (hb : ∃ c, ∀ x, ‖v x‖ ≤ c) :
    MemLp (fun x => ∫ z, A.val (x,z) * v z ∂μ) 2 μ ∧
      ∀ x, Integrable (fun z => A.val (x,z) * v z) μ := by
  obtain ⟨c,hc⟩ := hb
  have hm : Measurable fun p : X × X => A.val p * v p.2 := A.meas.mul (hv.comp measurable_snd)
  have hle (p : X × X) : ‖A.val p * v p.2‖ ≤ A.bound * c := by
    rw [norm_mul]
    exact mul_le_mul (A.le p) (hc _) (norm_nonneg _) ((norm_nonneg _).trans (A.le p))
  refine ⟨MemLp.of_bound hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (A.bound * c * μ.real univ) (ae_of_all _ fun x =>
      norm_integral_le_of_norm_le_const (ae_of_all _ fun z => hle (x,z))), fun x => ?_⟩
  exact Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (A.bound * c) (ae_of_all _ fun z => hle (x,z))

theorem small_trans {A B C : Heat.Kernel X} {a b : ℝ} (h1 : (A.diff B).Small μ a)
    (h2 : (B.diff C).Small μ b) : (A.diff C).Small μ (2*(|a|+|b|)) := by
  intro v hv hb
  have k1 := h1 v hv hb
  have k2 := h2 v hv hb
  obtain ⟨m1,i1⟩ := act_int (μ := μ) (A.diff B) hv hb
  obtain ⟨m2,i2⟩ := act_int (μ := μ) (B.diff C) hv hb
  have he (x : X) : (∫ z, (A.diff C).val (x,z) * v z ∂μ) =
      (∫ z, (A.diff B).val (x,z) * v z ∂μ) + ∫ z, (B.diff C).val (x,z) * v z ∂μ := by
    rw [← integral_add (i1 x) (i2 x)]
    congr 1
    funext z
    simp only [Heat.Kernel.diff]
    ring
  have hv0 : 0 ≤ ∫ z, v z^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  calc _ ≤ ∫ x, (2 * (∫ z, (A.diff B).val (x,z) * v z ∂μ)^2 +
        2 * (∫ z, (B.diff C).val (x,z) * v z ∂μ)^2) ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          ((m1.integrable_sq.const_mul 2).add (m2.integrable_sq.const_mul 2))
        refine ae_of_all _ fun x => ?_
        change (∫ z, (A.diff C).val (x,z) * v z ∂μ)^2 ≤
          2 * (∫ z, (A.diff B).val (x,z) * v z ∂μ)^2 + 2 * (∫ z, (B.diff C).val (x,z) * v z ∂μ)^2
        rw [he]
        nlinarith [sq_nonneg ((∫ z, (A.diff B).val (x,z) * v z ∂μ) -
          ∫ z, (B.diff C).val (x,z) * v z ∂μ)]
    _ ≤ 2 * (a^2 * ∫ z, v z^2 ∂μ) + 2 * (b^2 * ∫ z, v z^2 ∂μ) := by
        rw [integral_add (m1.integrable_sq.const_mul 2) (m2.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
        linarith
    _ = (2*a^2 + 2*b^2) * ∫ z, v z^2 ∂μ := by ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hv0
        rw [← sq_abs a, ← sq_abs b]
        nlinarith [abs_nonneg a, abs_nonneg b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]

/-- Choose one rate from all the eventual bounds. -/
theorem small_rate {A : ℕ → Heat.Kernel X} (h0 : ∀ i, ∃ a, (A i).Small μ a)
    (h : ∀ ε > 0, ∀ᶠ i in atTop, (A i).Small μ ε) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ i, (A i).Small μ (δ i) := by
  let D (i : ℕ) : Set ℝ := {a | 0 ≤ a ∧ (A i).Small μ a}
  have hb (i : ℕ) : BddBelow (D i) := ⟨0, fun _ ha => ha.1⟩
  have hn (i : ℕ) : (D i).Nonempty := by
    obtain ⟨a,ha⟩ := h0 i
    exact ⟨|a|, abs_nonneg _, small_mono ha le_rfl⟩
  refine ⟨fun i => sInf (D i) + 1/((i:ℝ)+1), ?_, fun i => ?_⟩
  · have h1 : Tendsto (fun i => sInf (D i)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h (ε/2) (half_pos hε)] with i hi
      have h2 : 0 ≤ sInf (D i) := le_csInf (hn i) fun _ ha => ha.1
      have h3 : sInf (D i) ≤ ε/2 := csInf_le (hb i) ⟨(half_pos hε).le,hi⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]
      linarith
    simpa using h1.add tendsto_one_div_add_atTop_nhds_zero_nat
  · obtain ⟨a,ha,hlt⟩ := exists_lt_of_csInf_lt (hn i)
      (show sInf (D i) < sInf (D i) + 1/((i:ℝ)+1) by
        have : (0:ℝ) < 1/((i:ℝ)+1) := by positivity
        linarith)
    exact small_mono ha.2 (by rw [abs_of_nonneg ha.1]; exact hlt.le)

variable {ι : Type*} [Fintype ι] {G : Mesh ι} (Q : Cells μ G)

/-- The kernel of the lifted resolvent. -/
theorem solve_kernel (h : G.Valid) (g : Space μ) : ⇑(solveOp Q h g) =ᵐ[μ] fun x =>
    ∫ y, (√(Q.density (Q.site x)) * √(Q.density (Q.site y)) * h.C (Q.site x) (Q.site y)) *
      g y ∂μ := by
  refine (lift_ae Q _).trans (ae_of_all _ fun x => ?_)
  classical
  dsimp only
  have hz : (∫ y, (√(Q.density (Q.site x)) * √(Q.density (Q.site y)) *
      h.C (Q.site x) (Q.site y)) * g y ∂μ) =
      ∫ z, ∑ j, √(Q.density (Q.site x)) * (G.w j * h.C (Q.site x) j) *
        (√(Q.density (Q.site z)) * G.delta j (Q.site z) * g z) ∂μ := by
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp only
    rw [Finset.sum_eq_single (Q.site z)]
    · have := (h.pos (Q.site z)).ne'
      simp only [Mesh.delta, ite_true]
      field_simp
    · intro j _ hj
      simp [Mesh.delta, Ne.symm hj]
    · simp
  have hi (j : ι) : Integrable (fun z => √(Q.density (Q.site z)) * G.delta j (Q.site z) *
      g z) μ :=
    memLp_one_iff_integrable.mp ((step_mem Q (G.delta j)).fun_mul (Lp.memLp g))
  rw [hz, integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
  simp only [integral_const_mul, ← down_integral]
  have hk := h.represent (down Q g) (Q.site x)
  change √(Q.density (Q.site x)) * (h.iso.symm (down Q g) (Q.site x)) = _
  rw [hk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end Kernels
end Ordered.Charts.RingHeat

namespace Ordered.Charts.Physical
open RingHeat Thermal

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem root_close {a b δ : ℝ} (ha : |a - 1| < δ) (hb : |b - 1| < δ) (hd : δ ≤ 1) :
    |√a * √b - 1| ≤ 3*δ := by
  have hs {c : ℝ} (hc : |c - 1| < δ) : |√c - 1| ≤ |c - 1| ∧ √c ≤ 2 := by
    have h0 : 0 ≤ c := by linarith [(abs_lt.mp hc).1]
    have h1 := sqrt_nonneg c
    have h2 : c - 1 = (√c - 1) * (√c + 1) := by linear_combination -(sq_sqrt h0)
    refine ⟨?_, sqrt_le_iff.mpr ⟨by norm_num, by linarith [(abs_lt.mp hc).2]⟩⟩
    rw [h2, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)
  have he : √a * √b - 1 = (√a - 1) * √b + (√b - 1) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg b)]
  have h3 := mul_le_mul ((hs ha).1.trans ha.le) (hs hb).2 (sqrt_nonneg b)
    ((abs_nonneg _).trans ha.le)
  linarith [(hs hb).1]

/-- Norm convergence of the ring resolvents to the operator with the limit kernel. -/
theorem ring_solve (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hR : P.RingLimit hℓ hT S)
    {L : RingHeat.Space (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) →L[ℝ]
      RingHeat.Space (P.coordMeasure (P.smoothFactor ℓ hℓ hT))}
    (hL : ∀ g : RingHeat.Space (P.coordMeasure (P.smoothFactor ℓ hℓ hT)),
      ⇑(L g) =ᵐ[P.coordMeasure (P.smoothFactor ℓ hℓ hT)] fun x =>
        ∫ y, P.resolvent S (x,y) * g y ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) :
    Tendsto (fun r : ℕ => solveOp (P.partition hℓ hT (r+2) (r+1) (r+1))
      (P.ringModel (P.smoothFactor ℓ hℓ hT) (r+2) (r+1) (r+1)).ok) atTop (𝓝 L) := by
  let F := P.smoothFactor ℓ hℓ hT
  let μ := P.coordMeasure F
  let n (r : ℕ) := r+2
  let m (r : ℕ) := r+1
  let N (r : ℕ) := r+1
  have hn : ∀ r, 2 ≤ n r := fun r => by simp only [n]; omega
  have tn : Tendsto n atTop atTop := tendsto_add_atTop_nat 2
  have tm : Tendsto m atTop atTop := tendsto_add_atTop_nat 1
  let R := fun r => P.ringModel F (n r) (m r) (N r)
  let Q := fun r => P.partition hℓ hT (n r) (m r) (N r)
  have hop := hR n m N hn tn tm tm
  have hS := P.coordinate_heat hℓ hT hn tm S.kernel S.half hop
  have hi : Strong (μ.prod μ) 2 (Cells.kernel Q fun r => (R r).C) (P.resolvent S) :=
    Cells.inverse_limit (P := fun s => (S.kernel s).val) Q (fun r => (R r).ok)
      (fun r => P.chart_heat hℓ hT (hn r) (m r) (N r)) (D := 25^3) (by norm_num)
      (fun r i => (P.partition_bounds hℓ hT i).1) S.measurable (fun s hs => (hS s hs).2)
  let c (r : ℕ) := (hi.mem r).toLp _
  let g := hi.limit.toLp (P.resolvent S)
  have hc : Tendsto c atTop (𝓝 g) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hi.mem _ hi.limit).mpr hi.norm
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := ‖g‖ + 1
  have hM : 0 < M := by positivity
  let δ := min 1 (ε/(6*M))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  filter_upwards [(Metric.tendsto_nhds.mp hc) (min 1 (ε/2)) (by positivity),
    tm.eventually (P.density_uniform hℓ hT hδ)] with r h1 h2
  rw [dist_eq_norm] at h1 ⊢
  have h3 : ‖c r‖ ≤ M := by
    have := norm_le_norm_add_norm_sub' (c r) g
    linarith [h1.trans_le (min_le_left _ _)]
  let k (x : Coordinates × Coordinates) := √((Q r).density ((Q r).site x.1)) *
    √((Q r).density ((Q r).site x.2)) * (R r).C ((Q r).site x.1) ((Q r).site x.2)
  have hkm : MemLp k 2 (μ.prod μ) := (Q r).pair_mem (fun i j => √((Q r).density i) *
    √((Q r).density j) * (R r).C i j) 2
  have hd := hkm.sub hi.limit
  have h4 := hs_norm hd (solveOp (Q r) (R r).ok - L) fun f => by
    filter_upwards [solve_kernel (Q r) (R r).ok f, hL f,
      Lp.coeFn_sub (solveOp (Q r) (R r).ok f) (L f),
      hkm.integrable_sq.prod_right_ae, hi.limit.integrable_sq.prod_right_ae,
      hkm.aestronglyMeasurable.prodMk_left, hi.limit.aestronglyMeasurable.prodMk_left]
      with x a1 a2 a3 a4 a5 a6 a7
    change (solveOp (Q r) (R r).ok f - L f) x = _
    rw [a3, Pi.sub_apply, a1, a2]
    have b1 : MemLp (fun y => k (x,y)) 2 μ := (memLp_two_iff_integrable_sq a6).mpr a4
    have b2 : MemLp (fun y => P.resolvent S (x,y)) 2 μ := (memLp_two_iff_integrable_sq a7).mpr a5
    have c1 : Integrable (fun y => k (x,y) * f y) μ :=
      memLp_one_iff_integrable.mp (b1.fun_mul (Lp.memLp f))
    have c2 : Integrable (fun y => P.resolvent S (x,y) * f y) μ :=
      memLp_one_iff_integrable.mp (b2.fun_mul (Lp.memLp f))
    refine (integral_sub c1 c2).symm.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    simp only [Pi.sub_apply]
    ring
  refine h4.trans_lt ?_
  have h5 : hd.toLp _ = (hkm.toLp k - c r) + (c r - g) := by
    have e1 : hd.toLp _ = hkm.toLp k - g := MemLp.toLp_sub hkm hi.limit
    rw [e1]; abel
  have h6 : ‖hkm.toLp k - c r‖ ≤ 3*δ * ‖c r‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (hkm.toLp k) (c r), hkm.coeFn_toLp, (hi.mem r).coeFn_toLp]
      with x a1 a2 a3
    rw [a1, Pi.sub_apply, a2, a3]
    have b1 := h2 (n r) (m r) ((Q r).site x.1)
    have b2 := h2 (n r) (m r) ((Q r).site x.2)
    have b3 := root_close b1 b2 (min_le_left _ _)
    have b4 : k x - Cells.kernel Q (fun r => (R r).C) r x =
        (√((Q r).density ((Q r).site x.1)) * √((Q r).density ((Q r).site x.2)) - 1) *
          Cells.kernel Q (fun r => (R r).C) r x := by
      simp only [k, Cells.kernel]; ring
    rw [b4, norm_mul]
    exact mul_le_mul_of_nonneg_right b3 (norm_nonneg _)
  have h7 : 3*δ*‖c r‖ ≤ ε/2 := by
    calc _ ≤ 3*(ε/(6*M))*M := by
          have : δ ≤ ε/(6*M) := min_le_right _ _
          gcongr
      _ = _ := by field_simp; ring
  rw [h5]
  refine (norm_add_le _ _).trans_lt ?_
  linarith [h1.trans_le (min_le_right _ _)]

/-- Heat convergence of a graph family from norm convergence of its resolvents. -/
theorem heat_limit (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hR : P.RingLimit hℓ hT S)
    {I : ℕ → Type*} [∀ i, Fintype (I i)] {G : ∀ i, Mesh (I i)}
    (Q : ∀ i, Cells (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) (G i)) (hG : ∀ i, (G i).Valid)
    {L : RingHeat.Space (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) →L[ℝ]
      RingHeat.Space (P.coordMeasure (P.smoothFactor ℓ hℓ hT))}
    (hL : ∀ g : RingHeat.Space (P.coordMeasure (P.smoothFactor ℓ hℓ hT)),
      ⇑(L g) =ᵐ[P.coordMeasure (P.smoothFactor ℓ hℓ hT)] fun x =>
        ∫ y, P.resolvent S (x,y) * g y ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT))
    (hQ : Tendsto (fun i => solveOp (Q i) (hG i)) atTop (𝓝 L)) :
    ∀ t > 0, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ i,
      (((Q i).embedded t).diff (S.kernel t)).Small
        (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) (δ i) := by
  intro t ht
  let F := P.smoothFactor ℓ hℓ hT
  let R := fun r : ℕ => P.ringModel F (r+2) (r+1) (r+1)
  let Q' := fun r : ℕ => P.partition hℓ hT (r+2) (r+1) (r+1)
  obtain ⟨δ,hδ,hs⟩ := hR (fun r => r+2) (fun r => r+1) (fun r => r+1)
    (fun r => Nat.le_add_left 2 r) (tendsto_add_atTop_nat 2) (tendsto_add_atTop_nat 1)
    (tendsto_add_atTop_nat 1) t ht
  have hc := P.ring_solve hℓ hT S hR hL
  have hd (i r : ℕ) : (((Q i).embedded t).diff ((Q' r).embedded t)).Small (P.coordMeasure F)
      ‖heatOp (Q i) t - heatOp (Q' r) t‖ :=
    (heat_represents (Q i) (hG i) t).difference (heat_represents (Q' r) (R r).ok t)
  apply small_rate
  · exact fun i => ⟨_, small_trans (hd i 0) (hs 0)⟩
  intro ε hε
  obtain ⟨N,hN⟩ := heat_close Q Q' hG (fun r => (R r).ok) hQ hc ht (ε := ε/4) (by positivity)
  obtain ⟨r,h1,h2⟩ := ((eventually_ge_atTop N).and
    ((Metric.tendsto_nhds.mp hδ) (ε/4) (by positivity))).exists
  filter_upwards [eventually_ge_atTop N] with i hi
  refine small_mono (small_trans (hd i r) (hs r)) ?_
  rw [Real.dist_eq, sub_zero] at h2
  have h3 := hN i hi r h1
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
  linarith

end Ordered.Charts.Physical
end
