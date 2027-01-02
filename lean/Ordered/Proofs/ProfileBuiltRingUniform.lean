-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingRows
public import Ordered.Proofs.ProfileBuiltRingEnergy
public import Ordered.Proofs.LatitudeGeoRingImages
public import Ordered.Proofs.ProfileBuiltRingEvenBound

/-! The fourth row of a ring grid after the odd part of the volume change is removed. Its integrand is bounded by the cube of the resolvent times the increment of the resolvent, plus the square. So it is uniformly integrable on pairs of points. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Charts.Physical
open Profile.Built Profile.Built.SrEnergy Thermal

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

/-- The volume of all ring grids has one bound. -/
theorem sr_volume (n m N : ℕ) [NeZero n] [NeZero m] [NeZero N] :
    let F := P.smoothFactor ℓ hℓ hT
    ∑ y, (P.ringModel F n m N).mesh.w y ≤ 25^3 * (P.coordMeasure F).real univ := by
  intro F
  let c := P.partition hℓ hT n m N
  have h := c.sum_eq (fun _ => 1)
  simp only [mul_one] at h
  refine h.symm.trans_le ?_
  have hi := integral_mono_of_nonneg (μ := P.coordMeasure F) (f := fun x => c.density (c.site x))
    (g := fun _ => (25:ℝ)^3) (ae_of_all _ fun x => ?_) (integrable_const _)
    (ae_of_all _ fun x => (P.partition_bounds hℓ hT (c.site x)).2)
  · rw [integral_const,smul_eq_mul,mul_comm] at hi
    exact hi
  · have hh := (P.partition_bounds hℓ hT (c.site x)).1
    change 0 ≤ c.density _
    by_contra! h0
    linarith

theorem sr_decide {I : Type} [Fintype I] (d₁ d₂ : DecidableEq I) {w : I → ℝ} {L : I → I → ℝ}
    {T : ℝ → I → I → ℝ} {A : ℝ} (h : @MarkovHeatSemigroup I _ d₁ w L T A) :
    @MarkovHeatSemigroup I _ d₂ w L T A := Subsingleton.elim d₁ d₂ ▸ h

/-- Any weight of small mass gives a small sum, uniformly in the grid. -/
theorem sr_even_split {ε : ℝ} (hε : 0 < ε) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (n m N : ℕ) [NeZero n] [NeZero m] [NeZero N],
    2 ≤ n → 2 ≤ N →
    let F := P.smoothFactor ℓ hℓ hT
    let G := P.ringModel F n m N
    ∀ β : RingSites n m N → RingSites n m N → ℝ, (∀ x y, 0 ≤ β x y) → (∀ x y, β x y ≤ 1) →
      ∑ x, ∑ y, G.mesh.w x * G.mesh.w y * β x y * |P.srEven F x y| ≤
        Λ * (∑ x, ∑ y, G.mesh.w x * G.mesh.w y * β x y) + ε := by
  obtain ⟨c,hc,hb⟩ := P.sr_even_bound hℓ hT
  let A := 8*√chartNash
  have hA : 0 ≤ A := by unfold A; positivity
  let V := 25^3 * (P.coordMeasure (P.smoothFactor ℓ hℓ hT)).real univ
  have hV0 : 0 ≤ V := by unfold V; positivity
  let S := √(4*(7*A))
  let E₁ := cubeTail A V (100*A*V)
  let E₂ := halfTail A
  have hE₁ : 0 ≤ E₁ := by unfold E₁ cubeTail; positivity
  have hE₂ : 0 ≤ E₂ := by unfold E₂ halfTail; positivity
  have hstep : Tendsto (fun M => c*(7*E₁+V*(7*E₂)) * Rows.step^M) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one Rows.step_pos.le
      (Rows.step_le.trans_lt (by norm_num))).const_mul (c*(7*E₁+V*(7*E₂)))
    rwa [mul_zero] at h
  obtain ⟨M,hM⟩ := (hstep.eventually (gt_mem_nhds hε)).exists
  let Λ := c*(cubeHead A M*S + halfHead A M + 2)
  have hH : 0 ≤ halfHead A M := Finset.sum_nonneg fun k _ => by
    have := Scale.radius_pos k
    positivity
  refine ⟨Λ,mul_nonneg hc (add_nonneg (add_nonneg (mul_nonneg (cubeHead_nonneg hA M)
    (sqrt_nonneg _)) hH) zero_le_two),?_⟩
  intro n m N _ _ _ hn hN F G β h0 h1
  have hp' := P.chart_heat hℓ hT hn m N
  have hC : freeResolvent G.mesh.kernel 1 = G.C := G.ok.free_eq hp'
  obtain ⟨L,hp⟩ : ∃ L, @MarkovHeatSemigroup _ _ (fun a b => Classical.propDecidable (a = b))
      G.mesh.w L G.mesh.kernel A := ⟨_,sr_decide _ _ hp'⟩
  have hw (x) : 0 ≤ G.mesh.w x := (G.ok.pos x).le
  have hC0 (x y) : 0 ≤ G.C x y := by rw [← hC]; exact freeResolvent_nonneg hp' x y
  have hV : ∑ x, G.mesh.w x ≤ V := P.sr_volume hℓ hT n m N
  have hrow (x) : ∑ l, G.mesh.w l * G.C x l^2 ≤ 7*A := by
    have h := freeResolvent_row_L2 hp' (v := 1) le_rfl x
    rw [Real.sqrt_one,inv_one,mul_one,hC] at h
    exact h
  have hS (x y : RingSites n m N) : P.srGap F x y ≤ S := by
    refine Real.sqrt_le_sqrt ?_
    calc
      _ ≤ ∑ l, (2*(G.mesh.w l * G.C x l^2) + 2*(G.mesh.w l * G.C y l^2)) := by
        refine Finset.sum_le_sum fun l _ => ?_
        nlinarith [mul_nonneg (hw l) (sq_nonneg (G.C x l + G.C y l))]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        linarith [hrow x,hrow y]
  have hi (x y : RingSites n m N) : P.srGap F x y = Rows.increment G.mesh.w G.mesh.kernel x y := by
    unfold Rows.increment
    rw [hC]
    rfl
  have t₁ := cube_uniform hp hV (g := P.srGap F) (β := β) (G := S) (E := 100*A*V) (by positivity)
    (fun _ _ => sqrt_nonneg _) hS h0 h1 (fun k => by
      simp only [hi]
      exact increment_uniform hp hV k) M
  rw [hC] at t₁
  have t₂ : ∑ x, ∑ y, G.mesh.w x * G.mesh.w y * β x y * (G.C x y^2*√(G.C x y)) ≤
      halfHead A M * (∑ x, ∑ y, G.mesh.w x * G.mesh.w y * β x y) + V*(7*E₂*Rows.step^M) := by
    have h (x) := half_uniform hp (h0 x) (h1 x) x M
    simp only [hC] at h
    calc
      _ = ∑ x, G.mesh.w x * ∑ y, G.mesh.w y * β x y * (G.C x y^2*√(G.C x y)) := by
        simp only [Finset.mul_sum,mul_assoc]
      _ ≤ ∑ x, G.mesh.w x * (halfHead A M * (∑ y, G.mesh.w y * β x y) + 7*E₂*Rows.step^M) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x)
      _ = halfHead A M * (∑ x, ∑ y, G.mesh.w x * G.mesh.w y * β x y) +
          (∑ x, G.mesh.w x)*(7*E₂*Rows.step^M) := by
        rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [mul_assoc,← Finset.mul_sum]
        ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hV
        (mul_nonneg (by positivity) (pow_pos Rows.step_pos M).le)) _
  have hpt (x y) : |P.srEven F x y| ≤ c*(G.C x y^3*P.srGap F x y + G.C x y^2*√(G.C x y) + 2) := by
    refine (hb n m N hn hN x y).trans (mul_le_mul_of_nonneg_left ?_ hc)
    have h2 : G.C x y^2 ≤ G.C x y^2*√(G.C x y) + 1 := by
      rcases le_total (G.C x y) 1 with h | h
      · have := pow_le_one₀ (n := 2) (hC0 x y) h
        have : 0 ≤ G.C x y^2*√(G.C x y) := by positivity
        linarith
      · have h3 : 1 ≤ √(G.C x y) := Real.one_le_sqrt.mpr h
        nlinarith [sq_nonneg (G.C x y)]
    linarith
  let W := ∑ x, ∑ y, G.mesh.w x * G.mesh.w y * β x y
  calc
    _ ≤ ∑ x, ∑ y, G.mesh.w x * G.mesh.w y * β x y *
        (c*(G.C x y^3*P.srGap F x y + G.C x y^2*√(G.C x y) + 2)) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt x y)
        (mul_nonneg (mul_nonneg (hw x) (hw y)) (h0 x y))
    _ = c*((∑ x, ∑ y, G.mesh.w x * G.mesh.w y * β x y * (G.C x y^3*P.srGap F x y)) +
        (∑ x, ∑ y, G.mesh.w x * G.mesh.w y * β x y * (G.C x y^2*√(G.C x y))) + 2*W) := by
      simp only [W,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ c*((cubeHead A M*S*W + 7*E₁*Rows.step^M) + (halfHead A M*W + V*(7*E₂*Rows.step^M)) + 2*W) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add t₁ t₂) _) hc
    _ = Λ*W + c*(7*E₁+V*(7*E₂))*Rows.step^M := by ring
    _ ≤ _ := add_le_add_right hM.le _

section Pairs
variable (n m N : ℕ) [NeZero n] [NeZero m] [NeZero N]

/-- The L¹ norm of an integrand on pairs of points is a double sum, up to a constant. -/
theorem sr_pair (U : RingSites n m N → RingSites n m N → ℝ) :
    let F := P.smoothFactor ℓ hℓ hT
    let μ := P.coordMeasure F
    let G := P.ringModel F n m N
    (∫ p, ‖(P.partition hℓ hT n m N).integrand U p‖ ∂μ.prod μ) ≤
      25^3 * ∑ x, ∑ y, G.mesh.w x * G.mesh.w y * |U x y| := by
  intro F μ G
  let c := P.partition hℓ hT n m N
  have hd (x) : 0 ≤ c.density x := by
    have hh := (P.partition_bounds hℓ hT (n := n) (m := m) (N := N) x).1
    by_contra! h0
    change 1 ≤ 25^3*c.density x at hh
    linarith
  let Φ := fun x => ∑ y, G.mesh.w y * |U x y|
  have hΦ (x) : 0 ≤ Φ x := Finset.sum_nonneg fun y _ => mul_nonneg (G.ok.pos y).le (abs_nonneg _)
  have h1 (x : Coordinates) : ∫ y, ‖c.integrand U (x,y)‖ ∂μ = Φ (c.site x) := by
    refine Eq.trans ?_ (c.sum_eq fun y => |U (c.site x) y|)
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change ‖c.density _ * U _ _‖ = _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hd _)]
  rw [integral_prod _ (c.integrand_int U).norm]
  refine (integral_congr_ae (ae_of_all _ h1)).trans_le ?_
  have h2 : ∑ x, ∑ y, G.mesh.w x * G.mesh.w y * |U x y| = ∑ x, G.mesh.w x * Φ x := by
    simp only [Φ,Finset.mul_sum,mul_assoc]
  rw [h2,← c.sum_eq Φ,← integral_const_mul]
  have hint (Ψ : RingSites n m N → ℝ) : Integrable (fun x => Ψ (c.site x)) μ := by
    refine Integrable.of_bound (c.step Ψ).aestronglyMeasurable (∑ x, ‖Ψ x‖) (ae_of_all _ fun x => ?_)
    exact Finset.single_le_sum (f := fun x => ‖Ψ x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  refine integral_mono (hint Φ) ((hint fun x => c.density x * Φ x).const_mul _) fun x => ?_
  have hh := (P.partition_bounds hℓ hT (n := n) (m := m) (N := N) (c.site x)).1
  change 1 ≤ 25^3*c.density _ at hh
  calc
    _ = 1*Φ (c.site x) := (one_mul _).symm
    _ ≤ (25^3*c.density (c.site x))*Φ (c.site x) := mul_le_mul_of_nonneg_right hh (hΦ _)
    _ = _ := by ring

end Pairs

section Sequence
variable {n m N : ℕ → ℕ} [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)]
  (hn : ∀ r, 2 ≤ n r) (hN2 : ∀ r, 2 ≤ N r)
include hn hN2

abbrev srEvenAt (r : ℕ) : Coordinates × Coordinates → ℝ :=
  (P.partition hℓ hT (n r) (m r) (N r)).integrand (P.srEven (P.smoothFactor ℓ hℓ hT))

/-- One bound of the L¹ norms. -/
theorem sr_even_norm : ∃ B : ℝ, 0 ≤ B ∧ ∀ r,
    let μ := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    (∫ p, ‖P.srEvenAt hℓ hT (n := n) (m := m) (N := N) r p‖ ∂μ.prod μ) ≤ B ∧
    ∑ x, ∑ y, (P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)).mesh.w x *
      (P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)).mesh.w y *
        |P.srEven (P.smoothFactor ℓ hℓ hT) x y| ≤ B := by
  obtain ⟨Λ,hΛ,h⟩ := P.sr_even_split hℓ hT zero_lt_one
  let V := 25^3 * (P.coordMeasure (P.smoothFactor ℓ hℓ hT)).real univ
  have hV0 : 0 ≤ V := by unfold V; positivity
  have hB : 0 ≤ Λ*V^2+1 := by positivity
  refine ⟨25^3*(Λ*V^2+1),by positivity,fun r => ?_⟩
  intro μ
  let G := P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)
  have hs := h (n r) (m r) (N r) (hn r) (hN2 r) (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  simp only [mul_one] at hs
  have hV : ∑ x, G.mesh.w x ≤ V := P.sr_volume hℓ hT _ _ _
  have hW : ∑ x, ∑ y, G.mesh.w x * G.mesh.w y ≤ V^2 := by
    rw [← Finset.sum_mul_sum,sq]
    have h0 : 0 ≤ ∑ x, G.mesh.w x := Finset.sum_nonneg fun x _ => (G.ok.pos x).le
    exact mul_le_mul hV hV h0 hV0
  have hs' := hs.trans (add_le_add_left (mul_le_mul_of_nonneg_left hW hΛ) 1)
  exact ⟨(P.sr_pair hℓ hT _ _ _ _).trans (mul_le_mul_of_nonneg_left hs' (by norm_num)),
    hs'.trans (le_mul_of_one_le_left hB (by norm_num))⟩

theorem sr_even_integrable :
    let μ := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    UnifIntegrable (P.srEvenAt hℓ hT (n := n) (m := m) (N := N)) 1 (μ.prod μ) := by
  intro μ
  let F := P.smoothFactor ℓ hℓ hT
  let c := fun r => P.partition hℓ hT (n r) (m r) (N r)
  refine unifIntegrable_of le_rfl (by norm_num)
    (fun r => (memLp_one_iff_integrable.mpr ((c r).integrand_int _)).aestronglyMeasurable) fun ε hε => ?_
  obtain ⟨e,he0,he⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have he1 : (0:ℝ) < e := by exact_mod_cast he0
  obtain ⟨Λ,hΛ,h⟩ := P.sr_even_split hℓ hT (ε := (e:ℝ)/(2*25^3)) (by positivity)
  obtain ⟨B,hB,hb⟩ := P.sr_even_norm hℓ hT (n := n) (m := m) (N := N) hn hN2
  let M : ℝ := 25^3*B*(2*25^3)*(Λ+1)/e + 1
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M.toNNReal,fun r => le_trans ?_ he.le⟩
  let G := P.ringModel F (n r) (m r) (N r)
  have hd (x) : 0 ≤ (c r).density x ∧ (c r).density x ≤ 25^3 := by
    have hh := P.partition_bounds hℓ hT (n := n r) (m := m r) (N := N r) x
    refine ⟨?_,hh.2⟩
    by_contra! h0
    have := hh.1
    change 1 ≤ 25^3*(c r).density x at this
    linarith
  let β := fun x y => if M ≤ |(c r).density y * P.srEven F x y| then (1:ℝ) else 0
  have hβ0 (x y) : 0 ≤ β x y := by unfold β; split_ifs <;> norm_num
  have hβ1 (x y) : β x y ≤ 1 := by unfold β; split_ifs <;> norm_num
  have hind : {p | M.toNNReal ≤ ‖P.srEvenAt hℓ hT (n := n) (m := m) (N := N) r p‖₊}.indicator
      (P.srEvenAt hℓ hT (n := n) (m := m) (N := N) r) =
      (c r).integrand (fun x y => β x y * P.srEven F x y) := by
    funext p
    have hiff : M.toNNReal ≤ ‖P.srEvenAt hℓ hT (n := n) (m := m) (N := N) r p‖₊ ↔
        M ≤ |(c r).density ((c r).site p.2) * P.srEven F ((c r).site p.1) ((c r).site p.2)| := by
      rw [Real.toNNReal_le_iff_le_coe,coe_nnNorm,Real.norm_eq_abs]
      rfl
    change _ = (c r).density _ * (β _ _ * P.srEven F _ _)
    by_cases hp : M ≤ |(c r).density ((c r).site p.2) * P.srEven F ((c r).site p.1) ((c r).site p.2)|
    · rw [indicator_of_mem (hiff.mpr hp)]
      simp only [β,ite_eq_left hp,one_mul]
      rfl
    · rw [indicator_of_notMem (mt hiff.mp hp)]
      simp only [β,ite_eq_right hp,zero_mul,mul_zero]
  rw [hind,eLpNorm_one_eq_lintegral_eNorm (((c r).integrand_int _).aestronglyMeasurable),
    ← ofReal_integral_norm_eq_lintegral_eNorm ((c r).integrand_int _)]
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ((P.sr_pair hℓ hT _ _ _ _).trans ?_)
  have hw (x) : 0 ≤ G.mesh.w x := (G.ok.pos x).le
  let W := ∑ x, ∑ y, G.mesh.w x * G.mesh.w y * β x y
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hw x) (hw y)) (hβ0 x y)
  have hW : W * M ≤ 25^3*B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb r).2 (by norm_num))
    unfold W
    rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have hww := mul_nonneg (hw x) (hw y)
    have hk : β x y * M ≤ 25^3*|P.srEven F x y| := by
      unfold β
      split_ifs with hh
      · rw [one_mul]
        refine hh.trans ?_
        rw [abs_mul,abs_of_nonneg (hd y).1]
        exact mul_le_mul_of_nonneg_right (hd y).2 (abs_nonneg _)
      · rw [zero_mul]
        positivity
    calc
      _ = G.mesh.w x * G.mesh.w y * (β x y * M) := by ring
      _ ≤ G.mesh.w x * G.mesh.w y * (25^3*|P.srEven F x y|) := mul_le_mul_of_nonneg_left hk hww
      _ = _ := by ring
  have hs := h (n r) (m r) (N r) (hn r) (hN2 r) β hβ0 hβ1
  have hsum : ∑ x, ∑ y, G.mesh.w x * G.mesh.w y * |β x y * P.srEven F x y| =
      ∑ x, ∑ y, G.mesh.w x * G.mesh.w y * β x y * |P.srEven F x y| :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [abs_mul,abs_of_nonneg (hβ0 x y)]
      ring
  change 25^3 * ∑ x, ∑ y, G.mesh.w x * G.mesh.w y * |β x y * P.srEven F x y| ≤ _
  rw [hsum]
  have hΛW : Λ*W ≤ (e:ℝ)/(2*25^3) := by
    have h1 : 25^3*B*(2*25^3)*(Λ+1)/e ≤ M := le_add_of_nonneg_right zero_le_one
    have h2 : W*(25^3*B*(2*25^3)*(Λ+1)/e) ≤ 25^3*B := (mul_le_mul_of_nonneg_left h1 hW0).trans hW
    rcases hB.eq_or_lt with h0 | h0
    · rw [← h0,mul_zero] at hW
      have hz : W = 0 := le_antisymm (nonpos_of_mul_nonpos_left hW hM) hW0
      rw [hz,mul_zero]
      positivity
    · have h3 : W*((2*25^3)*(Λ+1)/e) ≤ 1 := by
        have h4 : (25^3*B)*(W*((2*25^3)*(Λ+1)/e)) ≤ (25^3*B)*1 := by
          calc
            _ = W*(25^3*B*(2*25^3)*(Λ+1)/e) := by ring
            _ ≤ _ := h2.trans_eq (mul_one _).symm
        exact le_of_mul_le_mul_left h4 (by positivity)
      rw [le_div_iff₀ (by positivity)]
      have h5 : W*((2*25^3)*(Λ+1)) ≤ e := by
        have h6 := mul_le_mul_of_nonneg_right h3 he1.le
        rw [one_mul] at h6
        refine le_trans (le_of_eq ?_) h6
        field_simp
      nlinarith
  calc
    _ ≤ 25^3*(Λ*W + (e:ℝ)/(2*25^3)) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ 25^3*((e:ℝ)/(2*25^3) + (e:ℝ)/(2*25^3)) := by gcongr
    _ = e := by
      field_simp
      ring

end Sequence
end Ordered.Charts.Physical
end
