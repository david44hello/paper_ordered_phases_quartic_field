-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingEvenDefs
public import Ordered.Proofs.LatitudeHeatDrift
public import Ordered.Proofs.LatitudeHeatClock

/-! The increments of the rows in the two metrics, and of the difference of the resolvent and the transformed kernel. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Charts.Physical
open Profile.Built Thermal

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem evenGap_pair {I : Type} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (a b : I → ℝ) :
    |∑ i, w i * (a i * b i)| ≤ √(∑ i, w i * a i^2) * √(∑ i, w i * b i^2) := by
  have ha : 0 ≤ ∑ i, w i * a i^2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hb : 0 ≤ ∑ i, w i * b i^2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt ha,sq_sqrt hb]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))

/-- The difference of two rows against a column of the potential times the transformed kernel. -/
theorem evenGap_move : ∃ B : ℝ, 0 ≤ B ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    let F := P.smoothFactor ℓ hℓ hT
    let G := P.ringModel F n m N
    ∀ x y z, |∑ r, G.mesh.w r * ((G.C x r - G.C y r) * ((G.V r - 1) * G.KT r z))| ≤
      B * P.srGap F x y := by
  obtain ⟨Q,hQ0,hQ⟩ := P.potential_bound hℓ hT
  obtain ⟨A,hA,hrow⟩ := P.square_rows hℓ hT
  refine ⟨(Q+1)*√A,by positivity,?_⟩
  intro n m N _ _ hn hN F G x y z
  have hw (r) : 0 ≤ G.mesh.w r := (G.ok.pos r).le
  have h := evenGap_pair hw (fun r => G.C x r - G.C y r) (fun r => (G.V r - 1) * G.KT r z)
  have h1 : √(∑ r, G.mesh.w r * ((G.V r - 1) * G.KT r z)^2) ≤ (Q+1)*√A := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hA]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrow n m N hn hN z).2 (sq_nonneg (Q+1)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hv : |G.V r - 1| ≤ Q+1 := (abs_sub _ _).trans (by simpa using hQ n m N r)
    have h4 := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at h4
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (hw r) (sq_nonneg (G.KT r z)))
    calc
      _ = (G.V r - 1)^2 * (G.mesh.w r * G.KT r z^2) := by ring
      _ ≤ _ := h5
  refine h.trans ((mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _)).trans_eq ?_)
  rw [mul_comm]
  rfl

theorem evenGap_volume {n m N : ℕ} [NeZero m] [NeZero N] (hn : 2 ≤ n) :
    ∑ r, (P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).mesh.w r ≤
      25^3 * (P.period * (4*π*P.R^2)) := by
  rw [← P.ring_volume (n := n) (m := m) (N := N) (by omega : 0 < n),Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hf := P.smooth_bounds hℓ hT (P.instant r.1)
  have hw := (P.ring_valid n m N).pos r
  change (P.smoothFactor ℓ hℓ hT).f (P.instant r.1)^3 * (P.ring n m N).w r ≤ _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [hf.1]) hf.2 3) hw.le

theorem evenGap_time {n m N : ℕ} [NeZero m] [NeZero N] (x y : RingSites n m N) (l : ℤ) :
    CircleHeat.distance (P.dt N) x.1 y.1 ≤ P.evenTime x y l := by
  have h := CircleHeat.lift_sq (P.dt N) x.1 y.1 (raw x y l) (by
    unfold raw
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_self,mul_zero,add_zero])
  refine le_of_sq_le_sq (h.trans_eq ?_) (abs_nonneg _)
  unfold evenTime dt
  rw [sq_abs]
  ring

/-- The rows before and after the change of metric. -/
theorem even_gap : ∃ c : ℝ, 0 ≤ c ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    let F := P.smoothFactor ℓ hℓ hT
    ∀ (x y : RingSites n m N) (l : ℤ), 2 * |raw x y l| ≤ N →
      P.evenGap x y ≤ c * (P.srGap F x y + P.evenTime x y l) := by
  obtain ⟨B,hB,hmove⟩ := P.evenGap_move hℓ hT
  obtain ⟨A,hA,hrow⟩ := P.square_rows hℓ hT
  obtain ⟨Λ,hΛ,hl⟩ := (P.smoothFactor ℓ hℓ hT).uniform_lipschitz
  let W := 25^3 * (P.period * (4*π*P.R^2))
  have hW : 0 ≤ W := by have := P.period_pos; unfold W; positivity
  let c₀ := 1250*(2+2*B^2*W) + 50*Λ^2*A
  have hc₀ : 0 ≤ c₀ := by unfold c₀; positivity
  refine ⟨√c₀,sqrt_nonneg _,?_⟩
  intro n m N _ _ hn hN F x y l _
  let G := P.ringModel F n m N
  let u (r : RingSites n m N) := F.u (P.instant r.1)
  let τ := P.evenTime x y l
  let g := P.srGap F x y
  have hτ : 0 ≤ τ := abs_nonneg _
  have hg : 0 ≤ g := sqrt_nonneg _
  have hw (r) : 0 ≤ G.mesh.w r := (G.ok.pos r).le
  have hg2 : ∑ r, G.mesh.w r * (G.C x r - G.C y r)^2 = g^2 :=
    (sq_sqrt (Finset.sum_nonneg fun r _ => mul_nonneg (hw r) (sq_nonneg _))).symm
  have hu (r) : 1 ≤ u r ∧ u r ≤ 5 := P.root_bounds hℓ hT _
  have hδ : (u x - u y)^2 ≤ Λ^2*τ^2 := by
    have h := (hl N x.1 y.1).trans (mul_le_mul_of_nonneg_left (P.evenGap_time x y l) hΛ)
    rw [← mul_pow,← sq_abs (u x - u y),abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hK (r) : (G.KT x r - G.KT y r)^2 ≤ 2*(G.C x r - G.C y r)^2 + 2*(B*g)^2 := by
    have e1 : G.C x r - G.KT x r = ∑ s, G.mesh.w s * G.C x s * ((G.V s - 1) * G.KT s r) :=
      G.valid.resolvent_identity G.pos x r
    have e2 : G.C y r - G.KT y r = ∑ s, G.mesh.w s * G.C y s * ((G.V s - 1) * G.KT s r) :=
      G.valid.resolvent_identity G.pos y r
    let e := ∑ s, G.mesh.w s * ((G.C x s - G.C y s) * ((G.V s - 1) * G.KT s r))
    have e3 : G.KT x r - G.KT y r = (G.C x r - G.C y r) - e := by
      have : e = (G.C x r - G.KT x r) - (G.C y r - G.KT y r) := by
        rw [e1,e2,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [this]; ring
    have h : |e| ≤ B*g := hmove n m N hn hN x y r
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h2
    rw [e3]
    nlinarith [sq_nonneg ((G.C x r - G.C y r) + e)]
  have hC (z r) : (P.ring_valid n m N).C z r = u z * u r * G.KT z r := by
    have h1 : 0 < u z * u r := by
      have := (hu z).1; have := (hu r).1; positivity
    have h2 : √(F.f (P.instant z.1) * F.f (P.instant r.1)) = u z * u r := by
      unfold Factor.f
      rw [← mul_pow,sqrt_sq h1.le]
    change _ = u z * u r * ((P.ring_valid n m N).C z r / √(F.f (P.instant z.1) * F.f (P.instant r.1)))
    rw [h2]
    exact (mul_div_cancel₀ _ h1.ne').symm
  have hpt (r) : (P.ring n m N).w r * ((P.ring_valid n m N).C x r - (P.ring_valid n m N).C y r)^2 ≤
      G.mesh.w r * (1250*(2*(G.C x r - G.C y r)^2 + 2*(B*g)^2) + 50*(Λ^2*τ^2)*G.KT r y^2) := by
    have hw0 := ((P.ring_valid n m N).pos r).le
    have hww : (P.ring n m N).w r ≤ G.mesh.w r := by
      change _ ≤ F.f (P.instant r.1)^3 * (P.ring n m N).w r
      exact le_mul_of_one_le_left hw0 (one_le_pow₀ (P.smooth_bounds hℓ hT _).1)
    refine mul_le_mul hww ?_ (sq_nonneg _) (hw r)
    have hr2 : u r^2 ≤ 25 := by nlinarith [(hu r).1,(hu r).2]
    have hx2 : u x^2 ≤ 25 := by nlinarith [(hu x).1,(hu x).2]
    let d := G.KT x r - G.KT y r
    let k := G.KT y r
    have hs : G.KT r y = k := G.KT_symm y r
    calc
      _ = u r^2 * (u x*d + (u x - u y)*k)^2 := by rw [hC,hC]; ring
      _ ≤ 25 * (2*(u x^2*d^2) + 2*((u x - u y)^2*k^2)) := by
        refine mul_le_mul hr2 ?_ (sq_nonneg _) (by norm_num)
        nlinarith [sq_nonneg (u x*d - (u x - u y)*k)]
      _ ≤ 25 * (2*(25*(2*(G.C x r - G.C y r)^2 + 2*(B*g)^2)) + 2*(Λ^2*τ^2*k^2)) := by
        have h1 := mul_le_mul hx2 (hK r) (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 25)
        have h2 := mul_le_mul_of_nonneg_right hδ (sq_nonneg k)
        change u x^2*d^2 ≤ _ at h1
        linarith
      _ = _ := by rw [hs]; ring
  unfold evenGap
  rw [← sqrt_sq (add_nonneg hg hτ),← sqrt_mul hc₀]
  refine sqrt_le_sqrt ?_
  refine (Finset.sum_le_sum fun r _ => hpt r).trans ?_
  have hsum : ∑ r, G.mesh.w r * (1250*(2*(G.C x r - G.C y r)^2 + 2*(B*g)^2) +
      50*(Λ^2*τ^2)*G.KT r y^2) = 2500*g^2 + 2500*(B*g)^2*(∑ r, G.mesh.w r) +
        50*(Λ^2*τ^2)*(∑ r, G.mesh.w r * G.KT r y^2) := by
    rw [← hg2]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hsum]
  have h1 := mul_le_mul_of_nonneg_left (P.evenGap_volume hℓ hT (n := n) (m := m) (N := N) hn)
    (show 0 ≤ 2500*(B*g)^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (hrow n m N hn hN y).2
    (show 0 ≤ 50*(Λ^2*τ^2) by positivity)
  have h3 : g^2 ≤ (g+τ)^2 := by nlinarith [mul_nonneg hg hτ]
  have h4 : τ^2 ≤ (g+τ)^2 := by nlinarith [mul_nonneg hg hτ]
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1250*(2+2*B^2*W) by positivity)
  have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 50*Λ^2*A by positivity)
  calc
    _ ≤ 2500*g^2 + 2500*(B*g)^2*W + 50*(Λ^2*τ^2)*A := add_le_add (add_le_add_right h1 _) h2
    _ = 1250*(2+2*B^2*W)*g^2 + 50*Λ^2*A*τ^2 := by ring
    _ ≤ 1250*(2+2*B^2*W)*(g+τ)^2 + 50*Λ^2*A*(g+τ)^2 := add_le_add h5 h6
    _ = c₀*(g+τ)^2 := by unfold c₀; ring

/-- The difference D = C-KT is bounded and continuous in the distance of the rows. -/
theorem even_regular : ∃ c : ℝ, 0 ≤ c ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    let F := P.smoothFactor ℓ hℓ hT
    let G := P.ringModel F n m N
    ∀ x y, |G.C x y - G.KT x y| ≤ c ∧ P.srGap F x y ≤ c ∧
      |(G.C x y - G.KT x y) - (G.C x x - G.KT x x)| ≤ c * P.srGap F x y := by
  obtain ⟨B,hB,hmove⟩ := P.evenGap_move hℓ hT
  obtain ⟨A,hA,hrow⟩ := P.square_rows hℓ hT
  obtain ⟨D,hD⟩ := P.ring_difference hℓ hT
  have hD0 := abs_nonneg D
  refine ⟨|D| + √(4*A) + B,by positivity,?_⟩
  intro n m N _ _ hn hN F G x y
  have hw (r) : 0 ≤ G.mesh.w r := (G.ok.pos r).le
  have hs := sqrt_nonneg (4*A)
  have hg : 0 ≤ P.srGap F x y := sqrt_nonneg _
  refine ⟨((hD n m N hn hN x y).trans (le_abs_self D)).trans (by linarith),?_,?_⟩
  · refine le_trans (sqrt_le_sqrt ?_) (by linarith : √(4*A) ≤ _)
    calc
      _ ≤ ∑ r, (2*(G.mesh.w r * G.C x r^2) + 2*(G.mesh.w r * G.C y r^2)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        nlinarith [mul_nonneg (hw r) (sq_nonneg (G.C x r + G.C y r))]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        linarith [(hrow n m N hn hN x).1,(hrow n m N hn hN y).1]
  · have e1 : G.C y x - G.KT y x = ∑ s, G.mesh.w s * G.C y s * ((G.V s - 1) * G.KT s x) :=
      G.valid.resolvent_identity G.pos y x
    have e2 : G.C x x - G.KT x x = ∑ s, G.mesh.w s * G.C x s * ((G.V s - 1) * G.KT s x) :=
      G.valid.resolvent_identity G.pos x x
    have hCs : G.C x y = G.C y x := G.ok.C_symm y x
    have hKs : G.KT x y = G.KT y x := G.KT_symm y x
    have e3 : (G.C x y - G.KT x y) - (G.C x x - G.KT x x) =
        -∑ s, G.mesh.w s * ((G.C x s - G.C y s) * ((G.V s - 1) * G.KT s x)) := by
      rw [hCs,hKs,e1,e2,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e3,abs_neg]
    exact (hmove n m N hn hN x y x).trans (mul_le_mul_of_nonneg_right (by linarith) hg)

end Ordered.Charts.Physical
end
