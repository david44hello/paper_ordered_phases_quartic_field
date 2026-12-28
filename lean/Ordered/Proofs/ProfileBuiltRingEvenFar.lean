-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingEvenDefs
public import Ordered.Proofs.ProfileBuiltRingEvenMode
public import Ordered.Proofs.LatitudeGeoRingMesh

/-! The far images against their value on the diagonal. In the spatial modes the far images are explicit. The time average of a row of the resolvent is the spatial resolvent, and this bounds the spatial increment. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Charts.Physical
open Profile.Built Thermal RingModes Longitude

variable (P : Physical)

section Modes
variable {n m N : ℕ} [NeZero m] [NeZero N] (hn : 2 ≤ n)

theorem even_raw (x y : RingSites n m N) (l j : ℤ) :
    ((raw x y (l+j):ℤ):ℝ) * (P.period/N) = (raw x y l:ℤ) * (P.period/N) + j*P.period := by
  have h := P.step_total N
  unfold raw
  push_cast
  linear_combination (j:ℝ) * h

theorem even_far_mode (x y : RingSites n m N) (l : ℤ) (hl : 2 * |raw x y l| ≤ N) :
    P.evenFar x y l = spectral P.radius_pos hn
      (fun w => evenMode (P.period/N) P.period w ((raw x y l:ℤ) * (P.period/N))) x.2 y.2 := by
  have he := P.step_pos N
  have ht : |((raw x y l:ℤ):ℝ) * (P.period/N)| ≤ P.period := by
    rw [abs_mul,abs_of_pos he,← Int.cast_abs]
    have h1 : ((|raw x y l|:ℤ):ℝ) ≤ N := by
      have := abs_nonneg (raw x y l)
      exact_mod_cast (by omega : |raw x y l| ≤ N)
    exact (mul_le_mul_of_nonneg_right h1 he.le).trans_eq (P.step_total N)
  have h : HasSum (fun j : ℤ => if j = 0 then 0 else P.ringImage n m N (l+j) x y)
      (spectral P.radius_pos hn (fun w => evenMode (P.period/N) P.period w
        ((raw x y l:ℤ) * (P.period/N))) x.2 y.2) := by
    unfold spectral
    have h1 := hasSum_sum (s := Finset.univ) fun (α : Index n m) _ =>
      ((evenMode_sum he P.period_pos (frequency_pos P.radius_pos hn α) ht).mul_right
        (vector P.radius_pos hn α x.2)).mul_right (vector P.radius_pos hn α y.2)
    refine h1.congr_fun fun j => ?_
    have : NeZero n := ⟨by omega⟩
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj,ite_false]
      rw [P.ringImage_spectral hn]
      unfold spectral
      simp only [P.even_raw]
  unfold evenFar
  rw [← h.tsum_eq,← (Equiv.addLeft l).tsum_eq]
  refine tsum_congr fun j => ?_
  simp only [Equiv.coe_addLeft,add_eq_left]

/-- Squares of combinations of modes. -/
theorem even_parseval (c : Index n m → ℝ) :
    ∑ r, (Latitude.sphere P.R n m).w r * (∑ α, c α * vector P.radius_pos hn α r)^2 = ∑ α, c α^2 := by
  have h (r) : (Latitude.sphere P.R n m).w r * (∑ α, c α * vector P.radius_pos hn α r)^2 =
      ∑ α, ∑ β, c α * c β * ((Latitude.sphere P.R n m).w r * vector P.radius_pos hn α r *
        vector P.radius_pos hn β r) := by
    rw [sq,Finset.sum_mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have h2 (β) : ∑ r, (Latitude.sphere P.R n m).w r * vector P.radius_pos hn α r *
      vector P.radius_pos hn β r = if α = β then 1 else 0 := orthogonal P.radius_pos hn α β
  simp only [h2]
  simp [sq]

/-- The spatial increment of the modes is controlled by the distance of two rows. -/
theorem even_space (x y : RingSites n m N) :
    ∑ α : Index n m, (1/(frequency P.radius_pos hn α)^2 *
      (vector P.radius_pos hn α x.2 - vector P.radius_pos hn α y.2))^2 ≤ P.period * P.evenGap x y^2 := by
  have : NeZero n := ⟨by omega⟩
  have he := P.step_pos N
  let G := Latitude.sphere P.R n m
  let H := P.ring_valid n m N
  have hG := (Latitude.sphere_valid P.radius_pos n m).pos
  have hgap : P.evenGap x y^2 = ∑ r, G.w r * ∑ s : ZMod N, P.period/N*(H.C x (s,r) - H.C y (s,r))^2 := by
    unfold evenGap
    rw [sq_sqrt (Finset.sum_nonneg fun l _ => mul_nonneg (H.pos l).le (sq_nonneg _)),
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    change P.period/N * G.w r * _ = _
    ring
  rw [← P.even_parseval hn,hgap,Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hr : ∑ α, 1/(frequency P.radius_pos hn α)^2 *
      (vector P.radius_pos hn α x.2 - vector P.radius_pos hn α y.2) * vector P.radius_pos hn α r =
      ∑ s : ZMod N, P.period/N*(H.C x (s,r) - H.C y (s,r)) := by
    have h1 := P.ring_average hn m N x.1 x.2 r
    have h2 := P.ring_average hn m N y.1 y.2 r
    simp only [mul_sub,Finset.sum_sub_distrib]
    refine Eq.trans ?_ (congrArg₂ (· - ·) h1 h2).symm
    unfold spectral
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [hr]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := (Finset.univ : Finset (ZMod N)))
    (r := fun s => P.period/N*(H.C x (s,r) - H.C y (s,r))) (f := fun _ => P.period/N)
    (g := fun s => P.period/N*(H.C x (s,r) - H.C y (s,r))^2) (fun _ _ => he.le)
    (fun _ _ => mul_nonneg he.le (sq_nonneg _)) (fun _ _ => le_of_eq (by ring))
  have ht : ∑ _s : ZMod N, P.period/N = P.period := by
    rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    exact P.step_total N
  rw [ht] at hcs
  calc
    _ ≤ G.w r * (P.period * ∑ s : ZMod N, P.period/N*(H.C x (s,r) - H.C y (s,r))^2) :=
      mul_le_mul_of_nonneg_left hcs (hG r).le
    _ = _ := by ring

end Modes

/-- The far images at half a period on the spatial diagonal. -/
theorem even_half : ∃ B : ℝ, 0 ≤ B ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N] (hn : 2 ≤ n), 2 ≤ N →
    ∀ p : Latitude.Sites n m, ∃ k : ℤ, |k| = ((N/2:ℕ):ℤ) ∧
      spectral P.radius_pos hn (fun w => evenMode (P.period/N) P.period w (k*(P.period/N))) p p ≤ B ∧
      spectral P.radius_pos hn (fun w => evenMode (P.period/N) P.period w 0) p p ≤ B := by
  obtain ⟨B,hB⟩ := P.image_bound
  refine ⟨|B|,abs_nonneg _,fun n m N _ _ hn hN p => ?_⟩
  let x : RingSites n m N := (0,p)
  let y : RingSites n m N := (((N/2:ℕ):ZMod N),p)
  obtain ⟨l,hl1,hl2,-,hl⟩ := hB n m N hn hN x y
  have hv : raw x y l = ((N/2:ℕ):ℤ) + l*N := by
    unfold raw
    have h1 : ((((N/2:ℕ):ZMod N)).val) = N/2 := ZMod.val_cast_of_lt (by omega)
    simp only [x,y,ZMod.val_zero,h1]
    simp
  refine ⟨raw x y l,?_,?_,?_⟩
  · rw [hv] at hl2 ⊢
    have h1 := abs_le.mp hl1
    obtain ⟨a,b⟩ := h1
    interval_cases l
    · rw [abs_of_nonpos (by push_cast; omega)] at hl2 ⊢
      push_cast at hl2 ⊢
      omega
    · rw [zero_mul,add_zero,Nat.abs_cast]
    · rw [abs_of_nonneg (by push_cast; omega)] at hl2 ⊢
      push_cast at hl2 ⊢
      omega
  · rw [← P.even_far_mode hn x y l hl2]
    exact hl.trans (le_abs_self B)
  · obtain ⟨l',-,-,h0,h1⟩ := hB n m N hn hN x x
    rw [h0 rfl] at h1
    have h2 := P.even_far_mode hn x x 0 (by simp [raw])
    have h3 : ((raw x x 0:ℤ):ℝ) * (P.period/N) = 0 := by simp [raw]
    rw [h3] at h2
    rw [← h2]
    exact h1.trans (le_abs_self B)

/-- The far images are Lipschitz in time and in the distance of the rows. -/
theorem even_far : ∃ c : ℝ, 0 ≤ c ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    ∀ (x y : RingSites n m N) (l : ℤ), 2 * |raw x y l| ≤ N →
      |P.evenFar x y l - P.evenFar x x 0| ≤ c * (P.evenGap x y + P.evenTime x y l) := by
  obtain ⟨B,hB,hb⟩ := P.even_half
  have hT := P.period_pos
  have hT1 := P.period_lower
  let c₁ := 8/P.period*B
  let c₂ := √(512*B)*√P.period
  have h1 : 0 ≤ c₁ := by unfold c₁; positivity
  have h2 : 0 ≤ c₂ := by unfold c₂; positivity
  refine ⟨c₁+c₂,add_nonneg h1 h2,?_⟩
  intro n m N _ _ hn hN x y l hl
  have : NeZero n := ⟨by omega⟩
  have he := P.step_pos N
  have hNe := P.step_total N
  let e := P.period/N
  let v := fun (α : Index n m) => vector P.radius_pos hn α
  let w := fun (α : Index n m) => frequency P.radius_pos hn α
  let g := fun α t => evenMode e P.period (w α) t
  let t := ((raw x y l:ℤ):ℝ)*e
  have hw (α) : 0 < w α := frequency_pos P.radius_pos hn α
  have hg (α t) : 0 ≤ g α t := evenMode_nonneg he hT (hw α) t
  obtain ⟨k,hk,hk1,hk2⟩ := hb n m N hn hN x.2
  obtain ⟨k',hk',hk1',-⟩ := hb n m N hn hN y.2
  have e1 : P.evenFar x y l = ∑ α, g α t * v α x.2 * v α y.2 := P.even_far_mode hn x y l hl
  have e2 : P.evenFar x x 0 = ∑ α, g α 0 * v α x.2 * v α x.2 := by
    have h := P.even_far_mode hn x x 0 (by simp [raw])
    have h3 : ((raw x x 0:ℤ):ℝ) * (P.period/N) = 0 := by simp [raw]
    rw [h3] at h
    exact h
  have hd : P.evenFar x y l - P.evenFar x x 0 = (∑ α, (g α t - g α 0) * v α x.2 * v α y.2) +
      ∑ α, (w α^2 * g α 0 * v α x.2) * (1/w α^2 * (v α y.2 - v α x.2)) := by
    rw [e1,e2,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    have := (hw α).ne'
    field_simp
    ring
  have hstep (α) (j : ℤ) (hj : |j| = ((N/2:ℕ):ℤ)) : |g α t - g α 0| ≤ 8/P.period*|t| * g α (j*e) := by
    have h := evenMode_step (e := e) (N := N) he hN (hw α) hl hj
    rw [hNe] at h
    exact h
  have p1 : |∑ α, (g α t - g α 0) * v α x.2 * v α y.2| ≤ c₁*|t| := by
    calc
      _ ≤ ∑ α, (8/P.period*|t|)*((g α (k*e)*v α x.2*v α x.2 + g α (k'*e)*v α y.2*v α y.2)/2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        have a1 := mul_le_mul_of_nonneg_right (hstep α k hk) (sq_nonneg (v α x.2))
        have a2 := mul_le_mul_of_nonneg_right (hstep α k' hk') (sq_nonneg (v α y.2))
        have a3 : |v α x.2| * |v α y.2| ≤ (v α x.2^2+v α y.2^2)/2 := by
          nlinarith [sq_nonneg (|v α x.2|-|v α y.2|),sq_abs (v α x.2),sq_abs (v α y.2)]
        have a4 := mul_le_mul_of_nonneg_left a3 (abs_nonneg (g α t - g α 0))
        rw [abs_mul,abs_mul]
        linarith
      _ = 8/P.period*|t| * (((∑ α, g α (k*e)*v α x.2*v α x.2) + ∑ α, g α (k'*e)*v α y.2*v α y.2)/2) := by
        rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib]
      _ ≤ 8/P.period*|t| * ((B+B)/2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have b1 : ∑ α, g α (k*e)*v α x.2*v α x.2 ≤ B := hk1
        have b2 : ∑ α, g α (k'*e)*v α y.2*v α y.2 ≤ B := hk1'
        linarith
      _ = _ := by unfold c₁; ring
  have p2 : |∑ α, (w α^2 * g α 0 * v α x.2) * (1/w α^2 * (v α y.2 - v α x.2))| ≤
      c₂*P.evenGap x y := by
    have hgap : 0 ≤ P.evenGap x y := sqrt_nonneg _
    have b1 : ∑ α, (w α^2 * g α 0 * v α x.2)^2 ≤ 512*B := by
      calc
        _ ≤ ∑ α, 512*(g α 0*v α x.2*v α x.2) := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h := evenMode_zero (e := e) (N := N) (w := w α) he hN (P.freq_ge hn m α)
            (by rw [hNe]; exact hT1)
          rw [hNe] at h
          have h' := mul_le_mul_of_nonneg_right h (mul_nonneg (hg α 0) (sq_nonneg (v α x.2)))
          change w α^4*g α 0*(g α 0*v α x.2^2) ≤ _ at h'
          linarith
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hk2 (by norm_num)
    have b2 : ∑ α, (1/w α^2 * (v α y.2 - v α x.2))^2 ≤ P.period*P.evenGap x y^2 := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun α _ => ?_)) (P.even_space hn x y)
      change _ = (1/w α^2*(v α x.2 - v α y.2))^2
      ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun α => w α^2 * g α 0 * v α x.2) (fun α => 1/w α^2 * (v α y.2 - v α x.2))
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg h2 hgap)
    refine hcs.trans ((mul_le_mul b1 b2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
    unfold c₂
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hT.le]
    ring
  have hE : P.evenTime x y l = |t| := rfl
  have hgap : 0 ≤ P.evenGap x y := sqrt_nonneg _
  rw [hd,hE]
  refine (abs_add_le _ _).trans ((add_le_add p1 p2).trans ?_)
  nlinarith [mul_nonneg h1 hgap,mul_nonneg h2 (abs_nonneg t)]

end Ordered.Charts.Physical
end
