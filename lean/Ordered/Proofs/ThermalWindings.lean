-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalImages
public import Mathlib.Topology.Separation.CompletelyRegular
public import Ordered.Proofs.Thermal.PairBootstrap

/-! Split the weighted line correction over the physical period and
the windings. Either of the two nearest lifts gives the same sum. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Ordered.Thermal.Varying

open Ordered.FiniteParts

variable {I : Type} [Fintype I] {H : ProductHeatData I} {N : ℕ} {B : ℝ}

namespace Winding

def offset (t s : Fin N) : ℤ :=
  if 2*s.val > 2*t.val + N then -1
  else if 2*t.val > 2*s.val + N then 1 else 0

def delta (t s : Fin N) : ℤ := (s.val:ℤ) - t.val + offset t s * N

theorem nearest (t s : Fin N) : 2 * |delta t s| ≤ (N:ℤ) := by
  have ht := t.isLt
  have hs := s.isLt
  unfold delta offset
  split_ifs <;> rw [abs_eq_max_neg] <;> omega

@[simp] theorem self (t : Fin N) : delta t t = 0 := by
  simp [delta,offset]

def all [NeZero N] (t : Fin N) : Fin N × ℤ ≃ ℤ :=
  (Equiv.prodComm (Fin N) ℤ).trans ((Int.divModEquiv N).symm.trans
    (Equiv.subRight (t.val:ℤ)))

theorem sum [NeZero N] (f : ℤ → ℝ) (hf : Summable f) (t : Fin N) :
    ∑' n, f n = ∑ s : Fin N, ∑' j : ℤ, f (delta t s + j*N) := by
  have h : Summable (fun q => f (all t q)) := (all t).summable_iff.mpr hf
  rw [← (all t).tsum_eq f,h.tsum_prod,tsum_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← (Equiv.addLeft (offset t s)).tsum_eq (fun j => f (all t (s,j)))]
  apply tsum_congr
  intro j
  congr 1
  change (offset t s+j)*N + (s.val:ℤ) - t.val = _
  unfold delta
  ring

theorem value {ε : ℝ} {k : ℝ → ℝ} (hk : Function.Periodic k (N*ε))
    (t s : Fin N) (j : ℤ) :
    k ((((t.val:ℤ)+(delta t s+j*N):ℤ):ℝ)*ε) = k (s.val*ε) := by
  rw [show (((t.val:ℤ)+(delta t s+j*N):ℤ):ℝ)*ε =
    (s.val:ℝ)*ε + (offset t s+j) • ((N:ℝ)*ε) by
      unfold delta; rw [zsmul_eq_mul]; push_cast; ring]
  exact hk.zsmul _ _

def image (H : ProductHeatData I) (x y : Fin N × I) (j : ℤ) :=
  H.lineGreen 1 x.2 y.2 (delta x.1 y.1 + j*N)

theorem image_nn (H : ProductHeatData I) (x y : Fin N × I) (j : ℤ) :
    0 ≤ image H x y j := Fold.line_nonneg H _ _ _

theorem cube (W : Fold H N B) (hP : 1 ≤ (N:ℝ)*H.ε) (x y : Fin N × I)
    (hs : Summable (image H x y)) :
    |(∑' i, image H x y i)^3 - (∑' i, image H x y i ^ 3)| ≤
      3 * Fold.allowance B H.C_sp * (∑' i, image H x y i)^2 := by
  have hnn := image_nn H x y
  obtain ⟨h₃,_,h⟩ := cube_tsum_sub_tsum_cube_le 0 hnn hs
  have hsum : (∑' i, image H x y i ^ 3) ≤ (∑' i, image H x y i)^3 := by
    let S := ∑' i, image H x y i
    have h₀ : 0 ≤ S := tsum_nonneg hnn
    calc
      _ ≤ ∑' i, image H x y i * S ^ 2 := by
        apply h₃.tsum_le_tsum _ (hs.mul_right _)
        intro i
        have hi : image H x y i ≤ S := hs.le_tsum i (fun j _ => hnn j)
        rw [show image H x y i ^ 3 = image H x y i * image H x y i ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hnn i) hi 2) (hnn i)
      _ = _ := by rw [tsum_mul_right]; unfold S; ring
  rw [abs_of_nonneg (sub_nonneg.mpr hsum)]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (W.omitted hP x.2 y.2 (nearest x.1 y.1)) (by norm_num)) (sq_nonneg _))

theorem weighted [NeZero N] (H : ProductHeatData I) {K : ℝ} {k : ℝ → ℝ}
    (hlo : ∀ t, 0 ≤ k t) (hhi : ∀ t, k t ≤ K) (hk : Function.Periodic k (N*H.ε))
    (x : Fin N × I) (hs : ∀ y, Summable (image H x y)) :
    H.ε * (∑' n : ℤ, H.cubicRow 1 x.2 n * k ((((x.1.val:ℤ) + n : ℤ):ℝ)*H.ε)) =
      ∑ y : Fin N × I, (H.ε * H.w y.2) * k (y.1.val*H.ε) *
        ∑' j : ℤ, image H x y j ^ 3 := by
  let f (n : ℤ) := H.cubicRow 1 x.2 n * k ((((x.1.val:ℤ) + n : ℤ):ℝ)*H.ε)
  have hf : Summable f := by
    refine Summable.of_norm_bounded ((H.cubicRow_moments_le le_rfl x.2).1.mul_right K)
      fun n => ?_
    have hn := (H.cubicRow_nonneg_and_even zero_lt_one x.2 n).1
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn,abs_of_nonneg (hlo _)]
    exact mul_le_mul_of_nonneg_left (hhi _) hn
  rw [sum f hf x.1,Finset.mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hj (y : I) (_ : y ∈ Finset.univ) :
      Summable (fun j : ℤ => H.w y * image H x (s,y) j ^ 3 * k (s.val*H.ε)) :=
    (((cube_tsum_sub_tsum_cube_le 0 (image_nn H x (s,y)) (hs (s,y))).1.mul_left
      (H.w y)).mul_right _)
  have he (j : ℤ) : f (delta x.1 s + j*N) =
      ∑ y, H.w y * image H x (s,y) j ^ 3 * k (s.val*H.ε) := by
    unfold f ProductHeatData.cubicRow
    rw [value hk,Finset.sum_mul]
    rfl
  simp_rw [he]
  rw [Summable.tsum_finsetSum hj,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tsum_mul_right,tsum_mul_left]
  ring

variable [DecidableEq I]
    {p : ℝ → (Fin N × I) → (Fin N × I) → ℝ}
    {L : (Fin N × I) → (Fin N × I) → ℝ} {A : ℝ} {w : Fin N × I → ℝ}

/-- Periodization of the resolvent follows from the heat identity.
Domination is by the full positive image sum. -/
theorem green (hp : MarkovHeatSemigroup w L p A) (x y : Fin N × I)
    (hf : ∀ u > 0, HasSum (fun j : ℤ => H.pProd u x.2 y.2
      (delta x.1 y.1 + j*N)) (p u x y)) :
    HasSum (image H x y) (freeResolvent p 1 x y) := by
  let f (j : ℤ) (u : ℝ) :=
    Real.exp (-1*u) * H.pProd u x.2 y.2 (delta x.1 y.1 + j*N)
  let g (u : ℝ) := Real.exp (-1*u) * p u x y
  have hi := hp.integrableOn_exp_p zero_lt_one x y le_rfl
  have hs : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), HasSum (fun j => f j u) (g u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hf u hu).mul_left _
  refine hasSum_integral_of_dominated_convergence (F := f) (f := g) f
    (fun j => (H.integrableOn_lineGreen_integrand zero_lt_one x.2 y.2
      (delta x.1 y.1 + j*N)).aestronglyMeasurable) ?_
    (hs.mono fun _ h => h.summable) (hi.congr (hs.mono fun _ h => h.tsum_eq.symm)) hs
  intro j
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have ht : 0 ≤ f j u := mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (H.hpTime_nn _ hu _) (H.hpSpace_nn _ hu _ _))
  exact le_of_eq (Real.norm_of_nonneg ht)

theorem diagonal (W : Fold H N B) (hP : 1 ≤ (N:ℝ)*H.ε) (x : Fin N × I)
    (hs : HasSum (image H x x) (freeResolvent p 1 x x)) :
    |freeResolvent p 1 x x - H.lineGreen 1 x.2 x.2 0| ≤ Fold.allowance B H.C_sp := by
  let g (i : ℤ) := if i = 0 then 0 else image H x x i
  have hnn (i : ℤ) : 0 ≤ g i := by
    unfold g
    split
    · exact le_rfl
    · exact image_nn _ _ _ _
  have hh : HasSum g (freeResolvent p 1 x x - image H x x 0) := by
    apply (hs.sub (hasSum_ite_eq (0:ℤ) (image H x x 0))).congr_fun
    intro i
    by_cases hi : i = 0 <;> simp [hi,g]
  have h0 : image H x x 0 = H.lineGreen 1 x.2 x.2 0 := by simp [image]
  rw [← h0,← hh.tsum_eq,abs_of_nonneg (tsum_nonneg hnn)]
  exact W.omitted hP x.2 x.2 (nearest x.1 x.1)

end Winding
end Ordered.Thermal.Varying
end
