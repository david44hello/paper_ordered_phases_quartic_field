-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchLaw
public import Ordered.Proofs.ProfileBuiltScalarValues

/-! The four line rows of a ring grid are sums over the sites of the grid and over the images. So the scalar shift of the ring law is a sum of local terms on the product mesh. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal
namespace Ordered.Charts.Physical

variable (P : Physical) (F : Factor P)

section Defs
variable {n m N : ℕ} [NeZero m] [NeZero N]

/-- The diagonal difference of the resolvent and the line kernel. -/
def srDiag (x : RingSites n m N) : ℝ :=
  (P.ringModel F n m N).C x x - P.ringImage n m N 0 x x / (P.ringModel F n m N).f x

/-- The fourth row of the resolvent against the line, with the diagonal correction. -/
def srFour (x y : RingSites n m N) : ℝ :=
  let G := P.ringModel F n m N
  G.C x y^4 - (∑' l, P.ringImage n m N l x y^4)/(G.f x * G.f y^3) -
    4*P.srDiag F x*((∑' l, P.ringImage n m N l x y^3)/G.f y^3)

/-- The triangle row of the line against the resolvent. -/
def srTri (x y z : RingSites n m N) : ℝ :=
  let G := P.ringModel F n m N
  (∑' l : ℤ × ℤ, P.ringImage n m N l.1 x y^2 * P.ringImage n m N (l.2-l.1) y z^2 *
    P.ringImage n m N (-l.2) z x^2)/(G.f y^3 * G.f z^3) - G.C x y^2 * G.C y z^2 * G.C z x^2

end Defs
end Ordered.Charts.Physical

namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying Charts Charts.Latitude Curvature

section Unroll
variable {N : ℕ} [NeZero N]

theorem sr_all (t s : Fin N) (l : ℤ) : Winding.all t (s,l) = (s.val:ℤ) - t.val + l*N := by
  change l*N + (s.val:ℤ) - t.val = _
  ring

theorem sr_unroll (t : Fin N) {f : ℤ → ℝ} (hf : Summable f) :
    ∑' p, f p = ∑ s : Fin N, ∑' l : ℤ, f ((s.val:ℤ) - t.val + l*N) := by
  have h : Summable (fun q => f (Winding.all t q)) := (Winding.all t).summable_iff.mpr hf
  rw [← (Winding.all t).tsum_eq f,h.tsum_prod,tsum_fintype]
  simp only [sr_all]

theorem sr_unroll_two (t : Fin N) {f : ℤ × ℤ → ℝ} (hf : Summable f) :
    ∑' p, f p = ∑ s : Fin N, ∑ u : Fin N, ∑' l : ℤ × ℤ,
      f ((s.val:ℤ) - t.val + l.1*N,(u.val:ℤ) - t.val + l.2*N) := by
  let e : (Fin N × Fin N) × (ℤ × ℤ) ≃ ℤ × ℤ :=
    (Equiv.prodProdProdComm (Fin N) (Fin N) ℤ ℤ).trans
      (Equiv.prodCongr (Winding.all t) (Winding.all t))
  have h : Summable (fun q => f (e q)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f,h.tsum_prod,tsum_fintype,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => tsum_congr fun l => ?_
  change f (Winding.all t (s,l.1),Winding.all t (u,l.2)) = _
  rw [sr_all,sr_all]

theorem sr_power {J : Type} {a : J → ℝ} (ha : ∀ i, 0 ≤ a i) (h : Summable a) (m : ℕ) :
    Summable (fun i => a i^(m+1)) := by
  refine Summable.of_nonneg_of_le (fun i => pow_nonneg (ha i) _) (fun i => ?_)
    (h.mul_left ((∑' i, a i)^m))
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i) (h.le_tsum i fun j _ => ha j) m) (ha i)

end Unroll

section Line
variable (Q : Charts.Physical) {n : ℕ} (H : Model n Q.R Q.period)
    (g : Grid Q.period Q.R) [NeZero g.N] [NeZero g.m]

theorem sr_image (y z : IndexAt n g) (l : ℤ) :
    Q.ringImage n g.m g.N l (position Q g n y) (position Q g n z) =
      H.lineKernel g ((z.1.val:ℤ) - y.1.val + l*g.N) y.2 z.2 := by
  have h := wrap_ring Q H g y z (l - Winding.offset y.1 z.1)
  rw [add_sub_cancel] at h
  rw [← h,wrap,Winding.image,H.line_eq]
  congr 1
  unfold Winding.delta
  ring

theorem sr_line_nonneg (p : ℤ) (y z : Site n g.m) : 0 ≤ H.lineKernel g p y z := by
  rw [← H.line_eq]
  exact Fold.line_nonneg _ _ _ _

theorem sr_line_summable (y z : Site n g.m) : Summable (fun p => H.lineKernel g p y z) := by
  let t : Fin g.N := ⟨0,g.hN⟩
  rw [← (Winding.all t).summable_iff]
  refine (summable_prod_of_nonneg fun q => H.sr_line_nonneg Q g _ y z).mpr ⟨fun s => ?_,?_⟩
  · have h := (H.wrap_sum g (t,y) (s,z)).summable
    refine ((Equiv.subRight (Winding.offset t s)).summable_iff.mpr h).congr fun l => ?_
    change H.wrap g (t,y) (s,z) (l - Winding.offset t s) = H.lineKernel g (Winding.all t (s,l)) y z
    rw [wrap_ring Q H g,add_sub_cancel,sr_image,sr_all]
  · exact (hasSum_fintype _).summable

theorem sr_row_four (y : IndexAt n g) :
    H.row4 g y.2 = ∑ z, H.volumeCell g z *
      ∑' l, Q.ringImage n g.m g.N l (position Q g n y) (position Q g n z)^4 := by
  have hs (z : Site n g.m) : Summable (fun p : ℤ => g.e * (H.S g).weight z * H.lineKernel g p y.2 z^4) :=
    (sr_power (fun p => H.sr_line_nonneg Q g p y.2 z) (H.sr_line_summable Q g y.2 z) 3).mul_left _
  change ∑' p : ℤ, ∑ z, g.e * (H.S g).weight z * H.lineKernel g p y.2 z^4 = _
  rw [sr_unroll y.1 (summable_sum fun z _ => hs z),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hj (z : Site n g.m) : Summable (fun l : ℤ => g.e * (H.S g).weight z *
      H.lineKernel g ((s.val:ℤ) - y.1.val + l*g.N) y.2 z^4) := by
    have h := (Winding.all y.1).summable_iff.mpr (hs z)
    refine (h.comp_injective (show Function.Injective (fun l : ℤ => (s,l)) from
      fun _ _ h => congrArg Prod.snd h)).congr fun l => ?_
    change g.e * (H.S g).weight z * H.lineKernel g (Winding.all y.1 (s,l)) y.2 z^4 = _
    rw [sr_all]
  rw [Summable.tsum_finsetSum fun z _ => hj z]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [tsum_mul_left]
  refine congrArg (H.volumeCell g (s,z) * ·) (tsum_congr fun l => ?_)
  rw [sr_image Q H]

theorem sr_triple_summable (x y z : Site n g.m) : Summable (fun p : ℤ × ℤ =>
    H.lineKernel g p.1 x y^2 * H.lineKernel g (p.2-p.1) y z^2 * H.lineKernel g (-p.2) z x^2) := by
  have h (y z) := sr_power (fun p => H.sr_line_nonneg Q g p y z) (H.sr_line_summable Q g y z) 1
  have h1 := (h x y).mul_of_nonneg ((Equiv.neg ℤ).summable_iff.mpr (h z x))
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_)
    (h1.mul_left (∑' p, H.lineKernel g p y z^2))
  have h2 : H.lineKernel g (p.2-p.1) y z^2 ≤ ∑' p, H.lineKernel g p y z^2 :=
    (h y z).le_tsum _ fun _ _ => sq_nonneg _
  change _ ≤ _ * (H.lineKernel g p.1 x y^2 * H.lineKernel g (-p.2) z x^2)
  calc
    _ = H.lineKernel g (p.2-p.1) y z^2 * (H.lineKernel g p.1 x y^2 * H.lineKernel g (-p.2) z x^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

theorem sr_row_tri (x : IndexAt n g) :
    H.row3 g x.2 = ∑ y, ∑ z, H.volumeCell g y * H.volumeCell g z *
      ∑' l : ℤ × ℤ, Q.ringImage n g.m g.N l.1 (position Q g n x) (position Q g n y)^2 *
        Q.ringImage n g.m g.N (l.2-l.1) (position Q g n y) (position Q g n z)^2 *
        Q.ringImage n g.m g.N (-l.2) (position Q g n z) (position Q g n x)^2 := by
  let f (y z : Site n g.m) (p : ℤ × ℤ) := (g.e*(H.S g).weight y) * (g.e*(H.S g).weight z) *
    (H.lineKernel g p.1 x.2 y ^ 2 * H.lineKernel g (p.2-p.1) y z ^ 2 * H.lineKernel g (-p.2) z x.2 ^ 2)
  have hs (y z) : Summable (f y z) := (H.sr_triple_summable Q g x.2 y z).mul_left _
  have hi (s u : Fin g.N) : Function.Injective (fun l : ℤ × ℤ =>
      (((s.val:ℤ) - x.1.val + l.1*g.N,(u.val:ℤ) - x.1.val + l.2*g.N) : ℤ × ℤ)) := by
    have hN : (g.N:ℤ) ≠ 0 := by exact_mod_cast g.hN.ne'
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [add_right_inj,mul_left_inj' hN] at h1 h2
    exact Prod.ext h1 h2
  change ∑' p : ℤ × ℤ, ∑ y, ∑ z, f y z p = _
  rw [sr_unroll_two x.1 (summable_sum fun y _ => summable_sum fun z _ => hs y z)]
  have hj (s u : Fin g.N) (y z) : Summable (fun l : ℤ × ℤ => f y z
      ((s.val:ℤ) - x.1.val + l.1*g.N,(u.val:ℤ) - x.1.val + l.2*g.N)) :=
    (hs y z).comp_injective (hi s u)
  have h₁ (s u : Fin g.N) : ∑' l : ℤ × ℤ, ∑ y, ∑ z, f y z
      ((s.val:ℤ) - x.1.val + l.1*g.N,(u.val:ℤ) - x.1.val + l.2*g.N) =
      ∑ y, ∑ z, H.volumeCell g (s,y) * H.volumeCell g (u,z) *
        ∑' l : ℤ × ℤ, Q.ringImage n g.m g.N l.1 (position Q g n x) (position Q g n (s,y))^2 *
        Q.ringImage n g.m g.N (l.2-l.1) (position Q g n (s,y)) (position Q g n (u,z))^2 *
        Q.ringImage n g.m g.N (-l.2) (position Q g n (u,z)) (position Q g n x)^2 := by
    rw [Summable.tsum_finsetSum fun y _ => summable_sum fun z _ => hj s u y z]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Summable.tsum_finsetSum fun z _ => hj s u y z]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [sr_image Q H,sr_image Q H,sr_image Q H]
    change (g.e*(H.S g).weight y) * (g.e*(H.S g).weight z) * _ = _
    refine congrArg₂ (· * ·) rfl ?_
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_
    · congr 2
      change (u.val:ℤ) - x.1.val + l.2*g.N - ((s.val:ℤ) - x.1.val + l.1*g.N) = u.val - s.val + (l.2-l.1)*g.N
      ring
    · congr 2
      change -((u.val:ℤ) - x.1.val + l.2*g.N) = (x.1.val:ℤ) - u.val + -l.2*g.N
      ring
  simp only [h₁]
  refine Eq.trans ?_ (Fintype.sum_prod_type (fun y : IndexAt n g => ∑ z : IndexAt n g,
      H.volumeCell g y * H.volumeCell g z *
      ∑' l : ℤ × ℤ, Q.ringImage n g.m g.N l.1 (position Q g n x) (position Q g n y)^2 *
        Q.ringImage n g.m g.N (l.2-l.1) (position Q g n y) (position Q g n z)^2 *
        Q.ringImage n g.m g.N (-l.2) (position Q g n z) (position Q g n x)^2)).symm
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact (Fintype.sum_prod_type (fun z : IndexAt n g => H.volumeCell g (s,y) * H.volumeCell g z *
      ∑' l : ℤ × ℤ, Q.ringImage n g.m g.N l.1 (position Q g n x) (position Q g n (s,y))^2 *
        Q.ringImage n g.m g.N (l.2-l.1) (position Q g n (s,y)) (position Q g n z)^2 *
        Q.ringImage n g.m g.N (-l.2) (position Q g n z) (position Q g n x)^2)).symm

end Line
end Ordered.RingModes.Model
end
