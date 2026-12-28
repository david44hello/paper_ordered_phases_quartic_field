-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingLimits

/-! The scalar shift of the ring law as a local sum on the product mesh. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Charts Curvature RingModes Annular Model Collars Pressure FiniteParts.Flux

variable {R lam : ℝ} {B : Budget} (K : Kernel R B) (hl : 0 < lam) (mu : ℝ)
  {n : ℕ} (hn : 2 ≤ n) (j : ℕ) [NeZero n]

/-- The product mesh of one ring graph. -/
abbrev srGraph := (metric K hl mu).ringModel (factor (metric K hl mu)) n
  (matchGrid K hl mu j).m (matchGrid K hl mu j).N

/-- One local term of the shift at the site y for the profile q. -/
def srTerm (q : ℝ → ℝ) (y : Charts.Physical.RingSites n (matchGrid K hl mu j).m (matchGrid K hl mu j).N) : ℝ :=
  let P := metric K hl mu
  let F := factor P
  let G := srGraph K hl mu j (n := n)
  amount (P.k (q (P.instant y.1)) (G.f y))
    ((G.V y - 1 + P.dR (q (P.instant y.1)) / G.f y^2)/2) (P.srDiag F y)
    (∑ z, G.mesh.w z * P.srFour F y z)
    (∑ z, ∑ u, G.mesh.w z * G.mesh.w u * P.srTri F y z u)

/-- Some numerical bounds for a single graph with the constant test. -/
theorem sr_caps : ∃ d a b : ℝ, MatchCaps (metric K hl mu) width_pos (width_small _) 0 d a b ∧
    ∀ y, |profileResidual (metric K hl mu) width_pos (width_small _) (matchModel K hl mu hn)
      (matchGrid K hl mu j) (matchGrid_two K hl mu j) (fun _ => 1) y| ≤ d := by
  let P := metric K hl mu
  obtain ⟨M,hM⟩ := (Set.finite_range fun y => |profileResidual P width_pos (width_small _)
    (matchModel K hl mu hn) (matchGrid K hl mu j) (matchGrid_two K hl mu j) (fun _ => 1) y|).bddAbove
  let c₁ := 25^3 * (P.period * (4*π*P.R^2))
  let c₂ := 25 * (matchSlope P width_pos (width_small _) 0 ^ 2 * (P.period * (4*π*P.R^2)))
  refine ⟨max (max M (P.lam*5)) (max c₁ c₂),_,P.lam/25,
    ⟨le_rfl,le_rfl,(le_max_left _ _).trans (le_max_right _ _),div_pos P.hlam (by norm_num),
      (div_mul_cancel₀ _ (by norm_num)).le,(le_max_right _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩,fun y => ?_⟩
  exact (hM (mem_range_self y)).trans ((le_max_left _ _).trans (le_max_left _ _))

variable {K hl mu hn j}

theorem sr_shift (Z : (graph K hn hl mu j).Conformal) (hZ : RingLaw (P := metric K hl mu) Z)
    {q : ℝ → ℝ} (ha : Valid R q) :
    (Z.physical ha).shift = ∑ y, (srGraph K hl mu j (n := n)).mesh.w y * srTerm K hl mu j q y := by
  let P := metric K hl mu
  let F := factor P
  let g := matchGrid K hl mu j
  let H := matchModel K hl mu hn
  let e := matchIndex K hl mu hn j
  let ι := position P g n
  let G := srGraph K hl mu j (n := n)
  obtain ⟨J,h,h'⟩ := hZ.free
  obtain ⟨d,a,b,C,hr⟩ := sr_caps K hl mu hn j
  have hq : P.LipProfile 0 (fun _ => 1) :=
    ⟨fun _ _ => by norm_num,fun _ _ _ _ => by simp,rfl⟩
  have hC (i l : Fin (graph K hn hl mu j).n) : Z.G.C i l = G.C (ι (e i)) (ι (e l)) :=
    (match_cov h' (matchRing P width_pos (width_small _) H g C (matchGrid_two K hl mu j) hq hr) e
      (matchRing_relabel Z hZ h) i l).trans
      (profileC_ring P width_pos (width_small _) H g (matchGrid_two K hl mu j) (e i) (e l))
  have hf (i : Fin (graph K hn hl mu j).n) : Z.f i = G.f (ι (e i)) := matchRing_factor Z hZ i
  have hw (i : Fin (graph K hn hl mu j).n) : Z.G.w i = G.mesh.w (ι (e i)) :=
    ((matchRing_relabel Z hZ h).mass i).trans
      ((changed_relabel P H g width_pos (width_small _)).mass (e i))
  have hw' (i : Fin (graph K hn hl mu j).n) : G.mesh.w (ι (e i)) = G.f (ι (e i))^3 * H.volumeCell g (e i) :=
    ((changed_relabel P H g width_pos (width_small _)).mass (e i)).symm
  have hp (y) : 0 < G.f y := G.pos y
  have ht (i : Fin (graph K hn hl mu j).n) : (graph K hn hl mu j).time i = P.instant (ι (e i)).1 :=
    profile_time P g (e i)
  have hV (i : Fin (graph K hn hl mu j).n) : Z.V i = G.V (ι (e i)) :=
    (matchRing_potential Z hZ h h' i).trans ((native_relabel P H g).pot G.f (e i))
  have hk (i : Fin (graph K hn hl mu j).n) :
      (Z.physical ha).k i = P.k (q (P.instant (ι (e i)).1)) (G.f (ι (e i))) := by
    change lam * q ((graph K hn hl mu j).time i) / Z.f i = lam * q _ / _
    rw [ht,hf]
  have hb (i : Fin (graph K hn hl mu j).n) : (Z.physical ha).b i =
      (G.V (ι (e i)) - 1 + P.dR (q (P.instant (ι (e i)).1)) / G.f (ι (e i))^2)/2 := by
    change (Z.V i - 1 + Annular.d K lam mu (q ((graph K hn hl mu j).time i)) / Z.f i^2)/2 = _
    rw [hV,ht,hf,match_dR]
  have hv (i : Fin (graph K hn hl mu j).n) : (H.S g).v (e i).2 = P.ringImage n g.m g.N 0 (ι (e i)) (ι (e i)) := by
    rw [H.variance_wrap,wrap_ring P H g,match_offset,zero_add]
  have hd (i : Fin (graph K hn hl mu j).n) : Z.G.C i i - (H.S g).v (e i).2 / Z.f i =
      P.srDiag F (ι (e i)) := by
    rw [hC,hv,hf]
    rfl
  let s : Fin (graph K hn hl mu j).n ≃ Charts.Physical.RingSites n g.m g.N := e.trans ι
  have h4 (i : Fin (graph K hn hl mu j).n) :
      (∑ l, Z.G.w l * Z.G.C i l^4) - H.row4 g (e i).2 / Z.f i -
        4*(Z.G.C i i - (H.S g).v (e i).2 / Z.f i)*H.Jg g unitWeight (e i).2.1 0 =
      ∑ z, G.mesh.w z * P.srFour F (ι (e i)) z := by
    rw [hd,sr_row_four P H g (e i),H.line_row,← s.sum_comp,← e.sum_comp,← e.sum_comp,
      Finset.sum_div,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 := (hp (ι (e i))).ne'
    have h2 := (hp (ι (e l))).ne'
    change _ = G.mesh.w (ι (e l)) * (G.C (ι (e i)) (ι (e l))^4 - _ / (G.f (ι (e i)) * G.f (ι (e l))^3) -
      4*P.srDiag F (ι (e i)) * (_ / G.f (ι (e l))^3))
    rw [hw,hC,hf,wrap_cubes P H g,hw']
    field_simp
    rfl
  have h3 (i : Fin (graph K hn hl mu j).n) :
      H.row3 g (e i).2 - (∑ l, ∑ u, Z.G.w l * Z.G.w u * Z.G.C i l^2 * Z.G.C l u^2 * Z.G.C u i^2) =
      ∑ z, ∑ u, G.mesh.w z * G.mesh.w u * P.srTri F (ι (e i)) z u := by
    rw [sr_row_tri P H g (e i),← s.sum_comp,← e.sum_comp,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← s.sum_comp,← e.sum_comp,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 := (hp (ι (e u))).ne'
    have h2 := (hp (ι (e l))).ne'
    change _ = G.mesh.w (ι (e l)) * G.mesh.w (ι (e u)) * (_ / (G.f (ι (e l))^3 * G.f (ι (e u))^3) -
      G.C (ι (e i)) (ι (e l))^2 * G.C (ι (e l)) (ι (e u))^2 * G.C (ι (e u)) (ι (e i))^2)
    rw [hw,hw,hC,hC,hC,hw',hw']
    field_simp
    rfl
  change ∑ i : Fin (graph K hn hl mu j).n, Z.G.w i * (Z.physical ha).scalar i = _
  rw [← s.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hw]
  refine congrArg (G.mesh.w (ι (e i)) * ·) ?_
  change scalarTransport (Z.rows i) (graphRows Z.G.w Z.G.C i) ((Z.physical ha).k i) ((Z.physical ha).b i) = _
  rw [scalar_amount,hk,hb]
  change amount _ _ (Z.G.C i i - (H.S g).v (e i).2 / Z.f i)
    ((∑ l, Z.G.w l * Z.G.C i l^4) - H.row4 g (e i).2 / Z.f i -
      4*(Z.G.C i i - (H.S g).v (e i).2 / Z.f i)*H.Jg g unitWeight (e i).2.1 0)
    (H.row3 g (e i).2 - (∑ l, ∑ u, Z.G.w l * Z.G.w u * Z.G.C i l^2 * Z.G.C l u^2 * Z.G.C u i^2)) = _
  rw [h4,h3,hd]
  rfl

end Ordered.Profile.Built
end
