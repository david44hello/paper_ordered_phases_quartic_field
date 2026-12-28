-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileRingGraph
public import Ordered.Proofs.ProfileVacuumMesh
public import Ordered.Proofs.ProfileDiagonal

/-! At a fixed latitude grid the physical action with the local
prescription gives exactly the varying Wick integral. The scalar
rows factor into a spatial coefficient and a time moment. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace Ordered.RingModes.Model
open Longitude Curvature Profile.Vacuum

variable {R lam : ℝ} {n : ℕ} (P : Model n R (Collars.period R))
    (g : Grid (Collars.period R) R) (hl : 0 < lam) (d a : ℝ → ℝ)

/-- The quadratic residual in the chart is half the mass residual. -/
theorem density (F : LocalRows) (k d x : ℝ) :
    localInteractionDensity F k (d/2) x = site k F.γ (k*F.j) d x := by
  unfold localInteractionDensity site quadratic wick4 wick2 wick₄ wick₂
  ring

def raw [NeZero g.N] (X : Field g n g.N) :=
  ∑ i : IndexAt n g, P.volumeCell g i *
    site (lam*a (timeAt g i)) ((P.S g).v i.2)
      (lam*a (timeAt g i)*P.Jg g unitWeight i.2.1 0) (d (a (timeAt g i)))
      (X (location g g.N i))

theorem encode_action [NeZero g.N] (X : Field g n g.N) :
    let T := P.physical g hl d
    localAction T.G.w T.F (T.k a) (T.b a) (encode n g X) = P.raw (lam := lam) g d a X := by
  intro T
  unfold Curvature.localAction
  simp only [T,physical,Profile.Ring.k,Profile.Ring.b]
  erw [← (index n g).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [graph,encode,Equiv.symm_apply_apply,density]
  rfl

theorem log_raw [NeZero g.N] :
    (P.physical g hl d).logIntegral a =
      log (∫ X, exp (-P.raw (lam := lam) g d a X) ∂P.law g g.N) := by
  let T := P.physical g hl d
  let f := fun x => exp (-localAction T.G.w T.F (T.k a) (T.b a) x)
  have hf : Measurable f := by
    unfold f localAction localInteractionDensity wick4 wick2
    fun_prop
  change log (∫ x, f x ∂(P.law g g.N).map (encode n g)) = _
  rw [integral_map (encode_meas n g).aemeasurable hf.aestronglyMeasurable]
  exact congrArg log (integral_congr_ae (ae_of_all _ fun X =>
    congrArg (fun y => exp (-y)) (P.encode_action g hl d a X)))

variable {u : ℕ → Grid (Collars.period R) R}
    (hu : Tendsto (fun i => (u i).m) atTop atTop) (hn : ∀ i, 2 ≤ (u i).N)

theorem log_grid (V : Temporal)
    (hk : ∀ t ∈ Icc 0 (Collars.period R), V.a.k t = lam*a t)
    (hd : ∀ t ∈ Icc 0 (Collars.period R), V.d t = d (a t)) (j : ℕ) :
    (P.physical (u j) hl d).logIntegral a = log ((P.changing V false hu hn).gridLaw j).weight := by
  let g := u j
  let _ : NeZero (u j).N := ⟨(u j).hN.ne'⟩
  rw [P.log_raw]
  apply congrArg log
  refine integral_congr_ae (μ := P.law (u j) (u j).N) (ae_of_all _ fun X => ?_)
  apply congrArg (fun y => exp (-y))
  refine Eq.trans ?_ (P.grid_value V false hu hn j X).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [profileGrid,ite_eq_right Bool.false_ne_true,hk _ (timeRange _ i),hd _ (timeRange _ i)]
  rfl

def spaceRow (w : Site n g.m → ℝ) := ∑ y, (P.S g).weight y * w y

def timeRow (a : ℝ → ℝ) (k : ℕ) := ∑ j : Fin g.N, g.e * a (j.val*g.e)^k

theorem product_sum (w : Site n g.m → ℝ) (k : ℕ) :
    (∑ i, (P.graph g).w i * a (timeAt g ((index n g).symm i))^k *
      w ((index n g).symm i).2) = P.spaceRow g w * timeRow g a k := by
  simp_rw [mul_assoc]
  rw [P.sum_sites g (fun s y => a s ^ k * w y),timeRow,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold spaceRow
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def alpha (lam : ℝ) := (-12*lam^2)*P.spaceRow g (P.row4 g)
def beta (lam : ℝ) := (288*lam^3)*P.spaceRow g (P.row3 g)

theorem row_sum :
    (P.physical g hl d).vacuumSum a =
      P.alpha g lam * timeRow g a 2 + P.beta g lam * timeRow g a 3 := by
  rw [Profile.Ring.vacuum_formula,alpha,beta,mul_assoc (-12*lam^2),mul_assoc (288*lam^3),
    ← P.product_sum g a (P.row4 g) 2,← P.product_sum g a (P.row3 g) 3]
  rfl

theorem const_time (x : ℝ) (k : ℕ) :
    timeRow g (fun _ => x) k = Collars.period R * x^k := by
  simp only [timeRow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,g.period]

theorem vacuum_diff (x : ℝ) :
    (P.physical g hl d).vacuumSum (fun _ => x) -
      (P.physical g hl d).vacuumSum (Pressure.profile R) =
    P.alpha g lam * (Collars.period R*x^2 - moment g 2) +
    P.beta g lam * (Collars.period R*x^3 - moment g 3) := by
  rw [P.row_sum,P.row_sum,const_time,const_time]
  change _ - (_ * moment g 2 + _ * moment g 3) = _
  ring

end Ordered.RingModes.Model
end
