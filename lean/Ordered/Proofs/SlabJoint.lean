-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTransferNetwork
public import Ordered.Proofs.SlabReadings
public import Ordered.Proofs.TiltedChain

/-! A subdivision is chosen before the tilt. Its normalized law on slab
paths does not include the intervening paths. The tilt may use them. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set InformationTheory QuarticField
open scoped ENNReal
namespace Ordered.SlabTransfer.Network
open Angular PairEntropy TiltedChain WeakSlabs

variable {n : ℕ} {Z X Y : Fin (n+1) → Type}
  [∀ i, MeasurableSpace (Z i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
  {μ : ∀ i, Measure (X i)} {ν : ∀ i, Measure (Y i)} {σ : ∀ i, Measure (Z i)}
  [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
  (N : Network (angle n) μ ν σ)

def weights : Weights N.baseAt where
  A := N.A
  B := N.B
  L := N.L
  mA := (N.site _).enter.endpoint_meas _
  mB := (N.site _).leave.endpoint_meas _
  mL i := (N.rep i).meas
  nA := ae_of_all _ ((N.site _).enter.endpoint_nonneg _)
  nB := ae_of_all _ ((N.site _).leave.endpoint_nonneg _)
  nL i := ae_of_all _ (N.rep i).nonneg
  iA := N.A_bounds.1
  iB := N.B_bounds.1
  boundA := N.A_bounds.2
  boundB := N.B_bounds.2

variable [∀ i, SigmaFinite (σ i)] {m : ℝ} {L : RingLaw} {x : L.Ω → ∀ i, Z i}

def realize (hm : 0 < m) (hx : Measurable x)
    (hlaw : L.law.toMeasure.map x = SlabTransfer.density (Measure.pi σ) (fun y => N.old y / m)) :
    Realization L.law.toMeasure N.baseAt where
  W := N.weights
  z := Real.exp (-1) * m
  positive := mul_pos (Real.exp_pos _) hm
  x := x
  mx := hx
  law := hlaw.trans (N.laws m).2.symm

theorem quasi (hm : 0 < m) (hx : Measurable x)
    (hlaw : L.law.toMeasure.map x = SlabTransfer.density (Measure.pi σ) (fun y => N.old y / m))
    (i : Fin (n+1)) : QuasiMeasurePreserving (fun ω => x ω i) L.law.toMeasure (σ i) := by
  let r := N.realize (L := L) hm hx hlaw
  have h : L.law.toMeasure.map (fun ω => x ω i) ≪ N.baseAt i := by
    have h₀ := marginal_ac r.ac i
    rw [Measure.map_map (measurable_pi_apply _) r.mx] at h₀
    exact h₀
  refine ⟨((measurable_pi_apply _).comp hx).aemeasurable,h.trans ?_⟩
  rw [baseAt,(N.site i).law]
  exact withDensity_absolutelyContinuous _ _

variable {c : E} {a : O} {t R b C H₀ : ℝ} {F : ℕ → Field → ℝ} {w : Field → ℝ}

/-- From the joint law with positive interval kernels, before the
Neumann rescaling, to the exact entropy and both physical statistics. -/
theorem transfer (hm : m ∈ Icc (Real.exp (-C)) 1)
    (hb : C + 1 ≤ b * R^2) (hx : Measurable x)
    (hlaw : L.law.toMeasure.map x = SlabTransfer.density (Measure.pi σ) (fun y => N.old y / m))
    (d : ∀ j, SlabReadings.Local L c a R n j.val (σ j) (fun ω => x ω j)
      ((N.site j).rot.U (angle n)))
    (hF : CylinderSlabs c R n F) (hw : Weight (annulus c R) H₀ w) (hp : 0 < L.eval w) :
    let T := (L.tilt hw hp).toMeasure
    ∃ (z : ℝ) (D : Chain.Data T n (angle n) t z),
      -Real.log z ≤ b * R^2 ∧
      D.entropy = (klDiv T L.law.toMeasure).toReal ∧
      (∀ i : Fin n, D.s i = ∫ ω, sineTest c a t F i.val (L.lift ω) ∂T) ∧
      ∀ j : Fin (n+1), D.F j =ᵐ[T] F j.val ∘ L.lift := by
  let T := (L.tilt hw hp).toMeasure
  have hk : klDiv T L.law.toMeasure ≠ ∞ := SlabReadings.tilt_finite hw hp
  have ha := (klDiv_ne_top_iff.mp hk).1
  have hp' := (Real.exp_pos _).trans_le hm.1
  let r := N.realize (L := L) hp' hx hlaw
  let f := fun j : Fin (n+1) => (d j).read (F j.val)
  have hcy (j : Fin (n+1)) := (hF j.val (Nat.le_of_lt_succ j.isLt)).1
  have hme (j : Fin (n+1)) : Measurable (f j) := (d j).read_measurable (hcy j)
  refine r.transfer (r := L) ((mass_bounds hm).2.trans hb) hF hw hp hk
    (fun j => f j ∘ r.coord j) (fun j => ha.ae_le ((d j).read_eq (hcy j))) ?_
  intro i
  let k := r.d ha
  have hs := (d i.castSucc).sine ha (N.quasi (L := L) hp' hx hlaw i.castSucc) t F
    (hcy i.castSucc)
  simp only [Fin.val_castSucc,T] at hs
  rw [← hs]
  exact ⟨_,edge (P := T) (N.site i.castSucc).prob (N.site i.succ).prob
    (N.site i.castSucc).rot (N.site i.succ).rot t (N.rep i) (N.bounds i)
    (r.measurable_coord i.castSucc) (r.measurable_coord i.succ) (hme i.castSucc) (hme i.succ)
    (k.mp i.castSucc) (k.np i.castSucc) (r.marginal ha i.castSucc)
    (k.mp i.succ) (k.np i.succ) (r.marginal ha i.succ)
    (k.mg i) (k.ng i) (r.pairLaw ha i) (r.edge_support ha i)⟩

end Ordered.SlabTransfer.Network
end
