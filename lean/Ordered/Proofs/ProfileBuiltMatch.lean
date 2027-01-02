-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchCore
public import Ordered.Proofs.ProfileBuiltScalar
public import Ordered.Proofs.ProfileBuiltSep
public import Ordered.Proofs.ProfileBuiltRows

/-! The folded graph with test and base profiles: common free limits, the four scalar rows, and the separation of the two annuli. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular

variable {lam mu : ℝ}

section Limits
variable {R b : ℝ} {B : Budget} (hB : withConstants B = B) (cylinder : Cylinder R)
    (hl : 0 < lam) {v : E} (e : Motion.Axes v) (hb : 0 < b) (hb' : 4 ≤ b) (hR : 8 ≤ R)
    {n m : ℕ → ℕ} (hn : ∀ i, 2 ≤ n i) (hn' : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 5)
    (hax : Tendsto a atTop (𝓝 x))
    (Z : Grids B R lam hb a)
    (hZ : ∀ i, Z.P i = graph (cylinder.forBudget B hB) (hn i) hl mu (m i))
    (hZ' : ∀ i, RingLaw (P := ⟨R,lam,mu,(cylinder.forBudget B hB).K.BR1,
      (cylinder.forBudget B hB).K.JR1,(cylinder.forBudget B hB).K.hR,hl⟩) (Z.Q i))
include hb' hR hn' hm hx hax hZ hZ'

/-- One exterior mass serves the test and the base. -/
theorem exists_match : ∃ (n₀ : ℕ) (c : ℝ)
    (Y : ∀ i, (metric (cylinder.forBudget B hB) hl mu).Folded e
      (factor (metric (cylinder.forBudget B hB) hl mu)) (i+n₀+1) c)
    (C : ℕ → Cartesian R lam mu),
      (∀ i, FoldedLaw (metric (cylinder.forBudget B hB) hl mu) e (Y i) (C i)) ∧
      ∀ v, Law.Matched (fun i => Z.KLaw ha i v)
        (fun i => (C i).law (ramp R hb) (ha i) v) := by
  exact match_core (cylinder.forBudget B hB) hl cylinder.K (Data.cast_parts cylinder hB).1
    (Data.cast_parts cylinder hB).2 e hb hb' hR hn hn' hm ha hx hax Z hZ hZ'

/-- The limit of the difference of the scalar shifts, from the row lemma. -/
theorem shift_limit (L : Lattices lam mu) (hL : FlatRows L.h L.tri) {n₀ : ℕ} {c : ℝ}
    (Y : ∀ i, (metric (cylinder.forBudget B hB) hl mu).Folded e
      (factor (metric (cylinder.forBudget B hB) hl mu)) (i+n₀+1) c)
    (C : ℕ → Cartesian R lam mu)
    (hC : ∀ i, FoldedLaw (metric (cylinder.forBudget B hB) hl mu) e (Y i) (C i))
    (hM : ∀ v, Law.Matched (fun i => Z.KLaw ha i v)
      (fun i => (C i).law (ramp R hb) (ha i) v)) :
    Tendsto (fun i => ((Z.KLaw ha i true).shift - (Z.KLaw ha i false).shift) -
      (((C i).law (ramp R hb) (ha i) true).shift - ((C i).law (ramp R hb) (ha i) false).shift))
    atTop (𝓝 (∫ t in Ioc 0 (period R),
      (ramp R hb).curved (chartShift L (cylinder.forBudget B hB).K) x t)) := by
  exact scalar_shift hB cylinder hl e hb hb' hR hn hn' hm ha hx hax Z hZ hZ' Y C hC L hL

end Limits

/-- The pinned estimate of [G] is used on the two dyadic tori only. -/
theorem separation {p : Parameters} (hz : p.field = 0) (surface : Surface.Inputs p) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (B : Budget), B.perBox = κ → boxBudget (1/4) ≤ B.boxes →
      ∀ {R b : ℝ} (K : Kernel R B) (hb : 0 < b), 8 ≤ R → 4 ≤ b →
      ∀ {v : E} (e : Motion.Axes v) (L : Lattices p.coupling p.mass) (N : ℕ), 16*R ≤ (2:ℝ)^N →
      ∀ {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) (n₀ : ℕ) (c : ℝ)
        (P : Cubes L (show (0:ℝ) < 2^N by positivity)), (∀ i, Dyadic (P.T i) (i+n₀+1)) →
      ∀ (Y : ∀ i, (metric K p.positive p.mass).Folded e (factor (metric K p.positive p.mass)) (i+n₀+1) c)
        (C : ℕ → Cartesian R p.coupling p.mass),
        (∀ i, FoldedLaw (metric K p.positive p.mass) e (Y i) (C i)) →
        (∀ v, ∃ X : ℕ → Law, Law.Matched X (fun i => (C i).law (ramp R hb) (ha i) v)) →
        ∃ V M D : ℝ, 0 ≤ M ∧
          BufferInput B P (zero_lt_one.trans_le K.K.hR) hb ha C V M D := by
  exact sep_separation hz surface

end Ordered.Profile.Built
end
