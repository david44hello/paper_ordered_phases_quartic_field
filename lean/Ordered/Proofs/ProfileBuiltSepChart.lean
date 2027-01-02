-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSepFold
public import Ordered.Proofs.ProfileBuiltSepPin

/-! The cut ratio of the test and base profiles on the folded graph is the mean of the product of the two conditional insertions. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Ordered.Surface Ordered.Surface.Split Curvature
open Collars (dFlat ratios ramp)

variable {P : Charts.Physical} {v : E} {a : Motion.Axes v} {n : ℕ} {c b x : ℝ}
  (Y : P.Folded a (factor P) n c) {D : Finset QuarticField.Site} {p : QuarticField.Parameters}
  (C : Cartesian P.R P.lam P.mu) (e : Fin C.n ≃ Y.I)

/-- The conductances of the free law on the labels. -/
abbrev sepFold (i j : Fin C.n) : ℝ := Y.G.c (e i) (e j)

section Zone
variable (hD : P.ZoneWindow n (1/4) D) (hw : ∀ i, C.G.w i = Y.G.w (e i))
  (hzone : ∀ i, i ∈ C.zone ↔
    ‖Charts.Physical.lattice n (Y.site (e i))‖ ∈ Ioo (P.R+1/4) (5*P.R-1/4))
  (htime : ∀ i, C.time i = Y.time (e i)) (hb : 0 < b) (hx : x ∈ Icc (1:ℝ) 5)

include hD hzone in
theorem sep_zone {s : Bool} {t : Bulk.Grid n D (PhysicalSpin.bond Y.G.w Y.G.matrix)}
    (h : SepNodes Y s t) {z : QuarticField.Site} (hz : z ∈ D) : e.symm (t.node z) ∈ C.zone := by
  rw [hzone,Equiv.apply_symm_apply,(h.spec z hz).1]
  exact (hD z).mp hz

include hD hw hzone in
/-- In the zone the base law has the coefficients of the model. -/
theorem sep_physical (hz : p.field = 0) (hl : p.coupling = P.lam) (hm : p.mass = P.mu)
    {g : QuarticField.Site → ℝ} (hg : IsGreen (QuarticField.mesh n) g)
    (hγ : C.E.γ = (rowsOf (QuarticField.mesh n) g).γ) (hj : C.E.j = (rowsOf (QuarticField.mesh n) g).j)
    {s : Bool} {t : Bulk.Grid n D (PhysicalSpin.bond Y.G.w Y.G.matrix)} (h : SepNodes Y s t) :
    SepPhysical ((sepGrid Y e t).chart hz)
      (sepQuad (C.law (ramp P.R hb) hx false) (sepFold Y C e))
      (sepQuart (C.law (ramp P.R hb) hx false)) := by
  have hv {z : QuarticField.Site} (hz : z ∈ D) :
      C.G.w (e.symm (t.node z)) = QuarticField.mesh n^3 := by
    rw [hw,Equiv.apply_symm_apply,h.volume z hz]
  constructor
  · rintro ⟨i,z,rfl⟩
    have hi := sep_zone Y C e hD hzone h z.property
    have hr := (sepGrid Y e t).row_sum z
    change sepRow C.G.w (sepFold Y C e) (e.symm (t.node z.val)) + C.G.w (e.symm (t.node z.val)) *
      (-12*C.k (ramp P.R hb) x false (e.symm (t.node z.val)) *
        (regionalRows C.zone C.G.w C.G.C (fun _ => C.E) (e.symm (t.node z.val))).γ +
        2*regionalBareParam C.zone C.G.w C.G.C (C.k (ramp P.R hb) x false)
          (C.b (ramp P.R hb) x false) C.beta (e.symm (t.node z.val)) +
        96*C.k (ramp P.R hb) x false (e.symm (t.node z.val))^2 *
        (regionalRows C.zone C.G.w C.G.C (fun _ => C.E) (e.symm (t.node z.val))).j) = _
    have h1 : sepRow C.G.w (sepFold Y C e) (e.symm (t.node z.val)) =
        QuarticField.mesh n^3 + 6*QuarticField.mesh n := by
      unfold sepRow
      rw [hv z.property]
      exact congrArg _ hr
    have h2 : C.k (ramp P.R hb) x false (e.symm (t.node z.val)) = P.lam*1 := ite_eq_left hi
    have h3 : regionalRows C.zone C.G.w C.G.C (fun _ => C.E) (e.symm (t.node z.val)) = C.E :=
      ite_eq_left hi
    have h4 : regionalBareParam C.zone C.G.w C.G.C (C.k (ramp P.R hb) x false)
        (C.b (ramp P.R hb) x false) C.beta (e.symm (t.node z.val)) = dFlat P.lam P.mu 1/2 :=
      ite_eq_left hi
    rw [h1,h2,h3,h4,hv z.property,hγ,hj,← hl,← hm]
    exact sep_diagonal p hg
  · rintro ⟨i,z,rfl⟩
    have hi := sep_zone Y C e hD hzone h z.property
    change C.G.w (e.symm (t.node z.val)) * C.k (ramp P.R hb) x false (e.symm (t.node z.val)) = _
    have h2 : C.k (ramp P.R hb) x false (e.symm (t.node z.val)) = P.lam*1 := ite_eq_left hi
    rw [h2,hv z.property,hl]
    ring

include hD hw hzone htime in
/-- The change of the action is a sum over the two charts. -/
theorem sep_split {t : Bool → Bulk.Grid n D (PhysicalSpin.bond Y.G.w Y.G.matrix)}
    (h : ∀ s, SepNodes Y s (t s)) (φ : Fin C.n → ℝ) :
    Real.exp (∑ i, C.G.w i * (Cartesian.site (C.law (ramp P.R hb) hx true) i (φ i) -
      Cartesian.site (C.law (ramp P.R hb) hx false) i (φ i))) =
      sepPhi C.E P.lam P.mu n D (sepParameter P.R hb x false n)
        (fun z => φ (e.symm ((t false).node z.val))) *
      sepPhi C.E P.lam P.mu n D (sepParameter P.R hb x true n)
        (fun z => φ (e.symm ((t true).node z.val))) := by
  unfold sepPhi
  rw [← Real.exp_add]
  congr 1
  let f (u : Bool × ↥D) : ℝ := QuarticField.mesh n^3 * sepDiff C.E P.lam P.mu
    (sepParameter P.R hb x u.1 n u.2.val) (φ (e.symm ((t u.1).node u.2.val)))
  have hs : ∑ u, f u = (∑ z : ↥D, f (false,z)) + ∑ z : ↥D, f (true,z) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  change _ = (∑ z : ↥D, f (false,z)) + ∑ z : ↥D, f (true,z)
  rw [← hs]
  symm
  refine Fintype.sum_of_injective (fun u : Bool × ↥D => e.symm ((t u.1).node u.2.val)) ?_ _ _ ?_ ?_
  · rintro ⟨s,z⟩ ⟨s',z'⟩ he
    have h1 := e.symm.injective he
    have h2 := (h s).spec z.val z.property
    have h3 := (h s').spec z'.val z'.property
    have h4 : s = s' := h2.2.symm.trans ((congrArg Y.copy h1).trans h3.2)
    have h5 : z = z' := Subtype.ext (h2.1.symm.trans ((congrArg Y.site h1).trans h3.1))
    rw [h4,h5]
  · intro i hi
    have hn : i ∉ C.zone := by
      intro hin
      have hz : Y.site (e i) ∈ D := (hD _).mpr ((hzone i).mp hin)
      refine hi ⟨(Y.copy (e i),⟨_,hz⟩),?_⟩
      have h2 := (h (Y.copy (e i))).spec _ hz
      refine (Equiv.symm_apply_eq e).mpr (Y.inj (Prod.ext h2.1 h2.2))
    have hc : i ∉ C.core (ramp P.R hb) := fun hc => hn (Finset.mem_filter.mp hc).1
    rw [C.bare (ramp P.R hb) hx hc,sub_self,mul_zero]
  · rintro ⟨s,z⟩
    have hi := sep_zone Y C e hD hzone (h s) z.property
    have h2 := (h s).spec z.val z.property
    have hr : ‖Charts.Physical.lattice n z.val‖ ∈ Icc P.R (5*P.R) := by
      obtain ⟨h3,h4⟩ := (hD _).mp z.property
      constructor <;> linarith
    have hq : C.parameter (ramp P.R hb) x true (e.symm ((t s).node z.val)) =
        sepParameter P.R hb x s n z.val := by
      change ratio (ramp P.R hb) x (C.time _) = ratio (ramp P.R hb) x (arc P.R s (clock P.R _))
      rw [htime,Equiv.apply_symm_apply,Charts.Physical.Folded.time,h2.1,h2.2,sep_time P s hr]
    have hq' : C.parameter (ramp P.R hb) x false (e.symm ((t s).node z.val)) = 1 := rfl
    dsimp only [f]
    rw [C.inside (ramp P.R hb) hx hi true,C.inside (ramp P.R hb) hx hi false,hw,
      Equiv.apply_symm_apply,(h s).volume z.val z.property]
    simp only [hq,hq']
    rfl

end Zone

end Ordered.Profile.Built
end
