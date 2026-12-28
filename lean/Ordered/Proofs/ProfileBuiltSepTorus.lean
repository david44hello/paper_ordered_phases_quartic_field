-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSepModel
public import Ordered.Proofs.ProfileBuiltSepChange
public import Ordered.Proofs.ProfileBuiltSepLattice

/-! The auxiliary law of one copy on the dyadic torus. Its cut ratio is the mean of the insertion in the periodic cut law. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Ordered.Surface Ordered.Comparison Curvature
open Collars (dFlat ratios)

theorem sepLaw_ratio {n : ℕ} {G : Collars.Grid (Fin n)} {hp : IsProbabilityMeasure G.μ}
    {rows : Bool → Fin n → LocalRows} {k b : Bool → Fin n → ℝ} {pos : ∀ v i, 0 < k v i}
    (x : Fin n → ℝ) : (sepLaw G hp rows k b pos true).boltz x =
      (sepLaw G hp rows k b pos false).boltz x * Real.exp (∑ i, G.w i *
        (Cartesian.site (sepLaw G hp rows k b pos true) i (x i) -
          Cartesian.site (sepLaw G hp rows k b pos false) i (x i))) := by
  rw [Law.boltz_eq,Law.boltz_eq,← Real.exp_add]
  congr 1
  simp only [mul_sub,Finset.sum_sub_distrib]
  exact (add_sub_cancel _ _).symm

variable {n s : ℕ} {R b x H C₀ K V Q : ℝ} {p : QuarticField.Parameters} {D : Finset QuarticField.Site}
  {D₀ : Collars.Dilation H 1}

attribute [local instance] Torus.nz

/-- The parameter of one copy at a lattice site. -/
def sepParameter (R : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) (v : Bool) (n : ℕ)
    (z : QuarticField.Site) : ℝ := radial R hb x v ‖Charts.Physical.lattice n z‖

section
variable (T : Torus D₀) (hT : Dyadic T n) (hside : (QuarticField.side s:ℝ) = H)
include hT hside

theorem sep_period : 2*T.m = QuarticField.period n s := by
  have h : QuarticField.mesh n * ((2*T.m:ℕ):ℝ) = QuarticField.mesh n * QuarticField.period n s := by
    calc _ = ((2*T.m:ℕ):ℝ)*T.ε := by rw [hT.step,mul_comm]
      _ = H := T.size
      _ = QuarticField.side s := hside.symm
      _ = _ := (mesh_period n s).symm
  exact_mod_cast mul_left_cancel₀ (QuarticField.mesh_pos n).ne' h

def sepLabel : Fin D₀.n ≃ QuarticField.Torus n s :=
  T.label.trans (sepCast (sep_period T hT hside))

theorem sepLabel_bond (i j : Fin D₀.n) :
    sepBond (fun i j => if Near (T.label i) (T.label j) then T.ε else 0) i j =
      QuarticField.interaction n QuarticField.adj (sepLabel T hT hside i) (sepLabel T hT hside j) := by
  unfold sepBond QuarticField.interaction
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl,ite_eq_right (sep_loop _)]
  · rw [ite_eq_right hij]
    have h := sepCast_adj (sep_period T hT hside) (T.label i) (T.label j)
    change _ = if QuarticField.adj (sepCast _ (T.label i)) (sepCast _ (T.label j)) then _ else _
    simp only [h,hT.step]

theorem sepLabel_pos (i : Fin D₀.n) :
    T.pos (T.label i) = Charts.Physical.lattice n (sepRep (sepLabel T hT hside i)) := by
  ext k
  rw [hT.pos]
  change _ = QuarticField.mesh n * (((sepLabel T hT hside i k).valMinAbs : ℤ) : ℝ)
  rw [mul_comm]
  congr 2
  exact (sepCast_abs (sep_period T hT hside) (T.label i) k).symm

theorem sepLabel_row (i : Fin D₀.n) :
    sepRow D₀.big.w (fun i j => if Near (T.label i) (T.label j) then T.ε else 0) i =
      QuarticField.mesh n^3 + 6*QuarticField.mesh n := by
  unfold sepRow
  rw [hT.torus.volume,hT.step,← sep_degree (sepLabel T hT hside i),
    ← (sepLabel T hT hside).sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hT.step]
  exact sepLabel_bond T hT hside i j

/-- The auxiliary law of one copy, as a pair of cut spins, with its ratio. -/
theorem sep_torus_pair (hz : p.field = 0) (fit : Periodic.Fits n s D) (hr : 0 < R) (hb : 0 < b)
    (hx : x ∈ Icc (1:ℝ) 5) (v : Bool)
    (hD : ∀ z, R+b < ‖Charts.Physical.lattice n z‖ → ‖Charts.Physical.lattice n z‖ < 5*R-b → z ∈ D)
    (hC : ∀ i, D₀.big.C i i ≤ C₀/T.ε) (hK : 0 ≤ K) (hV₀ : H^3 ≤ V) (hQ : 2*C₀+K ≤ Q)
    (hcoef : ∀ g : QuarticField.Site → ℝ, IsGreen (QuarticField.mesh n) g → ∀ q ∈ ratios,
      12*(p.coupling*q)*(rowsOf (QuarticField.mesh n) g).γ ≤ 2*(dFlat p.coupling p.mass q/2) +
        96*(p.coupling*q)^2*(rowsOf (QuarticField.mesh n) g).j +
          4*(p.coupling*q)*(K/QuarticField.mesh n)) :
    ∃ P : Pair (T.auxiliary hr hb hx p.positive p.mass v) T.ε V 0 Q,
      P.value = ∫ φ, sepPhi (Torus.ref D₀) p.coupling p.mass n D (sepParameter R hb x v n)
        ((Periodic.chart p fit).read φ) ∂cutLaw p n s := by
  have h : Free D₀.big (fun i j => if Near (T.label i) (T.label j) then T.ε else 0) := hT.torus.free
  obtain ⟨g,hg,hE⟩ := hT.torus.rows
  rw [hT.step] at hg hE
  let q (t : Bool) (i : Fin D₀.n) : ℝ := if t then T.profile R hb x v (T.label i) else 1
  have hq (t : Bool) (i : Fin D₀.n) : q t i ∈ ratios := by
    cases t
    · exact ⟨by norm_num [q],by norm_num [q]⟩
    · exact radial_mem hr hb hx v _
  have hpos (t : Bool) (i : Fin D₀.n) : 0 < p.coupling*q t i :=
    mul_pos p.positive ((by norm_num : (0:ℝ)<1/5).trans_le (hq t i).1)
  let L := sepLaw D₀.big T.prob (fun _ _ => Torus.ref D₀) (fun t i => p.coupling*q t i)
    (fun t i => dFlat p.coupling p.mass (q t i)/2) hpos
  have hL : T.auxiliary hr hb hx p.positive p.mass v = L := rfl
  have hγ : (Torus.ref D₀).γ = (rowsOf (QuarticField.mesh n) g).γ := congrArg Collars.Reference.γ hE
  have hj : (Torus.ref D₀).j = (rowsOf (QuarticField.mesh n) g).j := congrArg Collars.Reference.j hE
  have hε := T.positive
  have hm (t : Bool) (i : Fin D₀.n) : (∫ y, y i^2 ∂sepGibbs (L t)
      (fun i j => if Near (T.label i) (T.label j) then T.ε else 0)) ≤ Q/T.ε := by
    refine (sep_second (L := L t) h (b := K/T.ε) (div_nonneg hK hε.le) (fun i => ?_) i).trans ?_
    · change 12*(p.coupling*q t i)*(Torus.ref D₀).γ ≤ 2*(dFlat p.coupling p.mass (q t i)/2) +
        96*(p.coupling*q t i)^2*(Torus.ref D₀).j + 4*(p.coupling*q t i)*(K/T.ε)
      rw [hγ,hj,hT.step]
      exact hcoef g hg _ (hq t i)
    · have := hC i
      change 2*D₀.big.C i i + K/T.ε ≤ _
      have h1 := div_le_div_of_nonneg_right hQ hε.le
      rw [add_div,mul_div_assoc] at h1
      linarith
  have hV : (D₀.n:ℝ)*T.ε^3 ≤ V := by
    refine le_trans ?_ hV₀
    rw [← D₀.volume]
    simp only [hT.torus.volume,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_rfl
  rw [hL]
  refine ⟨sepPair h hV hm,?_⟩
  rw [sepPair_value h hV hm sepLaw_ratio,cutLaw_eq]
  symm
  let lab := sepLabel T hT hside
  have hu (φ : Fin D₀.n → ℝ) (i) : MeasurableEquiv.piCongrLeft (fun _ => ℝ) lab φ (lab i) = φ i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) lab φ i
  refine Reindex.cut lab (fun i j => (sepLabel_bond T hT hside i j).symm) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) (sepQuart_pos (L := L false) h) ?_ (clip_meas _ _) (fun φ => ?_) (fun φ => ?_)
  · simp [bulk,hz]
  · change QuarticField.diagonal p n = sepRow D₀.big.w _ i + D₀.big.w i *
      (-12*(p.coupling*1)*(Torus.ref D₀).γ + 2*(dFlat p.coupling p.mass 1/2) +
        96*(p.coupling*1)^2*(Torus.ref D₀).j)
    rw [sepLabel_row T hT hside,hT.torus.volume,hT.step,hγ,hj]
    exact (sep_diagonal p hg).symm
  · change p.coupling*QuarticField.mesh n^3 = D₀.big.w i*(p.coupling*1)
    rw [hT.torus.volume,hT.step]
    ring
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  · rw [hT.step]
    constructor
    · intro hφ i
      simpa only [hu] using hφ (lab i)
    · intro hφ j
      obtain ⟨i,rfl⟩ := lab.surjective j
      simpa only [hu] using hφ i
  · unfold sepPhi
    congr 1
    refine Fintype.sum_of_injective (fun z : ↥D => lab.symm (residue n s z.val)) ?_ _ _ ?_ ?_
    · intro z w he
      exact Subtype.ext (residue_inj (fit _ (Finset.mem_union_left _ z.property))
        (fit _ (Finset.mem_union_left _ w.property)) (lab.symm.injective he))
    · intro i hi
      have h1 : T.profile R hb x v (T.label i) = 1 := by
        by_contra hne
        change radial R hb x v ‖T.pos (T.label i)‖ ≠ 1 at hne
        rw [sepLabel_pos T hT hside] at hne
        obtain ⟨h2,h3⟩ := radial_support hr hb v hne
        refine hi ⟨⟨_,hD _ h2 h3⟩,?_⟩
        change lab.symm (residue n s (sepRep (lab i))) = i
        rw [sepRep_residue,Equiv.symm_apply_apply]
      change D₀.big.w i * (sepDiff (Torus.ref D₀) p.coupling p.mass (T.profile R hb x v (T.label i))
        (φ i)) = 0
      rw [h1,sepDiff_one,mul_zero]
    · intro z
      have h1 : lab (lab.symm (residue n s z.val)) = residue n s z.val := Equiv.apply_symm_apply _ _
      have h2 := hu φ (lab.symm (residue n s z.val))
      rw [h1] at h2
      change QuarticField.mesh n^3 * sepDiff (Torus.ref D₀) p.coupling p.mass (sepParameter R hb x v n z.val)
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) lab φ (residue n s z.val)) =
        D₀.big.w (lab.symm (residue n s z.val)) * sepDiff (Torus.ref D₀) p.coupling p.mass
          (radial R hb x v ‖T.pos (T.label (lab.symm (residue n s z.val)))‖)
          (φ (lab.symm (residue n s z.val)))
      rw [h2,hT.torus.volume,hT.step,sepLabel_pos T hT hside]
      change _ = _ * sepDiff _ _ _ (radial R hb x v
        ‖Charts.Physical.lattice n (sepRep (lab (lab.symm (residue n s z.val))))‖) _
      rw [h1,sepRep_lift (fit _ (Finset.mem_union_left _ z.property))]
      rfl

end

end Ordered.Profile.Built
end
