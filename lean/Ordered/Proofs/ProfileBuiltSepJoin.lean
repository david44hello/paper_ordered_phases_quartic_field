-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSepChart

/-! The pin data of one mesh: covering of the separating layers, the two tori, and the disintegration of the ratio on the folded graph. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Ordered.Surface Ordered.Surface.Split Ordered.Comparison Curvature
open Collars (dFlat ratios ramp)

variable {P : Charts.Physical} {n : ℕ} {b x : ℝ} {D : Finset QuarticField.Site}

/-- The sites inside the second layers. -/
def SepSeen (R : ℝ) (n : ℕ) (z : QuarticField.Site) : Prop :=
  ‖Charts.Physical.lattice n z‖ ∈ Ioo (R+2) (5*R-2)

theorem sep_step {i j : QuarticField.Site} (h : QuarticField.adj i j) :
    |‖Charts.Physical.lattice n j‖ - ‖Charts.Physical.lattice n i‖| ≤ 2*QuarticField.mesh n :=
  Bulk.radial_step h n

theorem sep_inside (hD : P.ZoneWindow n (1/4) D) (hn : QuarticField.mesh n ≤ 1/16) :
    SepInside (SepSeen P.R n) D := by
  constructor
  · rintro i ⟨h1,h2⟩
    exact (hD i).mpr ⟨by linarith,by linarith⟩
  · rintro i j ⟨h1,h2⟩ h
    have h3 := abs_le.mp (sep_step (n := n) h)
    exact (hD j).mpr ⟨by linarith,by linarith⟩

/-- Discard the cubes which do not meet the second layers. -/
theorem sep_cover {H : ℝ} (hD : P.ZoneWindow n (1/4) D) (hn : QuarticField.mesh n ≤ 1/16)
    (T : Finset Space) (hT : Covers H P.R (1/4) T) :
    ∃ C : Finset QuarticField.Space, C.card ≤ T.card ∧ SepCenters n (SepSeen P.R n) D C := by
  let T' := T.filter fun c => ∃ u ∈ layers P.R 2, u ∈ cube c (1/4)
  have hd (i : QuarticField.Site) (c : Space) {r : ℝ} (hr : 0 ≤ r)
      (h : ∀ k, |Charts.Physical.lattice n i k - c k| ≤ r) :
      dist (QuarticField.point n i) (coord c) ≤ r :=
    (dist_pi_le_iff hr).mpr fun k => by rw [Real.dist_eq]; exact h k
  refine ⟨T'.image coord,Finset.card_image_le.trans (Finset.card_filter_le _ _),?_,?_⟩
  · rintro i ⟨hi,j,⟨h1,h2⟩,hj⟩
    obtain ⟨h6,h7⟩ := abs_le.mp (sep_step (n := n) hj)
    have hl : Charts.Physical.lattice n i ∈ layers P.R 2 := by
      by_cases h4 : P.R+2 < ‖Charts.Physical.lattice n i‖
      · have h5 : 5*P.R-2 ≤ ‖Charts.Physical.lattice n i‖ := not_lt.mp fun h => hi ⟨h4,h⟩
        have h8 : |‖Charts.Physical.lattice n i‖-(5*P.R-2)| ≤ 1/8 :=
          abs_le.mpr ⟨by linarith,by linarith⟩
        exact .inr h8
      · have h8 : |‖Charts.Physical.lattice n i‖-(P.R+2)| ≤ 1/8 :=
          abs_le.mpr ⟨by linarith,by linarith⟩
        exact .inl h8
    obtain ⟨c,hc,hu⟩ := hT.1 _ hl
    refine ⟨coord c,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc,_,hl,hu⟩),?_⟩
    exact hd i c (by norm_num) fun k => (hu k).trans (by norm_num)
  · intro c' hc' i hi
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨-,u,hu,hcu⟩ := Finset.mem_filter.mp hc
    have h1 : ‖Charts.Physical.lattice n i - u‖ ≤ 2*(1/2) := by
      refine sup_bound (by norm_num) fun k => ?_
      have h2 := (dist_le_pi_dist (QuarticField.point n i) (coord c) k).trans hi
      rw [Real.dist_eq] at h2
      have h3 := hcu k
      have h4 := abs_sub_le (Charts.Physical.lattice n i k) (c k) (u k)
      rw [abs_sub_comm (c k)] at h4
      change |Charts.Physical.lattice n i k - c k| ≤ _ at h2
      linarith
    have h5 := abs_le.mp ((abs_norm_sub_norm_le (Charts.Physical.lattice n i) u).trans h1)
    have hR := P.hR
    have h6 : P.R+15/8 ≤ ‖u‖ ∧ ‖u‖ ≤ P.R+17/8 ∨ 5*P.R-17/8 ≤ ‖u‖ ∧ ‖u‖ ≤ 5*P.R-15/8 := by
      rcases hu with h | h
      · have h7 := abs_le.mp (show |‖u‖-(P.R+2)| ≤ 1/8 from h)
        exact .inl ⟨by linarith,by linarith⟩
      · have h7 := abs_le.mp (show |‖u‖-(5*P.R-2)| ≤ 1/8 from h)
        exact .inr ⟨by linarith,by linarith⟩
    refine (hD i).mpr ?_
    change ‖Charts.Physical.lattice n i‖ ∈ Ioo _ _
    rcases h6 with h | h <;> constructor <;> linarith

theorem sep_unchanged (hb : 4 ≤ b) (hb' : 0 < b) (s : Bool) {z : QuarticField.Site}
    (h : ¬SepSeen P.R n z) : sepParameter P.R hb' x s n z = 1 := by
  by_contra hn
  obtain ⟨h1,h2⟩ := radial_support P.radius_pos hb' s hn
  exact h ⟨by linarith,by linarith⟩

theorem sep_changed (hD : P.ZoneWindow n (1/4) D) (hb : 4 ≤ b) (z : QuarticField.Site)
    (h1 : P.R+b < ‖Charts.Physical.lattice n z‖) (h2 : ‖Charts.Physical.lattice n z‖ < 5*P.R-b) :
    z ∈ D := (hD z).mpr ⟨by linarith,by linarith⟩

/-- The scaled test has the same mean as the insertion. -/
theorem sep_scaled {s : ℕ} {p : QuarticField.Parameters} (fit : Periodic.Fits n s D)
    {E : LocalRows} {lam mu M : ℝ} {q : QuarticField.Site → ℝ} (hM : 0 < M)
    (hb : ∀ y ∈ clip n ↥D, sepPhi E lam mu n D q y ≤ M) :
    M * (∫ φ, sepTest E lam mu n D q M ((Periodic.chart p fit).read φ) ∂cutLaw p n s) =
      ∫ φ, sepPhi E lam mu n D q ((Periodic.chart p fit).read φ) ∂cutLaw p n s := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  have h : ∀ᵐ φ ∂cutLaw p n s, φ ∈ clip n (QuarticField.Torus n s) := by
    rw [cutLaw_eq]
    exact Measure.ae_smul_measure (ae_restrict_mem (clip_meas _ _)) _
  filter_upwards [h] with φ hφ
  exact sepTest_clip hM (hb _ fun i => hφ _)

section Data
variable {v : E} {a : Motion.Axes v} {c H κ C₀ K V Q : ℝ} {s : ℕ} {p : QuarticField.Parameters}
  {Y : P.Folded a (factor P) n c} {C : Cartesian P.R P.lam P.mu} {e : Fin C.n ≃ Y.I}
  {D₀ : Collars.Dilation H 1} {T : Torus D₀}

attribute [local instance] Torus.nz

/-- All data of the separation at one mesh. -/
theorem sep_data (hz : p.field = 0) (hl : p.coupling = P.lam) (hm : p.mass = P.mu)
    (hκ : 0 ≤ κ) (hd : AtQuarter p n s κ) (hn : QuarticField.mesh n ≤ 1/16)
    (hT : Dyadic T n) (hside : (QuarticField.side s:ℝ) = H) (fit : Periodic.Fits n s D)
    (hD : P.ZoneWindow n (1/4) D) (hb : 0 < b) (hb4 : 4 ≤ b) (hx : x ∈ Icc (1:ℝ) 5)
    {t : Bool → Bulk.Grid n D (PhysicalSpin.bond Y.G.w Y.G.matrix)} (ht : ∀ s, SepNodes Y s (t s))
    (hw : ∀ i, C.G.w i = Y.G.w (e i)) (hfree : Free C.G (sepFold Y C e))
    (hzone : ∀ i, i ∈ C.zone ↔
      ‖Charts.Physical.lattice n (Y.site (e i))‖ ∈ Ioo (P.R+1/4) (5*P.R-1/4))
    (htime : ∀ i, C.time i = Y.time (e i))
    {g : QuarticField.Site → ℝ} (hg : IsGreen (QuarticField.mesh n) g)
    (hE : C.E = (⟨(rowsOf (QuarticField.mesh n) g).γ,(rowsOf (QuarticField.mesh n) g).j,
      (rowsOf (QuarticField.mesh n) g).h,(rowsOf (QuarticField.mesh n) g).tri⟩ : LocalRows))
    (hV : (C.n:ℝ)*T.ε^3 ≤ V) (hV₀ : H^3 ≤ V)
    (hQ : ∀ u i, (∫ y, y i^2 ∂sepGibbs (C.law (ramp P.R hb) hx u) (sepFold Y C e)) ≤ Q/T.ε)
    (hC : ∀ i, D₀.big.C i i ≤ C₀/T.ε) (hK : 0 ≤ K) (hQ₀ : 2*C₀+K ≤ Q)
    (hcoef : ∀ g : QuarticField.Site → ℝ, IsGreen (QuarticField.mesh n) g → ∀ q ∈ ratios,
      12*(p.coupling*q)*(rowsOf (QuarticField.mesh n) g).γ ≤ 2*(dFlat p.coupling p.mass q/2) +
        96*(p.coupling*q)^2*(rowsOf (QuarticField.mesh n) g).j +
          4*(p.coupling*q)*(K/QuarticField.mesh n)) :
    Nonempty (PinData (C.law (ramp P.R hb) hx)
      (T.auxiliary P.radius_pos hb hx p.positive p.mass false)
      (T.auxiliary P.radius_pos hb hx p.positive p.mass true) T.ε V 0 Q H P.R (1/4) κ) := by
  have hR := P.radius_pos
  obtain ⟨g',hg',hE'⟩ := hT.torus.rows
  rw [hT.step] at hg' hE'
  have href : Torus.ref D₀ = C.E := by
    rw [Torus.ref,hE',hE,sep_green hg,sep_green hg']
  have hγ : C.E.γ = (rowsOf (QuarticField.mesh n) g).γ := by rw [hE]
  have hj : C.E.j = (rowsOf (QuarticField.mesh n) g).j := by rw [hE]
  have htor (u : Bool) := sep_torus_pair T hT hside hz fit hR hb hx u (sep_changed hD hb4)
    hC hK hV₀ hQ₀ hcoef
  choose W hW using htor
  have hphi : sepPhi (Torus.ref D₀) p.coupling p.mass n D = sepPhi C.E P.lam P.mu n D := by
    rw [href,hl,hm]
  simp only [hphi] at hW
  choose M hM hM' using fun u => sepPhi_bounded C.E P.lam P.mu n D (sepParameter P.R hb x u n)
  let F (u : Bool) := sepTest C.E P.lam P.mu n D (sepParameter P.R hb x u n) (M u)
  have hF (u : Bool) : Surface.Reads D (SepSeen P.R n) (F u) :=
    sepTest_reads (hM u) fun i hi => sep_unchanged hb4 hb u hi
  have hu (u : Bool) : M u * (∫ φ, F u ((Periodic.chart p fit).read φ) ∂cutLaw p n s) = (W u).value :=
    (sep_scaled fit (hM u) (hM' u)).trans (hW u).symm
  let d (u : Bool) := (sepGrid Y e (t u)).chart hz
  let L₀ := C.law (ramp P.R hb) hx false
  have hp (u : Bool) : SepPhysical (d u) (sepQuad L₀ (sepFold Y C e)) (sepQuart L₀) :=
    sep_physical Y C e hD hw hzone hb hx hz hl hm hg hγ hj (ht u)
  have hpos := sepQuart_pos (L := L₀) hfree
  let ν := sepCut n (sepJ Y e) (sepQuad L₀ (sepFold Y C e)) (sepQuart L₀)
  let pins (u : Bool) (ω : Fin C.n → ℝ) : QuarticField.Pins D := right (d u).A ω ∘ (d u).layer
  have w := sep_inside hD hn
  let chart : Pair (C.law (ramp P.R hb) hx) T.ε V 0 Q :=
    sepPair (hp := C.prob) (rows := fun _ => regionalRows C.zone C.G.w C.G.C fun _ => C.E)
      (k := C.k (ramp P.R hb) x) (b := fun u => regionalBareParam C.zone C.G.w C.G.C
        (C.k (ramp P.R hb) x u) (C.b (ramp P.R hb) x u) C.beta)
      (pos := fun u => (C.law (ramp P.R hb) hx u).pos) hfree hV hQ
  have hclip : {y : Fin C.n → ℝ | ∀ i, |y i| ≤ T.ε⁻¹} = clip n (Fin C.n) := by rw [hT.step]; rfl
  have hvalue : chart.value = ∫ y, Real.exp (∑ i, C.G.w i *
      (Cartesian.site (C.law (ramp P.R hb) hx true) i (y i) -
        Cartesian.site (C.law (ramp P.R hb) hx false) i (y i))) ∂ν := by
    refine (sepPair_value hfree hV hQ sepLaw_ratio).trans ?_
    rw [hclip]
    rfl
  have hdis (u u' : Bool) (huu : u ≠ u') {i : QuarticField.Site}
      (hi : i ∈ D ∪ QuarticField.exteriorSites D) (z : ↥D) :
      e.symm ((t u').node z.val) ≠ e.symm ((t u).node i) := fun h =>
    sep_apart Y hD (hn.trans (by norm_num)) huu (ht u) (ht u') hi z.property (e.symm.injective h).symm
  have htwo : (∫ ω, F false ((d false).read ω) * F true ((d true).read ω) ∂ν) =
      ∫ ω, sepGiven (d false) (F false) ω * sepGiven (d true) (F true) ω ∂ν :=
    sep_two (sepBond_symm hfree) hpos (d false) (d true) (hp false) (hp true)
      (fun i => by
        rintro ⟨z,h⟩
        exact hdis true false (by decide) (Finset.mem_union_left _ i.property) z h)
      (fun j => by
        rintro ⟨z,h⟩
        exact hdis false true (by decide) (Finset.mem_union_right _ j.property) z h)
      (hF false).1 (hF true).1 (hF false).bound (hF true).bound
  have hc : ∀ᵐ ω ∂ν, ω ∈ clip n (Fin C.n) := sepCut_clip
  refine ⟨⟨chart,W false,W true,Fin C.n → ℝ,inferInstance,ν,sepCut_prob hpos,
    sepPin w fit hκ hd (sep_cover hD hn) (hF false) (hM false).le (pins false) (hu false),
    sepPin w fit hκ hd (sep_cover hD hn) (hF true) (hM true).le (pins true) (hu true),?_⟩⟩
  have h1 : (∫ ω, (∫ y, sepInsert p n (SepSeen P.R n) D (F false) (M false) y
        ∂sepPinned p n (SepSeen P.R n) D (pins false ω)) *
      (∫ y, sepInsert p n (SepSeen P.R n) D (F true) (M true) y
        ∂sepPinned p n (SepSeen P.R n) D (pins true ω)) ∂ν) =
      ∫ ω, M false * M true * (sepGiven (d false) (F false) ω * sepGiven (d true) (F true) ω) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hc] with ω hω
    have ha (u : Bool) : QuarticField.admissible n (pins u ω) := fun j => hω _
    rw [sepPinned_integral w (hF false) (ha false),sepPinned_integral w (hF true) (ha true)]
    change (M false * sepGiven (d false) (F false) ω) * (M true * sepGiven (d true) (F true) ω) = _
    ring
  refine h1.trans ?_
  rw [integral_const_mul,← htwo,← integral_const_mul,hvalue]
  refine integral_congr_ae ?_
  filter_upwards [hc] with ω hω
  rw [sep_split Y C e hD hw hzone htime hb hx ht ω]
  have h2 (u : Bool) : M u * F u ((d u).read ω) =
      sepPhi C.E P.lam P.mu n D (sepParameter P.R hb x u n) ((d u).read ω) :=
    sepTest_clip (hM u) (hM' u _ fun i => hω _)
  calc _ = (M false * F false ((d false).read ω)) * (M true * F true ((d true).read ω)) := by ring
    _ = _ := by rw [h2,h2]; rfl

end Data

end Ordered.Profile.Built
end
