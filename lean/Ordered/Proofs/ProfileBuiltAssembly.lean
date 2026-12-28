-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlat
public import Ordered.Proofs.ProfileBuiltRing
public import Ordered.Proofs.ProfileBuiltCollarBound
public import Ordered.Proofs.ProfileBuiltMatch

/-! Assemble the pressure comparison at all large radii. The budget is
chosen from the collar bound and the pinned estimate before the radius. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular

variable {p : Parameters}

/-- The flat limits, with the two properties used later. -/
theorem exists_cubes (p : Parameters) (T₀ : ScaleEvolution.Calculus) :
    ∃ Q : CubeLimits p.coupling p.mass, FlatRows Q.h Q.tri ∧
      ∀ N n : ℕ, ∃ T : Torus ((Q.approximation (2^N) (by positivity) 1 one_pos).D n),
        Dyadic T (n+1) := by
  obtain ⟨P,h,tri,W,hh,ht,hP,hf,hr,hT⟩ := exists_approximation p.positive p.mass T₀
  exact ⟨⟨P,h,tri,hh,ht,hP,W,p.positive,fun a ha H hH n _ =>
    cubes_at p.positive p.mass hf ha hH n⟩,hr,hT⟩

/-- Everything in the ring data except the choice of the budget. -/
theorem exists_data {g : ℝ} {B : Budget} (hB : withConstants B = B) (hg : g ≤ B.grid)
    (hκ : ∀ {R b : ℝ} (K : Kernel R B) (hb : 0 < b), 8 ≤ R → 4 ≤ b →
      ∀ {v : E} (e : Motion.Axes v) (L : Lattices p.coupling p.mass) (N : ℕ), 16*R ≤ (2:ℝ)^N →
      ∀ {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) (n₀ : ℕ) (c : ℝ)
        (P : Cubes L (show (0:ℝ) < 2^N by positivity)), (∀ i, Dyadic (P.T i) (i+n₀+1)) →
      ∀ (Y : ∀ i, (metric K p.positive p.mass).Folded e (factor (metric K p.positive p.mass)) (i+n₀+1) c)
        (C : ℕ → Cartesian R p.coupling p.mass),
        (∀ i, FoldedLaw (metric K p.positive p.mass) e (Y i) (C i)) →
        (∀ v, ∃ X : ℕ → Law, Law.Matched X (fun i => (C i).law (ramp R hb) (ha i) v)) →
        ∃ V M D : ℝ, 0 ≤ M ∧
          BufferInput B P (zero_lt_one.trans_le K.K.hR) hb ha C V M D)
    (hcollar : ∀ (R : ℝ) (K : Kernel R B), 8 ≤ R → ∀ (n : ℕ) (hn : 2 ≤ n),
      ∃ lower : ℕ, ∀ j ≥ lower, ∀ x ∈ Icc (1:ℝ) 5, ∃ d c : ℝ, c ≤ g ∧
        Nonempty ((graph K hn p.positive p.mass j).Data
          (ramp R (by norm_num : (0:ℝ) < 4)) x d c))
    (laws : Thermal.Laws) (L : Lattices p.coupling p.mass) (hL : FlatRows L.h L.tri)
    (hT : ∀ N n : ℕ, ∃ T : Torus (cubeGrid L (show (0:ℝ) < 2^N by positivity) n), Dyadic T (n+1))
    {R : ℝ} (hR : 8 ≤ R) (cylinder : Cylinder R) {v : E} (e : Motion.Axes v) :
    ∃ (D : ℕ → Traces) (A : Annular.Data B L p.positive R 4 D cylinder),
      Tendsto A.count atTop atTop := by
  have two (i : ℕ) : 2 ≤ i+2 := Nat.le_add_left _ _
  choose D hD using fun i => exists_traces (cylinder.forBudget B hB) (two i) p.positive p.mass laws
  choose lower hlow using fun i => hcollar R (cylinder.forBudget B hB) hR (i+2) (two i)
  refine ⟨D,⟨hB,by norm_num,fun i => i+2,two,hD,lower,?_⟩,tendsto_add_atTop_nat 2⟩
  intro N hlo _ φ hφ a ha x hx hax m hm hm'
  choose Q hQ using fun i => ring_conformal (cylinder.forBudget B hB) (two (φ i)) p.positive p.mass (m i)
  choose d c hc hin using fun i => hlow (φ i) (m i) (hm i) (a i) (ha i)
  let Z : Grids B R p.coupling (by norm_num : (0:ℝ) < 4) a :=
    ⟨fun i => graph (cylinder.forBudget B hB) (two (φ i)) p.positive p.mass (m i),Q,d,c,fun i => (hc i).trans hg,
      fun i => (hin i).some⟩
  have hn : Tendsto (fun i => φ i+2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp hφ.tendsto_atTop
  have hmatch := exists_match hB cylinder p.positive e (by norm_num) (le_refl (4:ℝ)) hR
    (fun i => two (φ i)) hn hm' ha hx hax Z (fun _ => rfl) hQ
  obtain ⟨n₀,c₀,Y,C,hC,hM⟩ := hmatch
  have hrows := shift_limit hB cylinder p.positive e (by norm_num) (le_refl (4:ℝ)) hR
    (fun i => two (φ i)) hn hm' ha hx hax Z (fun _ => rfl) hQ L hL Y C hC hM
  have hcubes := dyadic_cubes p.positive L N (hT N) n₀
  obtain ⟨P,hP⟩ := hcubes
  have hbuffer := hκ (cylinder.forBudget B hB) (by norm_num) hR (le_refl (4:ℝ)) e L N hlo ha n₀ c₀ P
    (fun i => (hP i).2) Y C hC (fun v => ⟨_,hM v⟩)
  obtain ⟨V,M,U,hM₀,hsep⟩ := hbuffer
  exact ⟨Z,P,fun _ => rfl,⟨⟨C,hM,hrows,V,M,U,hM₀,hsep⟩⟩⟩

theorem exists_built (hz : p.field = 0) (surface : Surface.Inputs p) (laws : Thermal.Laws)
    (E₀ : CylinderData.Elliptic) (T₀ : ScaleEvolution.Calculus) :
    CylinderData.Built p laws E₀ := by
  obtain ⟨Q,hr,hT⟩ := exists_cubes p T₀
  obtain ⟨g,hg⟩ := collar_inputs p.positive p.mass T₀ (by norm_num : (0:ℝ) < 4)
  obtain ⟨κ,hκ,hsep⟩ := separation hz surface
  let J₀ : Budget := ⟨g,0,0,0,κ,boxBudget (1/4),hκ⟩
  refine ⟨Q,J₀,4,?_⟩
  filter_upwards [eventually_ge_atTop (8:ℝ)] with R h8
  intro hR v a c _
  obtain ⟨D,A,hA⟩ := exists_data (B := withConstants J₀) (calibrated J₀) (le_refl g)
    (hsep _ rfl le_rfl) (hg _ (calibrated J₀)) laws (Q.lattices laws.prediction laws.signed)
    hr hT h8 ⟨E₀ R hR⟩ a
  exact ⟨⟨D,A,hA⟩⟩

end Ordered.Profile.Built
end
