-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoFoldRound

/-! The folded cubic mesh exists at every mesh count, with one volume constant. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  (n : ℕ)

abbrev Spots := {z : Site // lattice n z ∈ P.shell}

theorem spots_finite : Finite (P.Spots n) := by
  have hh := mesh_pos n
  obtain ⟨N,hN⟩ := exists_nat_ge (5*P.R/mesh n)
  change Finite ↥{z : Site | lattice n z ∈ P.shell}
  refine Set.finite_coe_iff.mpr
    (Set.Finite.subset (Set.finite_Icc (fun _ : Fin 3 => -(N:ℤ)) (fun _ => (N:ℤ))) ?_)
  intro z hz
  have hk (k : Fin 3) : |z k| ≤ (N:ℤ) := by
    have h1 := (fold_axis_le (lattice n z) k).trans hz.2
    rw [fold_lattice_apply,abs_mul,abs_of_pos hh,mul_comm,← le_div_iff₀ hh] at h1
    exact_mod_cast h1.trans hN
  exact ⟨fun k => (abs_le.mp (hk k)).1,fun k => (abs_le.mp (hk k)).2⟩

instance : Fintype (P.Spots n) := @Fintype.ofFinite _ (P.spots_finite n)

/-- Position and copy of the label of a point. -/
def spot (x : Coordinates) : P.Spots n × Bool :=
  (⟨P.snap n (P.place a x),P.snap_mem n (P.fold_place_mem a x)⟩,P.arc x)

theorem spot_set (i : P.Spots n × Bool) : {x | P.spot a n x = i} =
    {x | P.arc x = i.2} ∩ P.place a ⁻¹' (P.snap n ⁻¹' {i.1.val}) := by
  ext x
  simp only [spot,mem_ofPred_eq,Prod.ext_iff,Subtype.ext_iff,mem_inter_iff,mem_preimage,
    mem_singleton_iff]
  exact and_comm

theorem spot_measurable (i : P.Spots n × Bool) : MeasurableSet {x | P.spot a n x = i} := by
  rw [P.spot_set]
  exact (measurableSet_eq_fun P.fold_arc_measurable measurable_const).inter
    ((P.snap_measurable n (measurableSet_singleton _)).preimage (P.place_measurable a))

def linked (F : Factor P) (i j : P.Spots n × Bool) : ℝ :=
  if i.2 = j.2 then
    if adj i.1.val j.1.val then mesh n *
      √(P.conformal F i.2 (lattice n i.1) * P.conformal F j.2 (lattice n j.1)) else 0
  else if i.1.val = j.1.val ∧ ∃ z, adj i.1.val z ∧ lattice n z ∉ P.shell then mesh n else 0

theorem linked_symm (F : Factor P) (i j : P.Spots n × Bool) :
    P.linked n F j i = P.linked n F i j := by
  unfold linked
  by_cases h : i.2 = j.2
  · rw [ite_eq_left h,ite_eq_left h.symm,mul_comm (P.conformal F j.2 _)]
    exact ite_congr (propext ⟨adj_symm,adj_symm⟩) (fun _ => rfl) (fun _ => rfl)
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
    refine ite_congr (propext ⟨?_,?_⟩) (fun _ => rfl) (fun _ => rfl)
    all_goals
      rintro ⟨h1,h2⟩
      exact ⟨h1.symm,h1 ▸ h2⟩

theorem linked_nonneg (F : Factor P) (i j : P.Spots n × Bool) : 0 ≤ P.linked n F i j := by
  have := (mesh_pos n).le
  unfold linked
  split_ifs <;> positivity

/-- A ball of radius one quarter mesh in the rounding cell and in the annulus. -/
theorem inner_ball (w : P.Spots n) : ∃ c : E, ∀ z ∈ Metric.ball c (mesh n/4),
    z ∈ P.shell ∧ P.snap n z = w.val := by
  let l := lattice n w.val
  have hr := P.radius_pos
  have hh := mesh_pos n
  have hu := fold_mesh_half n
  have hR := P.hR
  have hl : P.R ≤ ‖l‖ := w.property.1
  have hl' : ‖l‖ ≤ 5*P.R := w.property.2
  have hn : 0 < ‖l‖ := hr.trans_le hl
  let s := mesh n/4/‖l‖
  have hs : s*‖l‖ = mesh n/4 := div_mul_cancel₀ _ hn.ne'
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hn).mpr (by linarith)
  have key (c : E) (hc : ‖c - l‖ = mesh n/4) (hb : ‖c‖ ∈ Icc (P.R+mesh n/4) (5*P.R-mesh n/4)) :
      ∀ z ∈ Metric.ball c (mesh n/4), z ∈ P.shell ∧ P.snap n z = w.val := by
    intro z hz
    rw [Metric.mem_ball,dist_eq_norm] at hz
    constructor
    · obtain ⟨h1,h2⟩ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hz.le)
      exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
    · refine P.snap_eq n w.property (rounded_ball n ?_)
      have := norm_sub_le_norm_sub_add_norm_sub z c l
      change ‖z - l‖ < _
      linarith
  by_cases h : ‖l‖ ≤ 3*P.R
  · refine ⟨(1+s) • l,key _ ?_ ?_⟩
    · rw [show (1+s) • l - l = s • l by module,norm_smul,Real.norm_of_nonneg hs0.le,hs]
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),add_mul,hs,one_mul]
      exact ⟨by linarith,by linarith⟩
  · refine ⟨(1-s) • l,key _ ?_ ?_⟩
    · rw [show (1-s) • l - l = -(s • l) by module,norm_neg,norm_smul,Real.norm_of_nonneg hs0.le,hs]
    · rw [norm_smul,Real.norm_of_nonneg (by linarith),sub_mul,hs,one_mul]
      exact ⟨by linarith,by linarith⟩

theorem fold_ball_volume (c : E) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (Metric.ball c s) = s^3 * (π*4/3) := by
  rw [measureReal_def,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hs,ENNReal.toReal_ofReal (by positivity)]

local notation "ν" => P.coordMeasure (P.smoothFactor ℓ hℓ hT)

theorem spot_lower (i : P.Spots n × Bool) :
    mesh n ^ 3 ≤ 10^6 * (ν).real {x | P.spot a n x = i} := by
  obtain ⟨c,hc⟩ := P.inner_ball n i.1
  have hh := mesh_pos n
  have h := P.fold_mass_lower a hℓ hT i.2 (Metric.isOpen_ball (x := c) (ε := mesh n/4)).measurableSet
    fun z hz => (hc z hz).1
  rw [fold_ball_volume c (by positivity)] at h
  have hm : (ν).real ({x | P.arc x = i.2} ∩ P.place a ⁻¹' Metric.ball c (mesh n/4)) ≤
      (ν).real {x | P.spot a n x = i} := by
    refine measureReal_mono ?_
    rw [P.spot_set]
    exact inter_subset_inter_right _ fun x hx => (hc _ hx).2
  have hp : 0 < mesh n^3 := by positivity
  nlinarith [pi_gt_three]

theorem spot_upper (i : P.Spots n × Bool) :
    (ν).real {x | P.spot a n x = i} ≤ 10^6 * mesh n ^ 3 := by
  have hh := mesh_pos n
  have h := P.fold_mass_upper a hℓ hT i.2
    (Metric.isOpen_ball (x := lattice n i.1) (ε := 9/4*mesh n)).measurableSet measure_ball_lt_top.ne
  rw [fold_ball_volume _ (by positivity)] at h
  have hm : (ν).real {x | P.spot a n x = i} ≤
      (ν).real ({x | P.arc x = i.2} ∩ P.place a ⁻¹' Metric.ball (lattice n i.1) (9/4*mesh n)) := by
    refine measureReal_mono ?_
    rw [P.spot_set]
    refine inter_subset_inter_right _ fun x hx => ?_
    have h1 := P.snap_near n (P.fold_place_mem a x)
    rw [show P.snap n (P.place a x) = i.1.val from hx] at h1
    rw [mem_preimage,Metric.mem_ball,dist_eq_norm]
    linarith
  have hp : 0 < mesh n^3 := by positivity
  nlinarith [pi_lt_d2]

/-- The mesh of cells and conductances. -/
def foldedMesh : Mesh (P.Spots n × Bool) where
  w i := (ν).real {x | P.spot a n x = i}
  c := P.linked n (P.smoothFactor ℓ hℓ hT)

/-- The cells on both copies form the folded graph. -/
def foldedGraph : P.Folded a (P.smoothFactor ℓ hℓ hT) n (10^6) where
  I := P.Spots n × Bool
  G := P.foldedMesh a hℓ hT n
  valid := ⟨fun i => by
      have h := P.spot_lower a hℓ hT n i
      have hp : 0 < mesh n^3 := pow_pos (mesh_pos n) 3
      change 0 < (ν).real _
      linarith,
    P.linked_symm n _,P.linked_nonneg n _⟩
  cells := ⟨P.spot a n,fun _ => 1,P.spot_measurable a n,fun _ => (one_mul _).symm⟩
  exact _ := rfl
  site i := i.1.val
  copy i := i.2
  inj _ _ h := Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  member z b := ⟨by rintro ⟨i,rfl,-⟩; exact i.1.property,fun h => ⟨(⟨z,h⟩,b),rfl,rfl⟩⟩
  near x := P.snap_near n (P.fold_place_mem a x)
  side _ := rfl
  lower := P.spot_lower a hℓ hT n
  upper := P.spot_upper a hℓ hT n
  same _ _ h := ite_eq_left h
  cross _ _ h := ite_eq_right h
  whole i hi := by
    filter_upwards [P.fold_push_ae a (P.smoothFactor ℓ hℓ hT) (rounded_ae n)] with x hx
    have hz := P.fold_place_mem a x
    rw [← hx]
    change P.spot a n x = i ↔ _
    constructor
    · intro h
      have h1 : P.snap n (P.place a x) = i.1.val := congrArg (fun j => j.1.val) h
      refine ⟨congrArg Prod.snd h,?_⟩
      rw [← h1]
      exact (P.snap_inner n hz (by rw [h1]; exact hi)).symm
    · rintro ⟨h1,h2⟩
      exact Prod.ext (Subtype.ext (P.snap_eq n i.1.property h2)) h1

end Ordered.Charts.Physical
end
