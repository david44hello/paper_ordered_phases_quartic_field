-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltTorusFrame
public import Ordered.Proofs.ProfileBuiltDyadicCircle
public import Ordered.Proofs.ProfileBuiltFlatRowsCells

/-! The heat kernel of a cubic torus of any side is a rescaled heat kernel of side one. This gives a heat bound for every side, the limit of small spacing at every point, and the cells of the box. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Thermal ScaleEvolution Charts

section Scale
variable {k m : ℕ} {G : Collars.Grid (Fin k)} {E : Reference}
  {label : Fin k ≃ Collars.Site (2*m)} {ε H : ℝ}

theorem torus_flow {I : Type} [Fintype I] {A B : Mesh I} (hA : A.Valid) {c r : ℝ}
    (hl : ∀ f i, A.lap f i = r * B.lap f i) (hw : ∀ i, (A.w i)⁻¹ = c * (B.w i)⁻¹) (s : ℝ) (i j : I) :
    A.kernel s i j = c * B.kernel (r*s) i j := by
  let u (t : ℝ) (z : I) := c * B.flow (r*t) (B.delta i) z
  have hu : ∀ t z, HasDerivAt (fun a => u a z) (-A.lap (u t) z) t := by
    intro t z
    have h1 := ((B.flow_deriv (B.delta i) (r*t) z).scomp t ((hasDerivAt_id' t).const_mul r)).const_mul c
    refine h1.congr_deriv ?_
    rw [hl]
    change c * (r*1 * -B.lap (B.flow (r*t) (B.delta i)) z) =
      -(r * B.lap (fun z => c * B.flow (r*t) (B.delta i) z) z)
    rw [Mesh.lap_scale]
    ring
  have h0 : u 0 = A.delta i := by
    funext z
    simp only [u,mul_zero,B.flow_zero,Mesh.delta]
    by_cases hz : z = i
    · rw [ite_eq_left hz,ite_eq_left hz,hw]
    · rw [ite_eq_right hz,ite_eq_right hz,mul_zero]
  have hs := hA.flow_unique u hu s j
  rw [h0] at hs
  exact hs.symm

variable (T : CubicTorus G E m label ε) [NeZero (2*m)]
include T

theorem torus_kernel (hH : 0 < H) (hs : ((2*m:ℕ):ℝ)*ε = H) (s : ℝ) (i j : Fin k) :
    (Dyadic.mesh G label ε).kernel s i j = (H⁻¹)^3 *
      Rectangular.kernel (ε/H) ((H⁻¹)^2*s) (Dyadic.place label j) (Dyadic.place label i) ∧
    Rectangular.kernel (ε/H) ((H⁻¹)^2*s) (Dyadic.place label j) (Dyadic.place label i) =
      (Dyadic.mesh (cubes_torus T.two (div_pos T.step hH) label).choose label (ε/H)).kernel
        ((H⁻¹)^2*s) i j := by
  have he := T.step
  have h1 : ((2*m:ℕ):ℝ)*(ε/H) = 1 := by rw [← mul_div_assoc,hs,div_self hH.ne']
  let T' := (cubes_torus T.two (div_pos he hH) label).choose_spec
  have hh := (Dyadic.heat T' h1.ge).1 ((H⁻¹)^2*s) i j
  refine ⟨?_,hh.symm⟩
  rw [← hh]
  refine torus_flow (Dyadic.valid T) (fun f i => ?_) (fun i => ?_) s i j
  · unfold Mesh.lap
    change (∑ j, (if Near (label i) (label j) then ε else 0) * (f i - f j)) / G.w i = (H⁻¹)^2 *
      ((∑ j, (if Near (label i) (label j) then ε/H else 0) * (f i - f j)) /
        (cubes_torus T.two (div_pos he hH) label).choose.w i)
    rw [T.volume,T'.volume]
    have e : ∑ j, (if Near (label i) (label j) then ε/H else 0) * (f i - f j) =
        H⁻¹ * ∑ j, (if Near (label i) (label j) then ε else 0) * (f i - f j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [e]
    field_simp
  · change (G.w i)⁻¹ = (H⁻¹)^3 * ((cubes_torus T.two (div_pos he hH) label).choose.w i)⁻¹
    rw [T.volume,T'.volume]
    field_simp

/-- A constant which bounds the heat kernel for a fixed side. -/
def torusHeat (H : ℝ) : ℝ := (4*16*512)*(1+(H⁻¹)^3)

omit T in
theorem torusHeat_pos (hH : 0 < H) : 0 < torusHeat H := by unfold torusHeat; positivity

theorem torus_bound (hH : 0 < H) (hs : ((2*m:ℕ):ℝ)*ε = H) {s : ℝ} (h0 : 0 < s) (i j : Fin k) :
    (Dyadic.mesh G label ε).kernel s i j ≤ torusHeat H * (1 + s^(-(3:ℝ)/2)) := by
  have h1 : ((2*m:ℕ):ℝ)*(ε/H) = 1 := by rw [← mul_div_assoc,hs,div_self hH.ne']
  let T' := (cubes_torus T.two (div_pos T.step hH) label).choose_spec
  obtain ⟨e1,e2⟩ := torus_kernel T hH hs s i j
  rw [e1,e2]
  have h2 : 0 < (H⁻¹)^2*s := by positivity
  have h3 := (Dyadic.heat T' h1.ge).2.heat_bound ((H⁻¹)^2*s) h2 i j
  have h4 : ((H⁻¹)^2*s)^(-(3:ℝ)/2) = H^3 * s^(-(3:ℝ)/2) := by
    rw [Real.mul_rpow (by positivity) h0.le,← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    rw [show ((2:ℕ):ℝ)*(-(3:ℝ)/2) = -3 by norm_num,Real.rpow_neg (by positivity),
      Real.inv_rpow hH.le,inv_inv]
    norm_cast
  rw [h4] at h3
  have h5 : 0 ≤ s^(-(3:ℝ)/2) := Real.rpow_nonneg h0.le _
  have h6 : 0 ≤ (H⁻¹)^3 := by positivity
  calc _ ≤ (H⁻¹)^3 * ((4*16*512)*(1+H^3*s^(-(3:ℝ)/2))) := mul_le_mul_of_nonneg_left h3 h6
    _ = (4*16*512)*((H⁻¹)^3 + s^(-(3:ℝ)/2)) := by field_simp
    _ ≤ _ := by
      unfold torusHeat
      nlinarith [mul_nonneg h6 h5]

theorem torus_semigroup (hH : 0 < H) (hs : ((2*m:ℕ):ℝ)*ε = H) :
    MarkovHeatSemigroup (Dyadic.mesh G label ε).w (Dyadic.mesh G label ε).matrix
      (Dyadic.mesh G label ε).kernel (torusHeat H) := by
  have hG := Dyadic.valid T
  exact ⟨hG.pos,hG.graph,torusHeat_pos hH,(Dyadic.mesh G label ε).kernel_zero,
    fun _ ht => hG.kernel_nn ht,fun t _ => hG.kernel_symm t,fun t _ => hG.kernel_mass t,
    fun s _ t _ => hG.kernel_semi s t,hG.kernel_deriv,fun s h0 i j => torus_bound T hH hs h0 i j⟩

end Scale

/-- The box of side H with one corner at the origin. -/
def torusBox (H : ℝ) : Measure Flat.X := volume.restrict (univ.pi fun _ => Ico 0 H)

instance torusBox_finite (H : ℝ) : IsFiniteMeasure (torusBox H) := by
  refine ⟨?_⟩
  rw [torusBox,Measure.restrict_apply_univ,Real.volume_pi_Ico]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

namespace TorusAt
variable {H : ℝ} (X : TorusAt H)

def site (x : Flat.X) : Fin X.k := X.label.symm fun d => ((Flat.cell X.ε x d : ℤ) : ZMod (2*X.m))

/-- Every site is one half open cube of the box. -/
def cells : Cells (torusBox H) (Dyadic.mesh X.G X.label X.ε) where
  site := X.site
  density _ := 1
  measurable i := by
    have h : {x | X.site x = i} = Flat.cell X.ε ⁻¹'
        {z | X.label.symm (fun d => ((z d : ℤ) : ZMod (2*X.m))) = i} := rfl
    rw [h]
    exact Flat.cell_measurable X.ε (Set.to_countable _).measurableSet
  mass i := by
    have hz := Dyadic.nonzero X.cubic
    have he := X.cubic.step
    have hN : (0:ℝ) < ((2*X.m:ℕ):ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    let z : Flat.Z := fun d => ((X.label i d).val : ℤ)
    have hs : {x | X.site x = i} ∩ (univ.pi fun _ => Ico 0 H) = Flat.cell X.ε ⁻¹' {z} := by
      ext x
      simp only [mem_inter_iff,mem_ofPred_eq,mem_preimage,mem_singleton_iff,mem_univ_pi]
      have hb (d : Fin 3) : x d ∈ Ico 0 H ↔ 0 ≤ Flat.cell X.ε x d ∧ Flat.cell X.ε x d < (2*X.m:ℕ) := by
        change _ ↔ 0 ≤ ⌊x d/X.ε⌋ ∧ ⌊x d/X.ε⌋ < _
        rw [Int.floor_nonneg,Int.floor_lt,le_div_iff₀ he,zero_mul,div_lt_iff₀ he]
        have := X.side
        push_cast at this ⊢
        rw [this]
        rfl
      have hv (d : Fin 3) (h : 0 ≤ Flat.cell X.ε x d ∧ Flat.cell X.ε x d < (2*X.m:ℕ)) :
          ((Flat.cell X.ε x d : ℤ) : ZMod (2*X.m)) = X.label i d ↔ Flat.cell X.ε x d = z d := by
        obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le h.1
        rw [hn] at h ⊢
        have hn' : n < 2*X.m := by exact_mod_cast h.2
        simp only [z,Int.cast_natCast]
        constructor
        · intro h1
          rw [← h1,ZMod.val_natCast_of_lt hn']
        · intro h1
          have h2 : n = (X.label i d).val := by exact_mod_cast h1
          rw [h2,ZMod.natCast_zmod_val]
      constructor
      · rintro ⟨h1,h2⟩
        have h3 := (Equiv.symm_apply_eq _).mp h1
        funext d
        exact (hv d ((hb d).mp (h2 d))).mp (congrFun h3 d)
      · intro h1
        have h2 (d : Fin 3) : 0 ≤ Flat.cell X.ε x d ∧ Flat.cell X.ε x d < (2*X.m:ℕ) := by
          rw [h1]
          refine ⟨Int.natCast_nonneg _,?_⟩
          change ((X.label i d).val : ℤ) < ((2*X.m:ℕ) : ℤ)
          exact_mod_cast ZMod.val_lt (X.label i d)
        exact ⟨(Equiv.symm_apply_eq _).mpr (funext fun d => (hv d (h2 d)).mpr (congrFun h1 d)),
          fun d => (hb d).mpr (h2 d)⟩
    have hm : MeasurableSet (univ.pi fun _ : Fin 3 => Ico (0:ℝ) H) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    change X.G.w i = 1 * (torusBox H).real {x | X.site x = i}
    rw [torusBox,measureReal_restrict_apply' hm,hs,Flat.cell_volume he,X.cubic.volume,one_mul]

end TorusAt

end Ordered.Profile.Built
end
