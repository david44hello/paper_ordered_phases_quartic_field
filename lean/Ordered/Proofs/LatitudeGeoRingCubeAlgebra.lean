-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingCubeTime
public import Ordered.Proofs.RingModesPhysicalClock

/-! Write the line cube on one ring grid as a row over the grid and the time images, and split the transformed residual into four terms without any bound on it. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (g : Grid b R) [NeZero g.N]

/-- The images of the line kernel between two sites of the periodic grid. -/
def wrap (y z : IndexAt n g) (m : ℤ) : ℝ := Winding.image (P.H g) y z m

theorem wrap_nonneg (y z : IndexAt n g) (m : ℤ) : 0 ≤ P.wrap g y z m := Winding.image_nn _ _ _ _

theorem wrap_sum (y z : IndexAt n g) :
    HasSum (P.wrap g y z) (freeResolvent (P.time g) 1 y z) :=
  LineWalk.image_sum g.he (P.space g (le_refl spatialConstant)).heat y z

theorem wrap_cube (y z : IndexAt n g) : Summable (fun m => P.wrap g y z m ^ 3) :=
  (cube_tsum_sub_tsum_cube_le 0 (P.wrap_nonneg g y z) (P.wrap_sum g y z).summable).1

theorem line_row (y : IndexAt n g) :
    P.Jg g unitWeight y.2.1 0 = ∑ z, P.volumeCell g z * ∑' m, P.wrap g y z m ^ 3 := by
  have h := Winding.weighted (P.H g) (K := 1) (k := fun _ => 1) (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun _ => rfl) y (fun z => (P.wrap_sum g y z).summable)
  simp only [mul_one] at h
  rw [P.Jg_line g unitWeight y.2 0]
  simp only [unitWeight,mul_one]
  exact h

theorem variance_wrap (y : IndexAt n g) : (P.S g).v y.2 = P.wrap g y y 0 := by
  rw [P.variance,← P.line_eq,wrap,Winding.image,Winding.self]
  simp

/-- The nearest image in the volume of the second point. -/
def near (f : IndexAt n g → ℝ) (y z : IndexAt n g) := P.wrap g y z 0 / f z

def beyond (y z : IndexAt n g) := ∑' m : ℤ, if m = 0 then 0 else P.wrap g y z m ^ 3

theorem cube_split {f : IndexAt n g → ℝ} (hf : ∀ i, 0 < f i) (C : IndexAt n g → IndexAt n g → ℝ)
    (y : IndexAt n g) :
    P.Jg g unitWeight y.2.1 0 - ((P.native g).change f).row C 1 y =
      (((P.native g).change f).row (P.near g f) 1 y - ((P.native g).change f).row C 1 y) +
      ∑ z, ((P.native g).change f).w z * (P.beyond g y z / f z ^ 3) := by
  have h : P.Jg g unitWeight y.2.1 0 = ((P.native g).change f).row (P.near g f) 1 y +
      ∑ z, ((P.native g).change f).w z * (P.beyond g y z / f z ^ 3) := by
    rw [P.line_row,Charts.Mesh.row,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hz := hf z
    rw [(P.wrap_cube g y z).tsum_eq_add_tsum_ite 0]
    change P.volumeCell g z * (_ + P.beyond g y z) =
      f z ^ 3 * P.volumeCell g z * 1 * (P.wrap g y z 0 / f z) ^ 3 +
        f z ^ 3 * P.volumeCell g z * (P.beyond g y z / f z ^ 3)
    field_simp
  rw [h]
  ring

section Residual
open Profile.Annular Pressure ScaleEvolution

variable {L : ℝ} {B : Profile.Budget} (K : Profile.Kernel R B) {lam : ℝ}
    (hl : 0 < lam) (mu : ℝ)
    (H : Model n R (Collars.period R)) (r : Grid (Collars.period R) R) [NeZero r.N]
    (F : Clock r L) (hr : 2 ≤ r.N)

/-- The resolvent of the transformed grid. -/
def warped : IndexAt n r → IndexAt n r → ℝ :=
  ((H.native_valid r hr (period_one K.K.hR)).change F.pos).C

def strength : IndexAt n r → ℝ := Conformal.coupling F.factor (coefficient (variableMass K hl mu) r)

theorem residual_split (y : IndexAt n r) :
    let k := strength K hl mu r F
    let G := (H.native r).change F.factor
    let C := warped K H r F hr
    physicalResidual K hl mu H r F hr y =
      (H.native r).pot F.factor y - 1 + (variableMass K hl mu).d (timeAt r y) / F.factor y ^ 2 +
      12 * k y * (C y y - H.near r F.factor y y) +
      96 * (k y ^ 2 * (H.Jg r unitWeight y.2.1 0 - G.row C 1 y) + k y * G.increment C k y) := by
  intro k G C
  let V := variableMass K hl mu
  let q := V.a.k (timeAt r y)
  let J := H.Jg r unitWeight y.2.1 0
  have hf := F.pos y
  have hk : k y = q / F.factor y := rfl
  have hm : H.fixedMass V false r y =
      1 - 12*q*(H.S r).v y.2 + 96*q*(q*J) + V.d (timeAt r y) := by
    simp only [fixedMass,Longitude.mass,profileGrid,Bool.false_eq_true,ite_false,q,J]
  have hs := G.split_bracket C k y J
  rw [Charts.Physical.bracket] at hs
  rw [← hs]
  change (H.native r).pot F.factor y + (H.fixedMass V false r y - 1)/F.factor y^2 - 1 +
    12*k y*C y y - 96*k y*G.row C k y = _
  rw [hm,near,← H.variance_wrap r y,hk]
  field_simp
  ring

theorem strength_range (y : IndexAt n r) :
    0 ≤ strength K hl mu r F y ∧ strength K hl mu r F y ≤ lam*5 := by
  have hf := (F.range y.1).1
  have h0 := (variableMass K hl mu).a.nonneg (timeAt r y)
  have h1 := (variableMass K hl mu).a.upper (timeAt r y)
  exact ⟨div_nonneg h0 (zero_le_one.trans hf),(div_le_self h0 hf).trans h1⟩

/-- A bound on the residual from bounds on its four terms. -/
theorem cube_residual_bound {v c₁ c₂ c₃ : ℝ} (y : IndexAt n r)
    (hv : |(H.native r).pot F.factor y| ≤ v)
    (h₁ : |warped K H r F hr y y - H.near r F.factor y y| ≤ c₁)
    (h₂ : |H.Jg r unitWeight y.2.1 0 -
      ((H.native r).change F.factor).row (warped K H r F hr) 1 y| ≤ c₂)
    (h₃ : |((H.native r).change F.factor).increment (warped K H r F hr)
      (strength K hl mu r F) y| ≤ c₃) :
    |physicalResidual K hl mu H r F hr y| ≤ v + 1 + (variableMass K hl mu).D +
      12*(lam*5)*c₁ + 96*((lam*5)^2*c₂ + lam*5*c₃) := by
  have h := residual_split K hl mu H r F hr y
  dsimp only at h
  rw [h]
  obtain ⟨hk0,hk1⟩ := strength_range K hl mu r F y
  have hd : |(variableMass K hl mu).d (timeAt r y) / F.factor y ^ 2| ≤ (variableMass K hl mu).D := by
    rw [abs_div,abs_of_pos (pow_pos (F.pos y) 2)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ (F.range y.1).1)).trans
      ((variableMass K hl mu).residual _)
  generalize strength K hl mu r F y = k at *
  have e₁ : |12*k*(warped K H r F hr y y - H.near r F.factor y y)| ≤ 12*(lam*5)*c₁ := by
    rw [abs_mul,abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) h₁ (abs_nonneg _) (by positivity)
  have e₂ := mul_le_mul (pow_le_pow_left₀ hk0 hk1 2) h₂ (abs_nonneg _) (by positivity)
  have e₃ := mul_le_mul hk1 h₃ (abs_nonneg _) (by positivity)
  rw [← abs_of_nonneg (sq_nonneg k),← abs_mul] at e₂
  nth_rewrite 1 [← abs_of_nonneg hk0] at e₃
  rw [← abs_mul] at e₃
  rw [abs_le] at *
  constructor <;> linarith [hv.1,hv.2,hd.1,hd.2,e₁.1,e₁.2,e₂.1,e₂.2,e₃.1,e₃.2]

end Residual
end Ordered.RingModes.Model
end
