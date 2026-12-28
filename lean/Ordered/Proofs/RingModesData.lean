-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesUnique
public import Ordered.Proofs.RingModesSubtractions
public import Ordered.Proofs.ThermalLoop
public import Ordered.Proofs.Longitude
public import Ordered.Proofs.ThermalSpatial

/-!
# Common longitude and thermal data on one ring family
The sphere weights,
test vectors, volume prefactor, spectral bands and both line subtractions
are fixed by the radius, the counts and the physical couplings.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Module Finset Thermal

/-- Physical inputs at fixed rings. The interaction parameter set carries
a ring label and the time and angle in physical units. -/
structure Model (n : ℕ) (R b : ℝ) where
  rings : 2 ≤ n
  radius : 1 ≤ R
  period : 0 < b
  L : Fin n → ℝ
  d : Fin n → ℝ
  lower : ℝ
  upper : ℝ
  positive : 0 < lower
  bounds : ∀ i, L i ∈ Set.Icc lower upper

abbrev Labels (n : ℕ) (b : ℝ) := Fin n × Set.Ico (0:ℝ) b × Set.Ico (0:ℝ) (2*π)

namespace Model

variable {n : ℕ} {R b : ℝ} (P : Model n R b) (g : Grid b R)

include P in
theorem pos : 0 < R := zero_lt_one.trans_le P.radius

def M := meridianData P.pos P.rings

/-- Under normalized time, angle and area probabilities, the interaction
prefactor is the period times the whole sphere area. -/
def data : Rings (Labels n b) (Fin n) (Radial n) where
  x := probe R
  w := weight R
  L := P.L
  d := P.d
  ring t := t.1
  time t := t.2.1
  angle t := t.2.2
  vol := b * (4*π*R^2)
  a := b * (4*π*R^2) * P.lower
  A := b * (4*π*R^2) * P.upper
  ha := by have := P.pos; have := P.period; have := P.positive; positivity
  coeff i := by
    have := P.pos
    have := P.period
    have hp : 0 ≤ b * (4*π*R^2) := by positivity
    exact ⟨mul_le_mul_of_nonneg_left (P.bounds i).1 hp, mul_le_mul_of_nonneg_left (P.bounds i).2 hp⟩

theorem weights (i : Fin n) : P.data.w i = latitudeCellWeight R n i :=
  (weight_integral P.pos i).symm

theorem time_range (t : Labels n b) : P.data.time t ∈ Set.Ico (0:ℝ) b := t.2.1.property

theorem angle_range (t : Labels n b) : P.data.angle t ∈ Set.Ico (0:ℝ) (2*π) := t.2.2.property

theorem double_range (t : Labels n b) : P.data.double.time t ∈ Set.Ico (0:ℝ) (2*b) :=
  ⟨mul_nonneg (by norm_num) t.2.1.property.1,
    mul_lt_mul_of_pos_left t.2.1.property.2 (by norm_num)⟩

def S := P.data.slice P.M g

theorem double_slice : P.data.double.slice P.M g = P.S g := rfl

def space {B : ℝ} (hB : spatialConstant ≤ B) : Spatial (P.S g).weight B :=
  Spatial.of_grid P.data P.M g P.radius P.rings P.weights hB

abbrev Site (n m : ℕ) := Fin n × Fin m

def enumeration (n : ℕ) (g : Grid b R) : Site n g.m ≃ Sites n g.m :=
  letI : NeZero g.m := ⟨g.hm.ne'⟩
  siteEquiv n g.m

def lineKernel (p : ℤ) (x y : Site n g.m) :=
  letI : NeZero g.m := ⟨g.hm.ne'⟩
  green P.pos P.rings g.e p (enumeration n g x) (enumeration n g y)

theorem line_summable (x y : Site n g.m) :
    Summable (fun p => (P.lineKernel g p x y)^3) := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  exact summable_cube P.pos P.rings g.he _ _

theorem variance (x : Site n g.m) : (P.S g).v x = P.lineKernel g 0 x x :=
  slice_v P.pos P.rings P.data g rfl x

theorem cube (x : Site n g.m) :
    (P.S g).J x = ∑ y, (P.S g).weight y * P.L y.1 *
      ∑' p : ℤ, g.e * P.lineKernel g p x y ^ 3 :=
  slice_J_sites P.pos P.rings P.data g rfl rfl x

theorem cube_line (x : Site n g.m) :
    (P.S g).J x = ∑' p : ℤ, ∑ y, (g.e * (P.S g).weight y) *
      P.L y.1 * P.lineKernel g p x y ^ 3 := by
  rw [cube, Summable.tsum_finsetSum (fun y _ =>
    (P.line_summable g x y).mul_left (g.e * (P.S g).weight y * P.L y.1))]
  refine sum_congr rfl fun y _ => ?_
  rw [tsum_mul_left,tsum_mul_left]; ring

def bareMass (x : Site n g.m) :=
  1 + P.d x.1 - 12 * P.L x.1 * P.lineKernel g 0 x x +
    96 * P.L x.1 * ∑' p : ℤ, ∑ y, (g.e * (P.S g).weight y) *
      P.L y.1 * P.lineKernel g p x y ^ 3

theorem mass_match (x : Site n g.m) :
    P.bareMass g x =
      Longitude.mass ((P.S g).L x) ((P.S g).v x) ((P.S g).J x) ((P.S g).d x) := by
  rw [variance, cube_line, bareMass, Longitude.mass]
  change _ = 1 - 12 * P.L x.1 * _ + 96 * P.L x.1 * _ + P.d x.1
  ring

def mode (α : Index n g.m) (x : Site n g.m) :=
  letI : NeZero g.m := ⟨g.hm.ne'⟩
  vector P.pos P.rings α (enumeration n g x)

def freq (α : Index n g.m) :=
  letI : NeZero g.m := ⟨g.hm.ne'⟩
  frequency P.pos P.rings α

theorem freq_pos (α : Index n g.m) : 0 < P.freq g α := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  exact frequency_pos P.pos P.rings α

theorem volume_site (x : Site n g.m) :
    (P.S g).weight x = (sphere R n g.m).w (enumeration n g x) :=
  slice_weight P.pos P.rings P.data g rfl x

theorem mode_orthogonal (α β : Index n g.m) :
    ∑ x, (P.S g).weight x * P.mode g α x * P.mode g β x = if α = β then 1 else 0 := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  simp only [P.volume_site, mode]
  exact ((enumeration n g).sum_comp (fun x => (sphere R n g.m).w x *
    vector P.pos P.rings α x * vector P.pos P.rings β x)).trans
    (orthogonal P.pos P.rings α β)

theorem mode_complete (x y : Site n g.m) :
    letI : NeZero g.m := ⟨g.hm.ne'⟩
    ∑ α, P.mode g α x * P.mode g α y =
      if x = y then ((P.S g).weight x)⁻¹ else 0 := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  simp only [mode,complete, Mesh.delta, (enumeration n g).injective.eq_iff, P.volume_site]
  by_cases he : x = y <;> simp [he,Ne.symm]

theorem mode_eigen {B : ℝ} (hB : spatialConstant ≤ B)
    (α : Index n g.m) (x : Site n g.m) :
    matAct (P.space g hB).lap (P.mode g α) x =
      (P.freq g α ^ 2 - 1) * P.mode g α x := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  let j := enumeration n g x
  have he := (enumeration n g).sum_comp (fun y =>
    (sphere R n g.m).matrix j y * vector P.pos P.rings α y)
  exact he.trans (((sphere R n g.m).matrix_action _ j).trans (eigen_lap P.pos P.rings α j))

theorem heat_formula {B : ℝ} (hB : spatialConstant ≤ B) (t : ℝ) (x y : Site n g.m) :
    letI : NeZero g.m := ⟨g.hm.ne'⟩
    (P.space g hB).kernel t x y =
      ∑ α, exp (-(t * (P.freq g α ^ 2 - 1))) * P.mode g α x * P.mode g α y := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  exact heat_expansion P.pos P.rings t (enumeration n g x) (enumeration n g y)

theorem source {B : ℝ} (hB : spatialConstant ≤ B) (p : ℤ) (x y : Site n g.m) :
    P.lineKernel g p x y + matAct (P.space g hB).lap (P.lineKernel g p x) y +
      (2 * P.lineKernel g p x y - P.lineKernel g (p+1) x y -
        P.lineKernel g (p-1) x y) / g.e^2 =
    if x = y ∧ p = 0 then (g.e * (P.S g).weight x)⁻¹ else 0 := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  let e := enumeration n g
  let u := green P.pos P.rings g.e p (e x)
  have hl : matAct (P.space g hB).lap (P.lineKernel g p x) y =
      (sphere R n g.m).lap u (e y) :=
    ((enumeration n g).sum_comp (fun z => (sphere R n g.m).matrix (e y) z * u z)).trans
      ((sphere R n g.m).matrix_action u (e y))
  rw [hl]
  have H := green_equation P.pos P.rings g.he p (e x) (e y)
  refine H.trans ?_
  rw [Mesh.delta,P.volume_site]
  by_cases h : x = y
  · subst y
    by_cases hp : p = 0 <;> simp [hp,e,mul_inv_rev,div_eq_mul_inv,mul_comm]
  · have hy : e y ≠ e x := e.injective.ne (Ne.symm h)
    simp [hy,h]

end Model

end Ordered.RingModes
