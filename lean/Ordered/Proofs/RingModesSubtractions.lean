-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesLine
public import Ordered.Proofs.ThermalSpatial
public import Ordered.Proofs.LongitudeModes

/-!
# The slice normalization of the two line counterterms
Synthesis identifies
the real part of the angular average of the complex cube with an actual
volume sum on the physical graph.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Module Finset
open scoped RealInnerProductSpace

variable {R b : ℝ} {n m : ℕ} [NeZero m] (hR : 0 < R) (hn : 2 ≤ n)

def entry (a : ℝ → ℝ) (i j : Fin n) (v : ℝ) :=
  (meridianData hR hn).entry v (fun r => a ((bands hR hn r).freq v)) (probe R i) (probe R j)

theorem synth_spectral (a : ℝ → ℝ) (i j : Fin n) (s t : ZMod m) :
    Cube.synth (basic m) (fun k => entry hR hn a i j (wave m k)) (root m ^ (s-t).val) =
    (spectral hR hn a (i,s) (j,t) : ℂ) := by
  rw [synth_real, spectral_modes]
  rfl

theorem fin_val (j : Fin m) : (ZMod.finEquiv m j).val = j.val := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ _ => rfl

theorem range_sum (f : ZMod m → ℂ) :
    ∑ u : ZMod m, f u = ∑ r ∈ Finset.range m, f r := by
  rw [← (ZMod.finEquiv m).toEquiv.sum_comp f, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := fin_val j
  rw [← he, ZMod.natCast_zmod_val]
  rfl

theorem synth_cube_average (a : ℝ → ℝ) (i j : Fin n) (s : ZMod m) :
    Cube.gridAverage m (fun k => entry hR hn a i j (wave m k)) =
    (∑ t : ZMod m, spectral hR hn a (i,s) (j,t) ^ 3) / (m : ℝ) := by
  let F := fun t : ZMod m =>
    Cube.synth (basic m) (fun k => entry hR hn a i j (wave m k)) (root m ^ t.val) ^ 3
  have h1 : (∑ u : ZMod m, F u) = ∑ r ∈ Finset.range m,
      Cube.synth (basic m) (fun k => entry hR hn a i j (wave m k)) (root m ^ r) ^ 3 := by
    rw [range_sum]
    exact sum_congr rfl fun r hr => by
      unfold F; rw [ZMod.val_natCast_of_lt (mem_range.mp hr)]
  have h2 : (∑ u : ZMod m, F u) =
      ((∑ t : ZMod m, spectral hR hn a (i,s) (j,t) ^ 3 : ℝ) : ℂ) := by
    rw [← (Equiv.subLeft s).sum_comp F, Complex.ofReal_sum]
    apply sum_congr rfl
    intro t _
    simp only [Equiv.subLeft_apply, F, synth_spectral, Complex.ofReal_pow]
  unfold Cube.gridAverage
  rw [← show root m = Complex.exp (2 * π * Complex.I / m) from rfl, ← h1, h2,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

/-- The physical cubic row has ε on the line and δ w_j on the sphere.
The quartic is evaluated at the second ring, exactly as in (rl:line). -/
def cubicRow (e : ℝ) (L : Fin n → ℝ) (x : Sites n m) :=
  ∑ y, (sphere R n m).w y * L y.1 * ∑' p : ℤ, e * green hR hn e p x y ^ 3

theorem row_eq_average (e : ℝ) (he : 0 < e) (L : Fin n → ℝ) (i : Fin n) (s : ZMod m) :
    cubicRow hR hn e L (i,s) =
      2 * π * ∑ j, weight R j * L j *
        ∑' p : ℤ, e * Cube.gridAverage m
          (fun k => entry hR hn (fun ω => line e ω (p*e)) i j (wave m k)) := by
  rw [cubicRow,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  let U (t : ZMod m) (p : ℤ) := e * green hR hn e p (i,s) (j,t) ^ 3
  have hsum (t : ZMod m) : Summable (U t) := (summable_cube hR hn he _ _).mul_left e
  have hav (p : ℤ) : e * Cube.gridAverage m
      (fun k => entry hR hn (fun ω => line e ω (p*e)) i j (wave m k)) =
      (∑ t, U t p) / (m:ℝ) := by
    rw [synth_cube_average hR hn (fun ω => line e ω (p*e)) i j s]
    unfold U green
    rw [← mul_div_assoc, mul_sum]
  simp only [hav]
  rw [tsum_div_const, Summable.tsum_finsetSum (fun t _ => hsum t)]
  change (∑ t, (longitude m * weight R j) * L j * ∑' p, U t p) = _
  rw [← Finset.mul_sum]
  unfold longitude
  ring

variable {T : Type} (G : Rings T (Fin n) (Radial n)) (g : Grid b R)

def siteEquiv (n m : ℕ) [NeZero m] : (Fin n × Fin m) ≃ Sites n m :=
  Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv m).toEquiv

theorem slice_v (hx : G.x = probe R) (x : Fin n × Fin g.m) :
    letI : NeZero g.m := ⟨g.hm.ne'⟩
    (G.slice (meridianData hR hn) g).v x =
      green hR hn g.e 0 (siteEquiv n g.m x) (siteEquiv n g.m x) := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  rw [Rings.slice, hx]
  exact (line_zero hR hn g.e x.1 (ZMod.finEquiv g.m x.2)).symm

theorem slice_J (hx : G.x = probe R) (hw : G.w = weight R) (x : Fin n × Fin g.m) :
    letI : NeZero g.m := ⟨g.hm.ne'⟩
    (G.slice (meridianData hR hn) g).J x =
      cubicRow hR hn g.e G.L (siteEquiv n g.m x) := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  change (meridianData hR hn).gridJ g G.x G.w G.L x.1 = _
  rw [Meridian.gridJ_quadrature, hx, hw]
  exact (row_eq_average hR hn g.e g.he G.L x.1 (ZMod.finEquiv g.m x.2)).symm

theorem slice_weight (hw : G.w = weight R) (x : Fin n × Fin g.m) :
    letI : NeZero g.m := ⟨g.hm.ne'⟩
    (G.slice (meridianData hR hn) g).weight x =
      (sphere R n g.m).w (siteEquiv n g.m x) := by
  change G.w x.1 * (2*π/g.m) = 2*π/g.m * weight R x.1
  rw [hw,mul_comm]

/-- The same contribution with the thermal enumeration of the second vertex. -/
theorem slice_J_sites (hx : G.x = probe R) (hw : G.w = weight R) (x : Fin n × Fin g.m) :
    letI : NeZero g.m := ⟨g.hm.ne'⟩
    let S := G.slice (meridianData hR hn) g
    let e := siteEquiv n g.m
    S.J x = ∑ y, S.weight y * S.L y * ∑' p : ℤ, g.e * green hR hn g.e p (e x) (e y) ^ 3 := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  intro S e
  rw [show S.J x = _ from slice_J hR hn G g hx hw x, cubicRow, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  rw [show S.weight y = _ from slice_weight hR hn G g hw y]
  rfl

end Ordered.RingModes
