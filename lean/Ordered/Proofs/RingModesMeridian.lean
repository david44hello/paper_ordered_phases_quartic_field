-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatEdges
public import Ordered.Proofs.ChartsEnergy
public import Ordered.Proofs.LongitudeMatrix
public import Ordered.Proofs.LongitudeSpectrum

/-!
# The actual meridian pencil in orthonormal coordinates
Section 9 of the paper.
Conjugate the meridian Laplacian by sqrt(w), keeping the mass one.
The latitude evaluation vector carries the angular factor 1/sqrt(2π).
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Module
open scoped RealInnerProductSpace

abbrev Radial (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Level (n : ℕ) := Fin (finrank ℝ (Radial n))

variable {n : ℕ} {R : ℝ}

theorem level_count (n : ℕ) : Fintype.card (Level n) = n := by simp [Level,Radial]

def merMesh (R : ℝ) (n : ℕ) : Mesh (Fin n) where
  w := weight R
  c i j := meridian R i j + meridian R j i

theorem mer_valid (hR : 0 < R) (hn : 2 ≤ n) : (merMesh R n).Valid := by
  have hc (i j : Fin n) : 0 ≤ meridian R i j := by
    rw [meridian_eq R hn]
    split
    · exact div_nonneg (rim_nonneg hR i).2 (width_pos hR hn).le
    · exact le_rfl
  exact ⟨weight_pos hR, fun _ _ => add_comm .., fun i j => add_nonneg (hc i j) (hc j i)⟩

def encode (R : ℝ) (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Radial n where
  toFun f := WithLp.toLp 2 fun i => sqrt (weight R i) * f i
  map_add' f g := by ext i; simp [mul_add]
  map_smul' c f := by ext i; simp [mul_left_comm]

def decode (R : ℝ) (n : ℕ) : Radial n →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x i / sqrt (weight R i)
  map_add' f g := by ext i; simp [add_div]
  map_smul' c f := by ext i; simp [mul_div_assoc]

theorem decode_encode (hR : 0 < R) (f : Fin n → ℝ) :
    decode R n (encode R n f) = f := by
  funext i
  exact mul_div_cancel_left₀ (f i) (sqrt_pos.mpr (weight_pos hR i)).ne'

theorem encode_decode (hR : 0 < R) (x : Radial n) :
    encode R n (decode R n x) = x := by
  ext i
  exact mul_div_cancel₀ (x i) (sqrt_pos.mpr (weight_pos hR i)).ne'

theorem inner_real (x y : Radial n) : ⟪x,y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

theorem encode_inner (hR : 0 < R) (f g : Fin n → ℝ) :
    ⟪encode R n f, encode R n g⟫ = (merMesh R n).pair f g := by
  rw [inner_real, Mesh.pair]
  apply Finset.sum_congr rfl
  intro i _
  change sqrt (weight R i) * f i * (sqrt (weight R i) * g i) = weight R i * f i * g i
  linear_combination f i * g i * sq_sqrt (weight_pos hR i).le

def B (R : ℝ) (n : ℕ) : Radial n →ₗ[ℝ] Radial n :=
  (encode R n).comp ((merMesh R n).op.comp (decode R n))

def D (R : ℝ) (n : ℕ) : Radial n →ₗ[ℝ] Radial n where
  toFun x := WithLp.toLp 2 fun i => x i / radius R i ^ 2
  map_add' x y := by ext i; simp [add_div]
  map_smul' r x := by ext i; simp [mul_div_assoc]

theorem B_form (hR : 0 < R) (x y : Radial n) : ⟪B R n x, y⟫ =
    (merMesh R n).pair (decode R n y) ((merMesh R n).op (decode R n x)) := by
  rw [real_inner_comm, ← encode_inner hR, encode_decode hR]
  rfl

theorem B_symmetric (hR : 0 < R) (hn : 2 ≤ n) : (B R n).IsSymmetric := by
  intro x y
  rw [real_inner_comm (B R n y) x, B_form hR, B_form hR, (mer_valid hR hn).selfAdjoint]

theorem B_mass (hR : 0 < R) (hn : 2 ≤ n) (x : Radial n) :
    ‖x‖ ^ 2 ≤ ⟪B R n x,x⟫ := by
  rw [B_form hR, (mer_valid hR hn).integration_by_parts, ← encode_inner hR,
    encode_decode hR, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right ((mer_valid hR hn).energy_nn _)

theorem D_symmetric (R : ℝ) (n : ℕ) : (D R n).IsSymmetric := by
  intro x y
  rw [inner_real,inner_real]
  apply Finset.sum_congr rfl
  intro i _
  change x i / radius R i ^ 2 * y i = x i * (y i / radius R i ^ 2)
  ring

theorem D_form (hR : 0 < R) (hn : 2 ≤ n) (x : Radial n) :
    1/R^2 * ‖x‖^2 ≤ ⟪D R n x,x⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_real, inner_real, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := radius_pos hR hn i
  have hle : radius R i ≤ R := mul_le_of_le_one_right hR.le (sin_le_one _)
  change 1/R^2 * (x i * x i) ≤ x i / radius R i ^ 2 * x i
  rw [← sq, one_div, inv_mul_eq_div, div_mul_eq_mul_div, ← sq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hi)
    (pow_le_pow_left₀ hi.le hle 2)

/-- No spectral data are required as input. -/
def meridianData (hR : 0 < R) (hn : 2 ≤ n) : Meridian (Radial n) where
  B := B R n
  D := D R n
  symmB := B_symmetric hR hn
  symmD := D_symmetric R n
  d := 1/R^2
  hd := by positivity
  mass := B_mass hR hn
  radius := D_form hR hn

def bands (hR : 0 < R) (hn : 2 ≤ n) : Level n → Band := (meridianData hR hn).band

def probe (R : ℝ) (i : Fin n) : Radial n :=
  EuclideanSpace.single i ((sqrt (2*π) * sqrt (weight R i))⁻¹)

theorem probe_apply (R : ℝ) (i : Fin n) (x : Radial n) :
    ⟪probe R i,x⟫ = (sqrt (2*π))⁻¹ * decode R n x i := by
  rw [probe, EuclideanSpace.inner_single_left]
  simp only [conj_trivial]
  change _ = _ * (x i / sqrt (weight R i))
  simp only [mul_inv_rev]
  ring

theorem probe_pair (hR : 0 < R) (i j : Fin n) :
    ⟪probe R i,probe R j⟫ = if i = j then (2*π * weight R i)⁻¹ else 0 := by
  rw [probe, probe, EuclideanSpace.inner_single_left]
  by_cases e : i = j
  · subst j
    simp only [PiLp.single_apply, ite_true, conj_trivial]
    rw [← sq, inv_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (weight_pos hR i).le]
  · simp [e]

/-- In physical ring coordinates the angular potential is the actual
inverse square radius. -/
theorem pencil_decode (hR : 0 < R) (hn : 2 ≤ n) (q : ℝ) (x : Radial n) (i : Fin n) :
    decode R n ((meridianData hR hn).pencil q x) i =
      (merMesh R n).op (decode R n x) i + q^2 * (decode R n x i / radius R i^2) := by
  change decode R n (encode R n ((merMesh R n).op (decode R n x)) + q^2 • D R n x) i = _
  rw [map_add, decode_encode hR, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change _ + q^2 * (x i / radius R i^2 / sqrt (weight R i)) = _
  rw [div_right_comm (x i)]
  rfl

end Ordered.RingModes
