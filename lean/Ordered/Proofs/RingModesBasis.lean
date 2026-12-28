-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesSpatial

/-!
# Volume-normalized real spatial spectrum
Resolution of a
point source, change of basis and reconstruction of the heat kernel.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Module Finset
open scoped RealInnerProductSpace

variable {R : ℝ} {n m : ℕ} [NeZero m] (hR : 0 < R) (hn : 2 ≤ n)

/-- Completeness has the inverse site mass on the diagonal. -/
theorem complete (x y : Sites n m) :
    ∑ α, vector hR hn α x * vector hR hn α y = (sphere R n m).delta x y := by
  classical
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  let M := meridianData hR hn
  have hs (k : ZMod m) :
      (∑ r : Level n, vector hR hn (k,r) (i,a) * vector hR hn (k,r) (j,b)) =
        ⟪probe R i,probe R j⟫ * (cas k a * cas k b) := by
    rw [← (M.vec (q k)).sum_inner_mul_inner (probe R i) (probe R j), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [real_inner_comm (probe R j) (M.vec _ r)]
    simp only [vector,angular,M]
    ring
  rw [Fintype.sum_prod_type]
  simp only [hs, ← mul_sum, cas_sum, probe_pair hR, Mesh.delta, sphere]
  by_cases e : i = j
  · subst j
    by_cases f : a = b
    · subst b
      have hw := weight_pos hR i
      have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
      simp only [ite_true, longitude]
      field_simp
    · simp [f,Ne.symm f]
  · simp [e,Ne.symm e]

include hR in
theorem probe_orthogonal (x y : Radial n) :
    (2*π) * ∑ i, weight R i * ⟪probe R i,x⟫ * ⟪probe R i,y⟫ = ⟪x,y⟫ := by
  rw [← encode_decode hR x, ← encode_decode hR y, encode_inner hR]
  simp only [probe_apply, decode_encode hR, Mesh.pair, merMesh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hp := sqrt_pos.mpr (show 0 < 2*π by positivity)
  field_simp
  rw [sq_sqrt (by positivity : 0 < 2*π).le]
  ring

include hR in
theorem angular_inner (k l : ZMod m) (x y : Radial n) :
    (sphere R n m).pair (angular R k x) (angular R l y) =
      if k = l then ⟪x,y⟫ else 0 := by
  have hu (i : Fin n) :
      (∑ a : ZMod m, (sphere R n m).w (i,a) * angular R k x (i,a) * angular R l y (i,a)) =
      longitude m * (weight R i * ⟪probe R i,x⟫ * ⟪probe R i,y⟫) *
        (if k = l then (m:ℝ) else 0) := by
    rw [← cas_orthogonal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [angular,sphere]
    ring
  rw [Mesh.pair, Fintype.sum_prod_type]
  simp only [hu, ← Finset.sum_mul, ← Finset.mul_sum]
  split
  · rw [← probe_orthogonal hR, longitude]
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    field_simp
  · simp

theorem orthogonal (α β : Index n m) :
    (sphere R n m).pair (vector hR hn α) (vector hR hn β) = if α = β then 1 else 0 := by
  rcases α with ⟨k,r⟩
  rcases β with ⟨l,s⟩
  simp only [vector,angular_inner hR]
  by_cases he : k = l
  · subst l
    simp [OrthonormalBasis.inner_eq_ite]
  · simp [he]

/-- Analysis uses volume once and synthesis uses no volume. -/
def transform (m : ℕ) [NeZero m] : (Sites n m → ℝ) ≃ₗ[ℝ] (Index n m → ℝ) where
  toFun f α := (sphere R n m).pair (vector hR hn α) f
  invFun c x := ∑ α, c α * vector hR hn α x
  map_add' f g := by
    funext α
    simp only [Mesh.pair, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    funext α
    simp only [Mesh.pair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  left_inv f := by
    funext x
    simp only [Mesh.pair, sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ y, (sphere R n m).w y * f y * (sphere R n m).delta x y := by
        refine sum_congr rfl fun y _ => ?_
        rw [← complete hR hn, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := (sphere_valid hR n m).delta_pair f x
  right_inv c := by
    funext α
    simp only [Mesh.pair, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ β, c β * (sphere R n m).pair (vector hR hn α) (vector hR hn β) := by
        refine sum_congr rfl fun β _ => ?_
        rw [Mesh.pair, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by simp [orthogonal, mul_ite]

theorem diagonalize (x : Sites n m → ℝ) (α : Index n m) :
    transform hR hn m ((sphere R n m).op x) α =
      frequency hR hn α ^ 2 * transform hR hn m x α := by
  change (sphere R n m).pair (vector hR hn α) ((sphere R n m).op x) = _ *
    (sphere R n m).pair (vector hR hn α) x
  rw [(sphere_valid hR n m).selfAdjoint, eigen, (sphere R n m).pair_comm x]
  simp only [Mesh.pair,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem modal_flow (α : Index n m) (t : ℝ) (x : Sites n m) :
    (sphere R n m).flow t (vector hR hn α) x =
      exp (-(t * (frequency hR hn α ^ 2 - 1))) * vector hR hn α x := by
  let d := frequency hR hn α ^ 2 - 1
  let u (s : ℝ) (i : Sites n m) := exp (-(s*d)) * vector hR hn α i
  have hd (s : ℝ) (i : Sites n m) :
      HasDerivAt (fun r => u r i) (-(sphere R n m).lap (u s) i) s := by
    unfold u
    rw [Mesh.lap_scale, eigen_lap]
    convert ((((hasDerivAt_id' s).mul_const d).neg.exp).mul_const (vector hR hn α i)) using 1
    simp only [Pi.neg_apply]
    unfold d
    ring
  have he := (sphere_valid hR n m).flow_unique u hd t x
  have h0 : u 0 = vector hR hn α := by funext i; simp [u]
  rw [h0] at he
  exact he.symm

theorem heat_expansion (s : ℝ) (x y : Sites n m) :
    (sphere R n m).kernel s x y = ∑ α,
      exp (-(s * (frequency hR hn α ^ 2 - 1))) * vector hR hn α x * vector hR hn α y := by
  let H := sphere R n m
  have hd : H.delta x = ∑ α, vector hR hn α x • vector hR hn α := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact (complete hR hn x i).symm
  change H.flow s (H.delta x) y = _
  rw [hd, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro α _
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  unfold H
  rw [modal_flow]
  ring

end Ordered.RingModes
