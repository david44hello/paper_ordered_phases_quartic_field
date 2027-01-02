-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatApplication

/-!
# Connectivity and positivity
Propagate a zero of
the heat density along positive-conductance edges by the heat equation.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology Relation

namespace Ordered.Charts

namespace Mesh

variable {ι : Type*} (G : Mesh ι)

def edge (i j : ι) := 0 < G.c i j

def Connected := ∀ i j, ReflTransGen G.edge i j

variable {G}

theorem Valid.reverse_path (h : G.Valid) {i j : ι} (hp : ReflTransGen G.edge i j) :
    ReflTransGen G.edge j i := by
  induction hp with
  | refl => exact .refl
  | @tail j k _ h' ih =>
    exact (ReflTransGen.single (show G.edge k j by rw [edge, h.symm j k]; exact h')).trans ih

theorem Connected.change (h : G.Connected) {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    (G.change f).Connected := by
  intro i j
  induction h i j with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail (mul_pos (sqrt_pos.mpr (mul_pos (hf _) (hf _))) he)

theorem Valid.connected_periodic (h : G.Valid) (hc : G.Connected)
    (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 < ε) : (G.periodic N ε).Connected := by
  classical
  let H := G.periodic N ε
  have space (t : ZMod N) (i j : ι) : ReflTransGen H.edge (t,i) (t,j) := by
    induction hc i j with
    | refl => exact .refl
    | @tail j k _ he ih =>
      apply ih.tail
      simp only [edge, H, Mesh.periodic, Mesh.product, ite_true]
      apply add_pos_of_pos_of_nonneg (mul_pos hε he)
      have hp := h.pos j
      split_ifs <;> positivity
  have time (t : ZMod N) (i : ι) : H.edge (t,i) (t+1,i) := by
    have hp := h.pos i
    have hn := h.nonneg i i
    simp only [edge, H, Mesh.periodic, Mesh.product, Equiv.coe_addRight, ite_true]
    split_ifs <;> positivity
  rintro ⟨t,i⟩ ⟨u,j⟩
  have ht (k : ℕ) : ReflTransGen H.edge (t,i) (t+k,i) := by
    induction k with
    | zero => simp; exact .refl
    | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact ih.tail (time _ _)
  have hh : ReflTransGen H.edge (t,i) (u,i) := by simpa using ht (u-t).val
  exact hh.trans (space u i j)

variable [Fintype ι]

theorem Valid.zero_neighbor (h : G.Valid) {t : ℝ} (ht : 0 < t) {i j k : ι}
    (hz : G.kernel t i j = 0) (he : G.edge j k) : G.kernel t i k = 0 := by
  have hmin : IsLocalMin (fun s => G.kernel s i j) t := by
    filter_upwards [lt_mem_nhds ht] with s hs
    change G.kernel t i j ≤ G.kernel s i j
    rw [hz]
    exact h.kernel_nn (show 0 < s from hs).le i j
  have hd : -G.lap (G.kernel t i) j = 0 := hmin.hasDerivAt_eq_zero (G.flow_deriv _ _ _)
  rw [neg_eq_zero, lap, hz] at hd
  have hs : ∑ r, G.c j r * (0 - G.kernel t i r) = 0 :=
    (div_eq_zero_iff.mp hd).resolve_right (h.pos j).ne'
  have hh := (Finset.sum_eq_zero_iff_of_nonpos (f := fun r => G.c j r * (0 - G.kernel t i r))
    (fun r _ => mul_nonpos_of_nonneg_of_nonpos (h.nonneg j r)
      (sub_nonpos.mpr (h.kernel_nn ht.le i r)))).mp hs k (Finset.mem_univ k)
  have he' : 0 < G.c j k := he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left he'.ne')).symm

theorem Valid.strict_heat (h : G.Valid) (hc : G.Connected) {t : ℝ} (ht : 0 < t)
    (i j : ι) : 0 < G.kernel t i j := by
  by_contra! hn
  have he := le_antisymm hn (h.kernel_nn ht.le i j)
  have hv (k : ι) : G.kernel t i k = 0 := by
    induction hc j k with
    | refl => exact he
    | tail _ h' ih => exact h.zero_neighbor ht ih h'
  have hm := h.kernel_mass t i
  simp [hv] at hm

end Mesh

namespace Latitude

variable {R : ℝ} {n m : ℕ} [NeZero m]

theorem east_edge (hR : 0 < R) (hn : 2 ≤ n) (i : Fin n) (j : ZMod m) :
    (sphere R n m).edge (i,j) (i,j+1) := by
  have hw := weight_pos hR i
  have hr := radius_pos hR hn i
  have hd := longitude_pos m
  change 0 < forward R (i,j) (i,j+1) + forward R (i,j+1) (i,j)
  rw [forward_eq R hn, forward_eq R hn]
  have eq : right n m (i,j) = (i,j+1) := rfl
  rw [ite_eq_left eq]
  have hpos : 0 < lonC R (i,j) := div_pos hw (mul_pos hd (sq_pos_of_pos hr))
  have hs := merC_nn hR hn (i,j)
  have hs' := merC_nn hR hn (i,j+1)
  have he := lonC_nn hR (i,j+1)
  split_ifs <;> linarith

theorem south_edge (hR : 0 < R) (hn : 2 ≤ n) (i : Fin n) (j : ZMod m)
    (hi : i.val + 1 < n) : (sphere R n m).edge (i,j) (finRotate n i,j) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha : 0 < angle n (i.val+1) := by unfold angle; positivity
  have hb : angle n (i.val+1) < π := by
    rw [angle, div_lt_iff₀ hn', mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) pi_pos
  have hr : 0 < rim R n (i.val+1) := mul_pos hR (sin_pos_of_pos_of_lt_pi ha hb)
  have hm : 0 < merC R (i,j) := mul_pos (longitude_pos _) (div_pos hr (width_pos hR hn))
  change 0 < forward R (i,j) (finRotate n i,j) + forward R (finRotate n i,j) (i,j)
  rw [forward_eq R hn, forward_eq R hn, ite_eq_left (show down n m (i,j) = (finRotate n i,j) from rfl)]
  have hs := lonC_nn hR (i,j)
  have hs' := merC_nn hR hn (finRotate n i,j)
  have he := lonC_nn hR (finRotate n i,j)
  split_ifs <;> linarith

theorem connected (hR : 0 < R) (hn : 2 ≤ n) (m : ℕ) [NeZero m] :
    (sphere R n m).Connected := by
  have : NeZero n := ⟨by omega⟩
  let G := sphere R n m
  have lat (j : ZMod m) (k : ℕ) (h : k < n) : ReflTransGen G.edge (0,j) (⟨k,h⟩,j) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      let i : Fin n := ⟨k, by omega⟩
      have he : (⟨k+1,h⟩ : Fin n) = finRotate n i :=
        Fin.ext (next_val i h).symm
      rw [he]
      exact (ih i.isLt).tail (south_edge hR hn i j h)
  have lon (j : ZMod m) (k : ℕ) : ReflTransGen G.edge (0,j) (0,j+k) := by
    induction k with
    | zero => simp; exact .refl
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.tail (east_edge hR hn _ _)
  rintro ⟨i,j⟩ ⟨i',j'⟩
  have hh : ReflTransGen G.edge (0,j) (0,j') := by simpa using lon j (j'-j).val
  exact ((sphere_valid hR n m).reverse_path (lat j i.val i.isLt)).trans
    (hh.trans (lat j' i'.val i'.isLt))

theorem positive_heat (hR : 0 < R) (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s)
    (i j : Sites n m) : 0 < (sphere R n m).kernel s i j :=
  (sphere_valid hR n m).strict_heat (connected hR hn m) hs i j

end Latitude

namespace Physical

theorem chart_positive (P : Physical) (F : Factor P) {n m N : ℕ} [NeZero m] [NeZero N]
    (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (i j : ZMod N × Latitude.Sites n m) :
    (0 : ℝ) < (P.ringModel F n m N).mesh.kernel s i j := by
  have h := Latitude.sphere_valid P.radius_pos n m
  have hc := h.connected_periodic (Latitude.connected P.radius_pos hn m) N (P.dt_pos N)
  exact (P.ringModel F n m N).ok.strict_heat
    (hc.change (f := fun x => F.f (P.instant x.1)) (fun _ => F.positive _)) hs i j

end Physical

end Ordered.Charts
