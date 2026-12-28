-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonStrip
public import Ordered.Proofs.ThermalInfo
public import Ordered.Proofs.ThermalSite

/-! Sections 7–8. Identification of the open strip conditioned on zero
endpoints with the Dirichlet strip in the skeleton calculation. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Ordered.PhysicalStrip
open Thermal ThermalTrace ThermalInfo

variable {I : Type} [Fintype I] [DecidableEq I] {N M m : ℕ} [NeZero N]
    {ε : ℝ} {w lam : I → ℝ} {L : I → I → ℝ}

omit [NeZero N] in
private theorem cast_eq {i j : ℕ} (hi : i < N) (hj : j < N) :
    ((i : ZMod N) = (j : ZMod N)) ↔ i = j := by
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

theorem time_eq (hn : N = 2*M) (i j : Fin (M-1)) :
    timeLapMat N ε ((i.val+1:ℕ):ZMod N) ((j.val+1:ℕ):ZMod N) = Skeleton.Strip.time ε i j := by
  have h₀ : (((i.val+1:ℕ):ZMod N) = ((j.val+1:ℕ):ZMod N)) ↔ i = j := by
    rw [cast_eq (N := N) (i := i.val+1) (j := j.val+1) (by omega) (by omega)]
    omega
  have h₁ : (((j.val+1:ℕ):ZMod N) = ((i.val+1:ℕ):ZMod N) + 1) ↔ i.val+1 = j.val := by
    rw [← Nat.cast_succ,cast_eq (N := N) (i := j.val+1) (j := i.val+2) (by omega) (by omega)]
    omega
  have h₂ : (((j.val+1:ℕ):ZMod N) = ((i.val+1:ℕ):ZMod N) - 1) ↔ j.val+1 = i.val := by
    rw [eq_sub_iff_add_eq,← Nat.cast_succ,
      cast_eq (N := N) (i := j.val+2) (j := i.val+1) (by omega) (by omega)]
    omega
  simp only [timeLapMat,Skeleton.Strip.time,h₀,h₁,h₂,sub_add_eq_sub_sub]

omit [Fintype I] in
/-- The pinned operator is a principal submatrix. Both time diagonals
remain even when there is just one interior slice. -/
theorem restricted_lap (hn : N = (m+2)+(m+2)) (x y : Strip.Site I m) :
    prodLapMat N ε L (Strip.embed I hn x) (Strip.embed I hn y) =
      Skeleton.Strip.lap (m+2) ε L x y := by
  have he : (Strip.embed I hn x).1 = (Strip.embed I hn y).1 ↔ x.1 = y.1 := by
    change order hn (.inr (.inl x.1)) = order hn (.inr (.inl y.1)) ↔ _
    simp only [Equiv.apply_eq_iff_eq,Sum.inr.injEq,Sum.inl.injEq]
  have ht := time_eq (ε := ε) (M := m+2) (N := N) (by omega) x.1 y.1
  unfold prodLapMat Skeleton.Strip.lap
  simp only [he]
  change _ + (if x.2 = y.2 then timeLapMat N ε ((x.1.val+1:ℕ):ZMod N)
    ((y.1.val+1:ℕ):ZMod N) else 0) = _
  rw [ht]
  rfl

section Normalization
variable {S : Type} [Fintype S] (G : Model S)
    (ω : S → ℝ) (A : S → S → ℝ) (r k : S → ℝ)

/-- Translate from the replica model's signed coupling matrix to
the weighted quadratic form used by the skeleton. -/
theorem base_eq_weight (hW : ∀ x y, G.W x y = -(ω x * A x y))
    (hr : ∀ x, G.r x = ω x * r x / 2) (hk : ∀ x, G.k x = ω x * k x) :
    G.base = Skeleton.weight ω A r k := by
  funext X
  have hq : (∑ p : S × S, G.W p.1 p.2 * X p.1 * X p.2) =
      -(∑ i, ω i * X i * matAct A X i) := by
    rw [Fintype.sum_prod_type,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matAct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hW]; ring
  have hp : (∑ i, (G.k i * X i ^ 4 + G.r i * X i ^ 2)) =
      ∑ i, ω i * (k i * X i ^ 4 + r i * X i ^ 2 / 2) := by
    exact Finset.sum_congr rfl fun i _ => by rw [hk,hr]; ring
  rw [Model.base,Skeleton.weight,Skeleton.exponent,Skeleton.kinetic,hq,hp]
  congr 1
  ring

/-- Determine the constant of a zero-field law by testing the constant
one. The same identity then applies to every integrand. -/
theorem mean_eq {P : Measure (Spin S)} (hP : G.law 0 P)
    (he : G.base = Skeleton.weight ω A r k) (f : Spin S → ℝ) :
    (∫ X, f X ∂P) = Skeleton.mean ω A r k f := by
  obtain ⟨hprob,c,hc,hd⟩ := hP
  simp only [Model.force,Pi.zero_apply,zero_mul,Finset.sum_const_zero,Real.exp_zero,one_mul] at hd
  have hm : Measurable (fun X => ENNReal.ofReal (c * G.base X)) := by
    unfold Model.base
    fun_prop
  have hu (g : Spin S → ℝ) :
      (∫ X, g X ∂P) = c * ∫ X, G.base X * g X := by
    rw [hd,integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun X => ?_
    have hp : 0 < G.base X := Real.exp_pos _
    simp only [ENNReal.toReal_ofReal (mul_pos hc hp).le,smul_eq_mul,mul_assoc]
  have h1 : c * (∫ X, G.base X) = 1 := by
    simpa using (hu (fun _ => 1)).symm
  have hz : (∫ X, G.base X) ≠ 0 := by
    intro h
    rw [h,mul_zero] at h1
    exact zero_ne_one h1
  rw [hu,Skeleton.mean,Skeleton.Z,← he,eq_div_iff hz,mul_right_comm,h1,one_mul]

end Normalization

variable (a : TimeAction N ε w lam L) (d r : I → ℝ) (s : ℝ)

theorem strip_base (hn : N = (m+2)+(m+2)) :
    (Strip.graph a d r s hn).base =
      Skeleton.weight (Skeleton.Strip.vol (m+2) ε w) (Skeleton.Strip.lap (m+2) ε L)
        (Skeleton.Strip.lift (m+2) (fun i => (1-s)*d i+s*r i))
        (Skeleton.Strip.lift (m+2) lam) := by
  refine base_eq_weight _ _ _ _ _ (fun x y => ?_) (fun _ => rfl) (fun _ => rfl)
  change -(prodWeight N ε w (Strip.embed I hn x) *
    prodLapMat N ε L (Strip.embed I hn x) (Strip.embed I hn y)) = _
  rw [restricted_lap hn]
  rfl

/-- Physical and skeleton expectations agree after changing from
time-slice to site indexing. -/
theorem bridge_mean (hn : N = (m+2)+(m+2)) (f : Spin (Strip.Site I m) → ℝ) :
    (∫ u, f (Strip.unroll I m u) ∂(ofTime a d r s).bridge (m+1) (0,0)) =
      Skeleton.mean (Skeleton.Strip.vol (m+2) ε w) (Skeleton.Strip.lap (m+2) ε L)
        (Skeleton.Strip.lift (m+2) (fun i => (1-s)*d i+s*r i))
        (Skeleton.Strip.lift (m+2) lam) f := by
  have h := mean_eq _ _ _ _ _ (Strip.zero_model hn a d r s) (strip_base a d r s hn) f
  rw [Strip.spins,integral_map_equiv] at h
  exact h

/-- Joint moments of any two interior sites, including the coincident
first and last rows of a one-slice strip. -/
theorem pair (hM : 2 ≤ M) (hn : N = 2*M) (x y : Skeleton.Strip.Site M I) :
    (∫ u, u x.1 x.2 * u y.1 y.2 ∂(ofTime a d r s).bridge (M-1) (0,0)) =
      Skeleton.Strip.G M ε w L (fun i => (1-s)*d i+s*r i) lam x y := by
  obtain _ | (_ | j) := M
  · omega
  · omega
  exact bridge_mean a d r s (m := j) (by omega) (fun X => X x * X y)

/-- Same half-length, mesh and interpolated mass as `ThermalInfo.time_bound`. -/
theorem trueStrip_eq_G (hM : 2 ≤ M) (hn : N = 2*M) (i j : I) :
    trueStrip (ofTime a d r s) hM i j =
      Skeleton.Strip.G M ε w L (fun k => (1-s)*d k+s*r k) lam
        (⟨0,by omega⟩,i) (⟨M-2,by omega⟩,j) :=
  pair a d r s hM hn (⟨0,by omega⟩,i) (⟨M-2,by omega⟩,j)

variable [NeZero (2*N)] {b : ℝ} {c : Uniform}

theorem reference_eq (u : GraphData N ε b w c) (i j : I) :
    stripPair u i j = Skeleton.Strip.G u.M ε w u.space.lap u.start u.lam
      (⟨0,by have := u.hM; omega⟩,i) (⟨u.M-2,by have := u.hM; omega⟩,j) := by
  rw [stripPair_eq,referenceAction,trueStrip_eq_G _ _ _ _ u.hM u.even]
  simp only [sub_zero,one_mul,zero_mul,add_zero]

theorem stripEntries (g : Geometry N ε b w c) (h : g.zhao) : StripEntries (g.dataOfPlanes h) := by
  intro i j
  exact reference_eq (g.dataOfPlanes h) i j

end Ordered.PhysicalStrip
end
