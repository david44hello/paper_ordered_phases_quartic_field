-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityRings
public import Mathlib.Topology.UniformSpace.Uniformizable
public import Ordered.Proofs.MeridianDensityFourier

/-! Section 22. The Hilbert tensor powers in Fourier and ring coordinates. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

/-- Product formula including the vacuum sector. -/
theorem hasSum_words {A : Type} {m : ℕ} (f : Fin m → A → ℝ) (g : Fin m → ℝ)
    (h : ∀ i, HasSum (f i) (g i)) :
    HasSum (fun w : Fin m → A => ∏ i, f i (w i)) (∏ i, g i) := by
  induction m with
  | zero =>
    simp [Finset.univ_eq_empty]
  | succ m ih =>
    have ht := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => A)).hasSum_iff, Fin.prod_univ_succ g]
    have hm := (h 0).mul ht
      (summable_mul_of_summable_norm (h 0).summable.norm ht.summable.norm)
    convert hm using 1
    funext p
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]

abbrev Modes (ι : Type) := ℤ × ι
abbrev Word (ι : Type) (m : ℕ) := Fin m → Modes ι
abbrev Power (ι : Type) (m : ℕ) := lp (fun _ : Word ι m => ℂ) 2

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (e : OrthonormalBasis ι ℂ E) {m : ℕ}

def coord (v : First E) (u : Modes ι) := e.repr (v u.1) u.2

theorem sum_coord (v : First E) :
    HasSum (fun u : Modes ι => ‖coord e v u‖ ^ 2) (‖v‖ ^ 2) := by
  let f := fun u : Modes ι => ‖coord e v u‖ ^ 2
  have hf (k) : HasSum (fun i => f (k,i)) (‖v k‖ ^ 2) := by
    rw [← e.repr.norm_map (v k), EuclideanSpace.norm_sq_eq]
    exact hasSum_fintype _
  have hg : HasSum (fun k => ‖v k‖ ^ 2) (‖v‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) v
  have hs : Summable f := (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨fun k => (hf k).summable, hg.summable.congr fun k => (hf k).tsum_eq.symm⟩
  exact (hs.hasSum.prod_fiberwise hf).unique hg ▸ hs.hasSum

def productCoord (v : Fin m → First E) (w : Word ι m) := ∏ i, coord e (v i) (w i)

theorem sum_power (v : Fin m → First E) :
    HasSum (fun w => ‖productCoord e v w‖ ^ 2) ((∏ i, ‖v i‖) ^ 2) := by
  simpa only [productCoord, norm_prod, ← Finset.prod_pow] using
    hasSum_words (fun i u => ‖coord e (v i) u‖ ^ 2) (fun i => ‖v i‖ ^ 2)
      (fun i => sum_coord e (v i))

def pure (v : Fin m → First E) : Power ι m :=
  ⟨productCoord e v, (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
    (by simpa using (sum_power e v).summable)⟩

theorem pure_apply (v : Fin m → First E) (w : Word ι m) :
    pure e v w = ∏ i, coord e (v i) (w i) := rfl

theorem norm_pure (v : Fin m → First E) : ‖pure e v‖ = ∏ i, ‖v i‖ := by
  have ht : HasSum (fun w => ‖productCoord e v w‖ ^ 2) (‖pure e v‖ ^ 2) := by
    simpa using! lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (pure e v)
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (ht.unique (sum_power e v))

theorem pure_update [DecidableEq (Fin m)] (v : Fin m → First E) (w : Word ι m)
    (i : Fin m) (x : First E) :
    pure e (Function.update v i x) w =
      coord e x (w i) * ∏ j ∈ Finset.univ.erase i, coord e (v j) (w j) := by
  rw [pure_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

def multilinear (m : ℕ) : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => First E) (Power ι m) where
  toFun := pure e
  map_update_add' v i x y := by
    apply lp.ext
    funext w
    change pure e _ w = pure e _ w + pure e _ w
    simp only [pure_update, coord, FunLike.coe_add, Pi.add_apply, map_add, PiLp.add_apply, add_mul]
  map_update_smul' v i c x := by
    apply lp.ext
    funext w
    change pure e _ w = c * pure e _ w
    simp only [pure_update, coord, FunLike.coe_smul, Pi.smul_apply, map_smul, PiLp.smul_apply,
      smul_eq_mul, mul_assoc]

theorem continuous_pure (m : ℕ) : Continuous (pure e (m := m)) :=
  ((multilinear e m).mkContinuous 1
    (fun v => (norm_pure e v).trans_le (one_mul _).symm.le)).cont

/-- The closed fixed-point subspace of the actual permutation action on
the Hilbert tensor power. -/
def symmetric (ι : Type) (m : ℕ) : Submodule ℂ (Power ι m) where
  carrier := {v | ∀ (w : Word ι m) (σ : Equiv.Perm (Fin m)), v (w ∘ σ) = v w}
  zero_mem' _ _ := rfl
  add_mem' hx hy w σ := congrArg₂ (· + ·) (hx w σ) (hy w σ)
  smul_mem' c _ hx w σ := congrArg (c * ·) (hx w σ)

theorem symmetric_closed (ι : Type) (m : ℕ) :
    IsClosed (symmetric ι m : Set (Power ι m)) := by
  have he (w : Word ι m) : Continuous (fun x : Power ι m => x w) :=
    (lp.evalCLM ℂ (fun _ : Word ι m => ℂ) 2 w).continuous
  change IsClosed {v : Power ι m | ∀ w (σ : Equiv.Perm (Fin m)), v (w ∘ σ) = v w}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun w => isClosed_iInter fun σ => isClosed_eq (he _) (he _)

abbrev Chaos (ι : Type) (m : ℕ) := ↥(symmetric ι m)

instance chaos_complete (ι : Type) (m : ℕ) : CompleteSpace (Chaos ι m) :=
  (symmetric_closed ι m).completeSpace_coe

def orbitSum (v : Fin m → First E) : Power ι m :=
  ∑ σ : Equiv.Perm (Fin m), pure e (v ∘ σ)

theorem orbit_apply (v : Fin m → First E) (w : Word ι m) :
    orbitSum e v w = ∑ σ : Equiv.Perm (Fin m), pure e (v ∘ σ) w :=
  map_sum (lp.evalCLM ℂ (fun _ : Word ι m => ℂ) 2 w) _ _

theorem orbit_symmetric (v : Fin m → First E) : orbitSum e v ∈ symmetric ι m := by
  intro w τ
  rw [orbit_apply, orbit_apply]
  refine Fintype.sum_equiv (Equiv.mulRight τ.symm) _ _ ?_
  intro σ
  simp only [pure_apply,Function.comp_apply]
  refine Fintype.prod_equiv τ _ _ fun i => ?_
  change _ = coord e (v (σ (τ.symm (τ i)))) (w (τ i))
  rw [Equiv.symm_apply_apply]

/-- Wick normalization gives sqrt(m!) times the orthogonal symmetrization.
Degree zero is included, with the empty product equal to one. -/
def wick (v : Fin m → First E) : Chaos ι m :=
  (↑(Real.sqrt (Nat.factorial m)) : ℂ)⁻¹ • (⟨orbitSum e v,orbit_symmetric e v⟩ : Chaos ι m)

theorem continuous_wick (m : ℕ) : Continuous (wick e (m := m)) := by
  have h : Continuous (orbitSum e (m := m)) :=
    continuous_finsetSum _ fun σ _ => (continuous_pure e m).comp
      (continuous_pi fun i => continuous_apply (σ i))
  have hc : Continuous (fun v : Fin m → First E =>
      (⟨orbitSum e v,orbit_symmetric e v⟩ : Chaos ι m)) := h.subtype_mk _
  exact (continuous_const (y := (↑(Real.sqrt (Nat.factorial m)) : ℂ)⁻¹)).smul hc

def basisMode (u : Modes ι) : First E := lp.single 2 u.1 (e u.2)

theorem coord_same (u : Modes ι) : coord e (basisMode e u) u = 1 := by
  classical
  rw [coord,basisMode,lp.single_apply_self,OrthonormalBasis.repr_self]
  simp

theorem coord_other {u v : Modes ι} (hne : v ≠ u) :
    coord e (basisMode e u) v = 0 := by
  classical
  rw [coord,basisMode]
  by_cases hs : v.1 = u.1
  · have ht : v.2 ≠ u.2 := fun he => hne (Prod.ext hs he)
    rw [hs,lp.single_apply_self,OrthonormalBasis.repr_self]
    simp [ht]
  · rw [lp.single_apply_ne _ _ _ hs,map_zero]
    rfl

theorem pure_single [DecidableEq ι] (w : Word ι m) :
    pure e (basisMode e ∘ w) = lp.single 2 w (1:ℂ) := by
  apply lp.ext
  funext v
  by_cases hv : v = w
  · subst v
    rw [lp.single_apply_self, pure_apply]
    simp [coord_same]
  rw [lp.single_apply_ne _ _ _ hv, pure_apply]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact Finset.prod_eq_zero (Finset.mem_univ i) (coord_other e hi)

theorem orbit_inner (v : Chaos ι m) (w : Word ι m) :
    ⟪orbitSum e (basisMode e ∘ w),v.val⟫_ℂ =
      (Fintype.card (Equiv.Perm (Fin m)) : ℂ) * v.val w := by
  classical
  rw [orbitSum,sum_inner]
  have h (σ : Equiv.Perm (Fin m)) :
      ⟪pure e ((basisMode e ∘ w) ∘ σ),v.val⟫_ℂ = v.val w := by
    change ⟪pure e (basisMode e ∘ (w ∘ σ)),v.val⟫_ℂ = _
    rw [pure_single, lp.inner_single_left, RCLike.inner_apply', map_one, one_mul]
    exact v.property w σ
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem wick_separates (v : Chaos ι m)
    (hv : ∀ u : Fin m → First E, ⟪wick e u,v⟫_ℂ = 0) : v = 0 := by
  apply Subtype.ext
  apply lp.ext
  funext w
  have h := hv (basisMode e ∘ w)
  change ⟪(↑(Real.sqrt (Nat.factorial m)) : ℂ)⁻¹ • orbitSum e (basisMode e ∘ w),
    v.val⟫_ℂ = 0 at h
  rw [inner_smul_left] at h
  have hn : (↑(Real.sqrt (Nat.factorial m)) : ℂ) ≠ 0 := by positivity
  have h' := (mul_eq_zero.mp h).resolve_left ((map_ne_zero _).mpr (inv_ne_zero hn))
  change ⟪orbitSum e (basisMode e ∘ w),v.val⟫_ℂ = 0 at h'
  rw [orbit_inner] at h'
  exact (mul_eq_zero.mp h').resolve_left (by positivity)

theorem wick_half_separates [CompleteSpace E] (P : Propagator E) (v : Chaos ι m)
    (hv : ∀ u : Fin m → First E, (∀ i, u i ∈ P.space) → ⟪wick e u,v⟫_ℂ = 0) :
    v = 0 := by
  apply wick_separates e v
  let s := Set.pi (univ : Set (Fin m)) (fun _ => (P.space : Set (First E)))
  have hd : Dense s := dense_pi _ fun _ _ => P.dense
  have hc : IsClosed {u : Fin m → First E | ⟪wick e u,v⟫_ℂ = 0} :=
    isClosed_eq ((continuous_wick e m).inner continuous_const) continuous_const
  exact fun u => closure_minimal
    (show s ⊆ _ from fun w hw => hv w fun i => hw i (mem_univ _)) hc (hd u)

end Ordered.MeridianDensity
end
