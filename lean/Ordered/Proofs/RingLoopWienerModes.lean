-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWienerTransform

/-! Section 22. Cosine and sine directions built from a real eigenbasis
at each longitude mode form an adapted basis of the first chaos. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.RingLoop.Wiener
open MeridianDensity MeridianDensity.Rings MeridianApprox MeridianApprox.FreeIntervals
open Pressure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem basis_neg (P : Rings E) (k : ℤ) : P.basis (-k) = P.basis k := by
  simp only [Rings.basis,Rings.pencil,Int.cast_neg,neg_sq]

theorem omega_neg (P : Rings E) (k : ℤ) (i : Index E) : P.omega (-k) i = P.omega k i := by
  simp only [Rings.omega,Rings.eigen,Rings.pencil,Int.cast_neg,neg_sq]

theorem rebase_neg (P : Rings E) (e : OrthonormalBasis (Index E) ℂ E) (k : ℤ) :
    P.rebase e (-k) = P.rebase e k := by rw [Rings.rebase,Rings.rebase,basis_neg]

theorem weight_neg (P : Rings E) (k : ℤ) (i : Index E) : P.weight 0 (-k) i = P.weight 0 k i := by
  rw [Rings.weight,Rings.weight,omega_neg]

/-- A second eigenbasis at each mode, real in the coordinates e. -/
structure Eigen (P : Rings E) (e : OrthonormalBasis (Index E) ℂ E) where
  r : ℤ → OrthonormalBasis (Index E) ℂ E
  even : ∀ k, r (-k) = r k
  spectral : ∀ k i j, ⟪P.basis k i,r k j⟫_ℂ ≠ 0 → P.omega k i = P.omega k j
  real : ∀ k i j, conj ⟪r k j,e i⟫_ℂ = ⟪r k j,e i⟫_ℂ

namespace Eigen
variable {P : Rings E} {e : OrthonormalBasis (Index E) ℂ E} (B : Eigen P e)

/-- A single longitude mode in the direction of the second eigenbasis. -/
def single (k : ℤ) (j : Index E) : First E := lp.single 2 k (P.rebase e k (B.r k j))

theorem single_inner (k : ℤ) (j : Index E) (v : First E) :
    ⟪B.single k j,v⟫_ℂ = ⟪P.rebase e k (B.r k j),v k⟫_ℂ := lp.inner_single_left _ _ _

theorem single_pair (k l : ℤ) (i j : Index E) :
    ⟪B.single k i,B.single l j⟫_ℂ = if k = l ∧ i = j then 1 else 0 := by
  rw [single_inner,single]
  by_cases h : k = l
  · subst h
    rw [lp.single_apply_self,(P.rebase e k).inner_map_map,
      orthonormal_iff_ite.mp (B.r k).orthonormal]
    simp
  · rw [lp.single_apply_ne _ _ _ h,inner_zero_right,ite_eq_right (fun hh => h hh.1)]

theorem single_coord (k : ℤ) (j : Index E) (p : MeridianDensity.Modes (Index E)) :
    MeridianDensity.coord e (B.single k j) p =
      if p.1 = k then ⟪P.basis k p.2,B.r k j⟫_ℂ else 0 := by
  rw [MeridianDensity.coord,single]
  split_ifs with h
  · rw [h,lp.single_apply_self,rebase_apply,OrthonormalBasis.repr_apply_apply]
  · rw [lp.single_apply_ne _ _ _ h,map_zero]
    rfl

def amplitude : ℂ := ((√2 : ℝ) : ℂ)⁻¹

theorem amplitude_ne : amplitude ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))

theorem amplitude_sq : amplitude * amplitude = 1/2 := by
  rw [amplitude,← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem amplitude_conj : conj amplitude = amplitude := by
  rw [amplitude,map_inv₀,Complex.conj_ofReal]

/-- Cosine directions for positive modes, sine directions for negative modes. -/
def axis (k : ℤ) (j : Index E) : First E :=
  if k = 0 then B.single 0 j else
    if 0 < k then amplitude • (B.single k j + B.single (-k) j)
    else (Complex.I * amplitude) • (B.single k j - B.single (-k) j)

theorem axis_zero (j : Index E) : B.axis 0 j = B.single 0 j := ite_eq_left rfl

theorem axis_pos {k : ℤ} (h : 0 < k) (j : Index E) :
    B.axis k j = amplitude • (B.single k j + B.single (-k) j) := by
  rw [axis,ite_eq_right h.ne',ite_eq_left h]

theorem axis_neg {k : ℤ} (h : k < 0) (j : Index E) :
    B.axis k j = (Complex.I * amplitude) • (B.single k j - B.single (-k) j) := by
  rw [axis,ite_eq_right h.ne,ite_eq_right (not_lt.mpr h.le)]

theorem inner_pos {k : ℤ} (h : 0 < k) (j : Index E) (v : First E) : ⟪B.axis k j,v⟫_ℂ =
    amplitude * (⟪B.single k j,v⟫_ℂ + ⟪B.single (-k) j,v⟫_ℂ) := by
  rw [B.axis_pos h,inner_smul_left,inner_add_left,amplitude_conj]

theorem inner_neg {k : ℤ} (h : k < 0) (j : Index E) (v : First E) : ⟪B.axis k j,v⟫_ℂ =
    -(Complex.I * amplitude) * (⟪B.single k j,v⟫_ℂ - ⟪B.single (-k) j,v⟫_ℂ) := by
  rw [B.axis_neg h,inner_smul_left,inner_sub_left,map_mul,amplitude_conj,Complex.conj_I]
  ring

theorem axis_pair (k l : ℤ) (i j : Index E) :
    ⟪B.axis k i,B.axis l j⟫_ℂ = if k = l ∧ i = j then 1 else 0 := by
  have hs := amplitude_sq
  have hI := Complex.I_mul_I
  rcases lt_trichotomy k 0 with hk|rfl|hk <;> rcases lt_trichotomy l 0 with hl|rfl|hl
  · have h₁ : ¬ k = -l := by omega
    have h₂ : ¬ -k = l := by omega
    have h₃ : -k = -l ↔ k = l := neg_inj
    rw [B.inner_neg hk,B.axis_neg hl]
    simp only [inner_smul_right,inner_sub_right,single_pair,h₁,h₂,h₃,false_and,ite_false]
    split_ifs
    · linear_combination (-2*Complex.I*Complex.I)*hs - hI
    · ring
  · have h₁ : ¬ k = 0 := hk.ne
    have h₂ : ¬ -k = 0 := by omega
    rw [B.inner_neg hk,B.axis_zero]
    simp only [single_pair,h₁,h₂,false_and,ite_false]
    ring
  · have h₁ : ¬ k = l := by omega
    have h₂ : ¬ -k = -l := by omega
    have h₃ : -k = l ↔ k = -l := by omega
    rw [B.inner_neg hk,B.axis_pos hl]
    simp only [inner_smul_right,inner_add_right,single_pair,h₁,h₂,h₃,false_and,ite_false]
    ring
  · have h₁ : ¬ (0:ℤ) = l := hl.ne'
    have h₂ : ¬ (0:ℤ) = -l := by omega
    rw [B.axis_zero,B.axis_neg hl]
    simp only [inner_smul_right,inner_sub_right,single_pair,h₁,h₂,false_and,ite_false]
    ring
  · rw [B.axis_zero,B.axis_zero,single_pair]
  · have h₁ : ¬ (0:ℤ) = l := hl.ne
    have h₂ : ¬ (0:ℤ) = -l := by omega
    rw [B.axis_zero,B.axis_pos hl]
    simp only [inner_smul_right,inner_add_right,single_pair,h₁,h₂,false_and,ite_false]
    ring
  · have h₁ : ¬ k = l := by omega
    have h₂ : ¬ -k = -l := by omega
    have h₃ : -k = l ↔ k = -l := by omega
    rw [B.inner_pos hk,B.axis_neg hl]
    simp only [inner_smul_right,inner_sub_right,single_pair,h₁,h₂,h₃,false_and,ite_false]
    ring
  · have h₁ : ¬ k = 0 := hk.ne'
    have h₂ : ¬ -k = 0 := by omega
    rw [B.inner_pos hk,B.axis_zero]
    simp only [single_pair,h₁,h₂,false_and,ite_false]
    ring
  · have h₁ : ¬ k = -l := by omega
    have h₂ : ¬ -k = l := by omega
    have h₃ : -k = -l ↔ k = l := neg_inj
    rw [B.inner_pos hk,B.axis_pos hl]
    simp only [inner_smul_right,inner_add_right,single_pair,h₁,h₂,h₃,false_and,ite_false]
    split_ifs
    · linear_combination 2*hs
    · ring

theorem single_zero (v : First E) (h : ∀ k j, ⟪B.axis k j,v⟫_ℂ = 0) (k : ℤ) (j : Index E) :
    ⟪B.single k j,v⟫_ℂ = 0 := by
  have pos (k : ℤ) (hk : 0 < k) :
      ⟪B.single k j,v⟫_ℂ = 0 ∧ ⟪B.single (-k) j,v⟫_ℂ = 0 := by
    have h₁ := h k j
    have h₂ := h (-k) j
    rw [B.inner_pos hk] at h₁
    rw [B.inner_neg (neg_neg_of_pos hk),neg_neg] at h₂
    have a := (mul_eq_zero.mp h₁).resolve_left amplitude_ne
    have b := (mul_eq_zero.mp h₂).resolve_left
      (neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero amplitude_ne))
    exact ⟨by linear_combination (a-b)/2,by linear_combination (a+b)/2⟩
  rcases lt_trichotomy k 0 with hk|rfl|hk
  · have hh := (pos (-k) (neg_pos.mpr hk)).2
    rwa [neg_neg] at hh
  · rw [← B.axis_zero]
    exact h 0 j
  · exact (pos k hk).1

theorem axis_total (v : First E) (h : ∀ k j, ⟪B.axis k j,v⟫_ℂ = 0) : v = 0 := by
  apply lp.ext
  funext k
  change v k = 0
  apply (P.rebase e k).symm.injective
  apply (B.r k).repr.injective
  ext j
  rw [OrthonormalBasis.repr_apply_apply,map_zero,map_zero,
    ← (P.rebase e k).inner_map_map,LinearIsometryEquiv.apply_symm_apply,← single_inner]
  exact B.single_zero v h k j

/-- The weights of the ring pencil act on the second eigenbasis. -/
theorem diagonal_inner (k : ℤ) (j : Index E) (x : E) :
    ⟪B.r k j,diagonal (P.basis k) (fun i => (P.weight 0 k i : ℂ)) x⟫_ℂ =
      P.weight 0 k j * ⟪B.r k j,x⟫_ℂ := by
  rw [← (P.basis k).repr.inner_map_map,← (P.basis k).repr.inner_map_map (B.r k j) x,
    PiLp.inner_apply,PiLp.inner_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply',RCLike.inner_apply',diagonal_apply]
  by_cases h : ⟪P.basis k i,B.r k j⟫_ℂ = 0
  · rw [OrthonormalBasis.repr_apply_apply,h]
    simp
  · have hw : P.weight 0 k i = P.weight 0 k j := by
      rw [Rings.weight,Rings.weight,B.spectral k i j h]
    rw [hw]
    ring

/-- Fourier component of a weighted ring vector. -/
theorem single_raw (k : ℤ) (j i : Index E) (c : ℂ) (v : First E)
    (h : v k = c • P.raw e k (e i)) :
    ⟪B.single k j,v⟫_ℂ = c * (P.weight 0 k j * ⟪B.r k j,e i⟫_ℂ) := by
  rw [single_inner,h,inner_smul_right]
  congr 1
  change ⟪P.rebase e k (B.r k j),P.rebase e k (diagonal (P.basis k)
    (fun i => (P.weight 0 k i : ℂ)) (e i))⟫_ℂ = _
  rw [(P.rebase e k).inner_map_map,diagonal_inner]

theorem omega_off {k : ℤ} {j : Index E} {p : MeridianDensity.Modes (Index E)}
    (h : P.omega p.1 p.2 ≠ P.omega k j) : MeridianDensity.coord e (B.single k j) p = 0 := by
  rw [single_coord]
  split_ifs with hp
  · by_contra hn
    exact h (by rw [hp]; exact B.spectral k p.2 j hn)
  · rfl

theorem wave_single (r : ℝ) (k : ℤ) (j : Index E) (p : MeridianDensity.Modes (Index E)) :
    wave p.1 r * MeridianDensity.coord e (B.single k j) p =
      (Real.cos (k*r) + Real.sin (k*r) * Complex.I) * MeridianDensity.coord e (B.single k j) p := by
  rw [single_coord]
  split_ifs with hp
  · rw [hp]
    congr 1
    rw [wave,Complex.ofReal_cos,Complex.ofReal_sin,← Complex.exp_mul_I]
    congr 1
    push_cast
    ring
  · rw [mul_zero,mul_zero]

theorem coord_pos {k : ℤ} (h : 0 < k) (j : Index E) (p : MeridianDensity.Modes (Index E)) :
    MeridianDensity.coord e (B.axis k j) p = amplitude *
      (MeridianDensity.coord e (B.single k j) p + MeridianDensity.coord e (B.single (-k) j) p) := by
  rw [B.axis_pos h]
  change coordL e p _ = _
  rw [map_smul,map_add]
  rfl

theorem coord_neg {k : ℤ} (h : k < 0) (j : Index E) (p : MeridianDensity.Modes (Index E)) :
    MeridianDensity.coord e (B.axis k j) p = (Complex.I * amplitude) *
      (MeridianDensity.coord e (B.single k j) p - MeridianDensity.coord e (B.single (-k) j) p) := by
  rw [B.axis_neg h]
  change coordL e p _ = _
  rw [map_smul,map_sub]
  rfl

theorem axis_spectral (k : ℤ) (j : Index E) (p : MeridianDensity.Modes (Index E))
    (h : MeridianDensity.coord e (B.axis k j) p ≠ 0) : P.omega p.1 p.2 = P.omega k j := by
  by_contra hn
  have h₁ := B.omega_off hn
  have h₂ : MeridianDensity.coord e (B.single (-k) j) p = 0 :=
    B.omega_off (by rwa [omega_neg])
  apply h
  rcases lt_trichotomy k 0 with hk|rfl|hk
  · rw [B.coord_neg hk,h₁,h₂,sub_zero,mul_zero]
  · rw [B.axis_zero,h₁]
  · rw [B.coord_pos hk,h₁,h₂,add_zero,mul_zero]

theorem axis_rotate (r : ℝ) (k : ℤ) (j : Index E) (p : MeridianDensity.Modes (Index E)) :
    wave p.1 r * MeridianDensity.coord e (B.axis k j) p =
      (Real.cos (k*r) : ℂ) * MeridianDensity.coord e (B.axis k j) p -
        (Real.sin (k*r) : ℂ) * MeridianDensity.coord e (B.axis (-k) j) p := by
  have h₁ := B.wave_single r k j p
  have h₂ := B.wave_single r (-k) j p
  rw [Int.cast_neg,neg_mul,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg] at h₂
  have hI := Complex.I_mul_I
  rcases lt_trichotomy k 0 with hk|rfl|hk
  · rw [B.coord_neg hk,B.coord_pos (neg_pos.mpr hk),neg_neg]
    linear_combination (Complex.I*amplitude)*h₁ - (Complex.I*amplitude)*h₂ +
      amplitude * (Real.sin (k*r) : ℂ) * (MeridianDensity.coord e (B.single k j) p +
        MeridianDensity.coord e (B.single (-k) j) p) * hI
  · rw [B.axis_zero,h₁]
    simp
  · rw [B.coord_pos hk,B.coord_neg (neg_neg_of_pos hk),neg_neg]
    linear_combination amplitude*h₁ + amplitude*h₂

variable [NeZero (Module.finrank ℂ E)]

theorem orthonormal : Orthonormal ℂ
    (fun i : ℕ => B.axis (OU.channels E i).1 (OU.channels E i).2) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [axis_pair]
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  exact (Prod.ext_iff.symm.trans (OU.channels E).injective.eq_iff)

theorem complete : (Submodule.span ℂ
    (range (fun i : ℕ => B.axis (OU.channels E i).1 (OU.channels E i).2)))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  refine B.axis_total v fun k j => ?_
  have hm : B.axis k j ∈ Submodule.span ℂ
      (range (fun i : ℕ => B.axis (OU.channels E i).1 (OU.channels E i).2)) :=
    Submodule.subset_span ⟨(OU.channels E).symm (k,j),by dsimp only; rw [Equiv.apply_symm_apply]⟩
  exact Submodule.inner_right_of_mem_orthogonal hm hv

def basis : HilbertBasis ℕ ℂ (First E) :=
  HilbertBasis.mkOfOrthogonalEqBot B.orthonormal B.complete

theorem basis_apply (i : ℕ) :
    B.basis i = B.axis (OU.channels E i).1 (OU.channels E i).2 :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot B.orthonormal B.complete) i

theorem repr_apply (v : First E) (i : ℕ) : B.basis.repr v i =
    ⟪B.axis (OU.channels E i).1 (OU.channels E i).2,v⟫_ℂ := by
  rw [HilbertBasis.repr_apply_apply,basis_apply]

theorem basis_real (v : First E) (hv : OU.RealComponent P e v) (i : ℕ) :
    (B.basis.repr v i).im = 0 := by
  obtain ⟨a,c,hc,hr⟩ := hv
  rw [repr_apply]
  generalize OU.channels E i = p
  obtain ⟨k,j⟩ := p
  dsimp only
  rw [← Complex.conj_eq_iff_im]
  have hq (l : ℤ) := B.single_raw l j a (c l) v (hr l)
  have hw : ((P.weight 0 (-k) j : ℝ) : ℂ) * ⟪B.r (-k) j,e a⟫_ℂ =
      P.weight 0 k j * ⟪B.r k j,e a⟫_ℂ := by rw [weight_neg,B.even]
  have hi := B.real k a j
  rcases lt_trichotomy k 0 with hk|rfl|hk
  · rw [B.inner_neg hk,hq,hq,hw,hc]
    simp only [map_mul,map_sub,map_neg,Complex.conj_I,amplitude_conj,Complex.conj_ofReal,hi,
      Complex.conj_conj]
    ring
  · have h₀ := hc 0
    rw [neg_zero] at h₀
    rw [B.axis_zero,hq]
    simp only [map_mul,Complex.conj_ofReal,hi,← h₀]
  · rw [B.inner_pos hk,hq,hq,hw,hc]
    simp only [map_mul,map_add,amplitude_conj,Complex.conj_ofReal,hi,Complex.conj_conj]
    ring

omit [NeZero (Module.finrank ℂ E)] in
theorem single_mirror {v w : First E} (h : ∀ k, v (-k) = w k) (k : ℤ) (j : Index E) :
    ⟪B.single k j,w⟫_ℂ = ⟪B.single (-k) j,v⟫_ℂ := by
  rw [single_inner,single_inner,h,rebase_neg,B.even]

theorem basis_mirror (v w : First E) (h : ∀ k, v (-k) = w k) (i : ℕ) :
    B.basis.repr w i = OU.flipSign E i * B.basis.repr v i := by
  rw [repr_apply,repr_apply,OU.flipSign]
  generalize OU.channels E i = p
  obtain ⟨k,j⟩ := p
  dsimp only
  have h₁ := B.single_mirror h k j
  have h₂ := B.single_mirror h (-k) j
  rw [neg_neg] at h₂
  rcases lt_trichotomy k 0 with hk|rfl|hk
  · rw [B.inner_neg hk,B.inner_neg hk,h₁,h₂,ite_eq_left hk]
    push_cast
    ring
  · rw [neg_zero] at h₁
    rw [B.axis_zero,h₁,ite_eq_right (lt_irrefl 0),Complex.ofReal_one,one_mul]
  · rw [B.inner_pos hk,B.inner_pos hk,h₁,h₂,ite_eq_right (not_lt.mpr hk.le),Complex.ofReal_one]
    ring

/-- The adapted basis for the chaos isometry. -/
def axes : Axes P e where
  u := B.basis
  spectral i p hp := by
    rw [basis_apply] at hp
    exact B.axis_spectral _ _ p hp
  rotate r i p := by
    rw [basis_apply,basis_apply,OU.channel_mate]
    exact B.axis_rotate r _ _ p
  real := B.basis_real
  mirror := B.basis_mirror

end Eigen

end Ordered.RingLoop.Wiener
end
