-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFrame

/-! The two reflection planes of a cubic torus. The integral of a local weight splits into two half integrals which are coupled by the crossing bonds only. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField

namespace DyadicCut

section Core
variable {S A : Type} [Fintype S] [Fintype A]

/-- Coordinates on the two halves. -/
def join (e : A ⊕ A ≃ S) : (A → ℝ) × (A → ℝ) ≃ᵐ (S → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : A ⊕ A => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)

theorem join_apply (e : A ⊕ A ≃ S) (u : (A → ℝ) × (A → ℝ)) (z : A ⊕ A) :
    join e u (e z) = Sum.elim u.1 u.2 z := by
  unfold join
  rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  cases z <;> rfl

theorem join_preserving (e : A ⊕ A ≃ S) : MeasurePreserving (join e) :=
  (volume_measurePreserving_piCongrLeft (fun _ : S => ℝ) e).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : A ⊕ A => ℝ))

/-- The weight of one half. The diagonal part of the crossing bonds is included. -/
def half (K : A → A → ℝ) (β : A → ℝ) (c : ℝ) (φ : A → ℝ → ℝ) (u : A → ℝ) : ℝ :=
  Real.sqrt c * Real.exp (-((∑ a, φ a (u a)) + (∑ a, ∑ b, K a b*(u a - u b)^2)/4 +
    ∑ a, β a*u a^2/2))

def cross {n : ℕ} (r : Fin n ≃ A) (β : A → ℝ) (u : A → ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (β (r i)) * u (r i)

theorem half_measurable {K : A → A → ℝ} {β : A → ℝ} {c : ℝ} {φ : A → ℝ → ℝ}
    (h : ∀ a, Measurable (φ a)) : Measurable (half K β c φ) := by
  unfold half
  have h' (a : A) : Measurable fun u : A → ℝ => φ a (u a) := (h a).comp (measurable_pi_apply a)
  fun_prop

theorem cross_measurable {n : ℕ} (r : Fin n ≃ A) (β : A → ℝ) : Measurable (cross r β) := by
  unfold cross
  fun_prop

variable [DecidableEq A]

theorem core (e : A ⊕ A ≃ S) {n : ℕ} (r : Fin n ≃ A) {J : S → S → ℝ} {K : A → A → ℝ}
    {β : A → ℝ} (hβ : ∀ a, 0 ≤ β a) (h₁ : ∀ a b, J (e (.inl a)) (e (.inl b)) = K a b)
    (h₂ : ∀ a b, J (e (.inr a)) (e (.inr b)) = K a b)
    (h₃ : ∀ a b, J (e (.inl a)) (e (.inr b)) = if a = b then β a else 0)
    (h₄ : ∀ a b, J (e (.inr a)) (e (.inl b)) = if a = b then β a else 0)
    {c : ℝ} (hc : 0 ≤ c) {ψ : S → ℝ → ℝ} {φ χ : A → ℝ → ℝ}
    (hφ : ∀ a, ψ (e (.inl a)) = φ a) (hχ : ∀ a, ψ (e (.inr a)) = χ a) :
    Bond.partition volume (cross r β) (half K β c φ) (half K β c χ) =
      c * ∫ x : S → ℝ, Real.exp (-((∑ i, ψ i (x i)) + (∑ i, ∑ j, J i j*(x i - x j)^2)/4)) := by
  rw [← (join_preserving e).integral_comp (join e).measurableEmbedding,← integral_const_mul]
  unfold Bond.partition
  rw [← Measure.volume_eq_prod]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  have hs (f : S → ℝ) : ∑ i, f i = ∑ a, f (e (.inl a)) + ∑ a, f (e (.inr a)) := by
    rw [← e.sum_comp,Fintype.sum_sum_type]
  have hp : ∏ i, Real.exp (cross r β u.1 i * cross r β u.2 i) =
      Real.exp (∑ a, β a*(u.1 a*u.2 a)) := by
    rw [← Real.exp_sum,← r.sum_comp]
    refine congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_)
    unfold cross
    calc
      _ = (Real.sqrt (β (r i)) * Real.sqrt (β (r i))) * (u.1 (r i)*u.2 (r i)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hβ _)]
  rw [hp]
  unfold half
  rw [show ∀ a b x y z : ℝ, a*x*(b*y)*z = (a*b)*(x*y*z) by intros; ring,
    Real.mul_self_sqrt hc,← Real.exp_add,← Real.exp_add]
  congr 2
  simp only [hs,join_apply,Sum.elim_inl,Sum.elim_inr,h₁,h₂,h₃,h₄,hφ,hχ,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_add_distrib]
  have hx : ∑ a, β a*(u.1 a*u.2 a) = ∑ a, β a*u.1 a^2/2 + ∑ a, β a*u.2 a^2/2 -
      (∑ a, β a*(u.1 a-u.2 a)^2)/4 - (∑ a, β a*(u.2 a-u.1 a)^2)/4 := by
    simp only [Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hx]
  ring

end Core

section Planes
variable {N : ℕ} [NeZero N] {m : ℕ} (d : Fin 3) (k : ZMod N)

/-- The sites between the two planes. -/
abbrev Half (m : ℕ) (d : Fin 3) (k : ZMod N) := {x : Site N // (x d - k).val < m}

theorem flip_far (hN : N = 2*m) {x : Site N} (hx : (x d - k).val < m) :
    ¬ (Site.flip d k x d - k).val < m := by
  rw [Site.flip_val]; omega

theorem flip_close (hN : N = 2*m) {x : Site N} (hx : ¬ (x d - k).val < m) :
    (Site.flip d k x d - k).val < m := by
  rw [Site.flip_val]
  have := (x d - k).val_lt
  omega

def halves (hN : N = 2*m) : Half m d k ⊕ Half m d k ≃ Site N where
  toFun := Sum.elim (fun x => x.1) (fun x => Site.flip d k x.1)
  invFun x := if h : (x d - k).val < m then .inl ⟨x,h⟩ else
    .inr ⟨Site.flip d k x,flip_close d k hN h⟩
  left_inv z := by
    rcases z with x | x
    · exact dif_pos x.2
    · simp only [Sum.elim_inr,flip_far d k hN x.2,dite_false,Site.flip_flip d k x.1]
  right_inv x := by
    by_cases h : (x d - k).val < m
    · simp only [h,dite_true,Sum.elim_inl]
    · simp only [h,dite_false,Sum.elim_inr,Site.flip_flip d k x]

omit [NeZero N] in
theorem flip_add (x : Site N) (j : Fin 3) (z : ZMod N) : Site.flip d k (x + Pi.single j z) =
    Site.flip d k x + Pi.single j (if j = d then -z else z) := by
  funext i
  by_cases hi : i = d
  · subst i
    by_cases hj : j = d
    · subst j; simp [Site.flip]; ring
    · simp [Site.flip,hj,Pi.single_eq_of_ne (Ne.symm hj)]
  · by_cases hj : j = d
    · subst j; simp [Site.flip,hi]
    · simp [Site.flip,hi,hj]

omit [NeZero N] in
theorem near_step {x y : Site N} : Near x y ↔ ∃ j : Fin 3, ∃ z : ZMod N, (z = 1 ∨ z = -1) ∧
    y = x + Pi.single j z := by
  constructor
  · rintro ⟨j,h | h⟩
    · exact ⟨j,1,.inl rfl,h⟩
    · exact ⟨j,-1,.inr rfl,by rw [h,Pi.single_neg,sub_eq_add_neg]⟩
  · rintro ⟨j,z,rfl | rfl,h⟩
    · exact ⟨j,.inl h⟩
    · exact ⟨j,.inr (by rw [h,Pi.single_neg,sub_eq_add_neg])⟩

omit [NeZero N] in
theorem near_flip_of {x y : Site N} (h : Near x y) : Near (Site.flip d k x) (Site.flip d k y) := by
  obtain ⟨j,z,hz,rfl⟩ := near_step.mp h
  refine near_step.mpr ⟨j,_,?_,flip_add d k x j z⟩
  split
  · rcases hz with rfl | rfl
    · exact .inr rfl
    · exact .inl (neg_neg _)
  · exact hz

omit [NeZero N] in
theorem near_flip {x y : Site N} : Near (Site.flip d k x) (Site.flip d k y) ↔ Near x y := by
  refine ⟨fun h => ?_,near_flip_of d k⟩
  have h' := near_flip_of d k h
  rwa [Site.flip_flip d k x,Site.flip_flip d k y] at h'

omit [NeZero N] in
theorem near_comm {x y : Site N} : Near x y ↔ Near y x := by
  have h : ∀ {x y : Site N}, Near x y → Near y x := by
    rintro x y ⟨j,h | h⟩
    · exact ⟨j,.inr (by rw [h,add_sub_cancel_right])⟩
    · exact ⟨j,.inl (by rw [h,sub_add_cancel])⟩
  exact ⟨h,h⟩

theorem val_succ (a : ZMod N) : (a+1).val = (a.val+1) % N := by
  rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.add_mod_mod]

/-- A bond through a plane joins a site to its mirror image. -/
theorem near_cross (hN : N = 2*m) {x y : Site N} (hx : (x d - k).val < m)
    (hy : (y d - k).val < m) (h : Near x (Site.flip d k y)) : x = y := by
  have hf := Site.flip_val d k y
  have ho (i : Fin 3) (hi : i ≠ d) : Site.flip d k y i = y i := by simp [Site.flip,hi]
  obtain ⟨j,h⟩ := h
  have hj : j = d := by
    by_contra hj
    have he : Site.flip d k y d = x d := by
      rcases h with h | h <;> rw [h] <;> simp [Pi.single_eq_of_ne (Ne.symm hj)]
    rw [he] at hf
    omega
  subst j
  have hv : (x d - k).val = (y d - k).val := by
    rcases h with h | h
    · have he : Site.flip d k y d - k = (x d - k) + 1 := by rw [h]; simp; ring
      rw [he,val_succ,Nat.mod_eq_of_lt (by omega)] at hf
      omega
    · have he : x d - k = (Site.flip d k y d - k) + 1 := by rw [h]; simp; ring
      have hq := congrArg ZMod.val he
      rw [val_succ,hf] at hq
      rcases Nat.eq_zero_or_pos (y d - k).val with h0 | h0
      · rw [h0,show N-1-0+1 = N by omega,Nat.mod_self] at hq
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hq
        omega
  funext i
  by_cases hi : i = d
  · subst i
    exact sub_left_injective (ZMod.val_injective N hv)
  · rw [← ho i hi]
    rcases h with h | h <;> rw [h] <;> simp [Pi.single_eq_of_ne hi]

end Planes

section Weights
variable {n : ℕ} (G : Collars.Grid (Fin n)) (E : Reference)

/-- One site of the local action with its vacuum energy and the mass one. -/
def site (E : Reference) (v k b t : ℝ) : ℝ :=
  v*t^2/2 + v*(k*Scale.wick E.γ t true + (b+48*k^2*E.j)*Scale.wick E.γ t false) -
    v*Collars.vacuum k E.h E.tri

theorem site_measurable (v k b : ℝ) : Measurable (site E v k b) := by
  unfold site Scale.wick
  simp only [Bool.false_eq_true,ite_true,ite_false]
  fun_prop

variable {G}

/-- The local pressure as one Lebesgue integral. -/
theorem lebesgue {J : Fin n → Fin n → ℝ} (F : Free G J) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k b : Fin n → ℝ, (∀ i, 0 < k i) →
      Real.exp (G.localPressure E.rows k b) = c * ∫ x : Fin n → ℝ,
        Real.exp (-((∑ i, site E (G.w i) (k i) (b i) (x i)) +
          (∑ i, ∑ j, J i j*(x i - x j)^2)/4)) := by
  obtain ⟨z,hz⟩ := F.density
  refine ⟨z.toReal,ENNReal.toReal_nonneg,fun k b hk => ?_⟩
  let := F.prob
  have hp : 0 < ∫ x, Real.exp (-G.localAction E.rows k b x) ∂G.μ := by
    have he : (∫ x, Real.exp (-G.localAction E.rows k b x) ∂G.μ) =
        Real.exp (-Scale.single G.w (G.offset E.rows k b)) * G.Z k (G.residual E.rows k b) := by
      unfold Collars.Grid.Z Collars.Grid.weightFn
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [Collars.Grid.action_change,← Real.exp_add]
      congr 1
      ring
    rw [he]
    exact mul_pos (Real.exp_pos _) (G.partition_pos _ _ hk)
  have hm : Measurable fun x : Fin n → ℝ => ENNReal.ofReal (Real.exp (-quadratic G.w J x)) := by
    unfold quadratic
    fun_prop
  unfold Collars.Grid.localPressure
  rw [Real.exp_add,Real.exp_log hp,hz,integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    smul_eq_mul,mul_assoc]
  congr 1
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,← Real.exp_add,← Real.exp_add]
  congr 1
  unfold quadratic Collars.Grid.localAction Scale.single site
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_div,Reference.rows]
  ring

end Weights

end DyadicCut

/-- Reflection in two parallel planes of a cubic torus. -/
def cubic_cuts{H lam : ℝ} (hl : 0 < lam) (mu : ℝ) {D : Dilation H 1} (T : Torus D)
    (hT : CubicTorus D.big D.E T.m T.label T.ε) : T.Cuts lam mu := by
  classical
  intro a ha d k
  let := T.nz
  apply Classical.choice
  have hN : 2*T.m = 2*T.m := rfl
  let e := (DyadicCut.halves d k hN).trans T.label.symm
  let J (i j : Fin D.n) := if Near (T.label i) (T.label j) then T.ε else 0
  let K (x y : DyadicCut.Half T.m d k) := if Near x.1 y.1 then T.ε else 0
  let β (x : DyadicCut.Half T.m d k) := if Near x.1 (Site.flip d k x.1) then T.ε else 0
  have hβ (x) : 0 ≤ β x := by
    dsimp only [β]; split
    · exact hT.step.le
    · exact le_rfl
  have hl' (x : DyadicCut.Half T.m d k) : T.label (e (.inl x)) = x.1 := T.label.apply_symm_apply _
  have hr' (x : DyadicCut.Half T.m d k) : T.label (e (.inr x)) = Site.flip d k x.1 :=
    T.label.apply_symm_apply _
  have h₃ (x y : DyadicCut.Half T.m d k) : (if Near x.1 (Site.flip d k y.1) then T.ε else 0) =
      if x = y then β x else 0 := by
    by_cases hxy : x = y
    · subst y; simp only [β,ite_true]
    · rw [ite_eq_right hxy,ite_eq_right]
      exact fun h => hxy (Subtype.ext (DyadicCut.near_cross d k hN x.2 y.2 h))
  obtain ⟨c,hc,hZ⟩ := DyadicCut.lebesgue D.E hT.free
  let r := (Fintype.equivFin (DyadicCut.Half T.m d k)).symm
  let φ (q : DyadicCut.Half T.m d k → ℝ) (x : DyadicCut.Half T.m d k) : ℝ → ℝ :=
    DyadicCut.site D.E (T.ε^3) (lam*q x) (dFlat lam mu (q x)/2)
  have hφ (q) (x) : Measurable (φ q x) := DyadicCut.site_measurable _ _ _ _
  have key (q : Site (2*T.m) → ℝ) (hq : ∀ i, q i ∈ ratios) :
      Bond.partition volume (DyadicCut.cross r β) (DyadicCut.half K β c (φ fun x => q x.1))
        (DyadicCut.half K β c (φ fun x => q (Site.flip d k x.1))) =
      Real.exp (T.integral lam mu q) := by
    rw [show T.integral lam mu q = D.big.localPressure D.E.rows (fun i => lam*q (T.label i))
      (fun i => dFlat lam mu (q (T.label i))/2) from rfl,
      hZ _ _ (fun i => mul_pos hl ((by norm_num : (0:ℝ)<1/5).trans_le (hq _).1))]
    refine (DyadicCut.core e r (J := J) hβ ?_ ?_ ?_ ?_ hc
      (ψ := fun i => DyadicCut.site D.E (D.big.w i) (lam*q (T.label i))
        (dFlat lam mu (q (T.label i))/2)) ?_ ?_)
    · intro x y; simp only [J,K,hl']
    · intro x y; simp only [J,K,hr',DyadicCut.near_flip]
    · intro x y; simp only [J,hl',hr']; exact h₃ x y
    · intro x y
      simp only [J,hl',hr',DyadicCut.near_comm (x := Site.flip d k x.1)]
      rw [h₃ y x]
      by_cases hxy : x = y
      · subst y; rfl
      · rw [ite_eq_right hxy,ite_eq_right (Ne.symm hxy)]
    · intro x; simp only [φ,hl',hT.volume]
    · intro x; simp only [φ,hr',hT.volume]
  have hL (x : DyadicCut.Half T.m d k) : Site.left T.m d k x.1 = x.1 := ite_eq_left x.2
  have hR (x : DyadicCut.Half T.m d k) : Site.right T.m d k x.1 = Site.flip d k x.1 := ite_eq_left x.2
  have hL' (x : DyadicCut.Half T.m d k) : Site.left T.m d k (Site.flip d k x.1) = x.1 :=
    (ite_eq_right (DyadicCut.flip_far d k hN x.2)).trans (Site.flip_flip d k x.1)
  have hR' (x : DyadicCut.Half T.m d k) : Site.right T.m d k (Site.flip d k x.1) = Site.flip d k x.1 :=
    ite_eq_right (DyadicCut.flip_far d k hN x.2)
  exact ⟨{
    Ω := DyadicCut.Half T.m d k → ℝ
    measurable := inferInstance
    μ := volume
    sigma := inferInstance
    n := _
    boundary := DyadicCut.cross r β
    f := DyadicCut.half K β c (φ fun x => a x.1)
    g := DyadicCut.half K β c (φ fun x => a (Site.flip d k x.1))
    hq := DyadicCut.cross_measurable r β
    hf := DyadicCut.half_measurable (hφ _)
    hg := DyadicCut.half_measurable (hφ _)
    original := key a ha
    left := by
      rw [← key (a ∘ Site.left T.m d k) (fun i => ha _)]
      simp only [Function.comp_apply,hL,hL']
    right := by
      rw [← key (a ∘ Site.right T.m d k) (fun i => ha _)]
      simp only [Function.comp_apply,hR,hR'] }⟩

end Ordered.Profile.Built
end
