-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsSize
public import Ordered.Proofs.CollarsSpin

/-!
# The two charts in cylinder coordinates

Sections 20, 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

open Ordered.Pressure

def area (R : ℝ) := 4 * Real.pi * R^2

def period (R : ℝ) := 2 * halfTime R

theorem area_nonneg (R : ℝ) : 0 ≤ area R := by unfold area; positivity

theorem period_pos {R : ℝ} (hR : 0 < R) : 0 < period R :=
  mul_pos (by norm_num) (halfTime_pos hR)

def collars (R w : ℝ) :=
  Icc 0 w ∪ Icc (halfTime R - w) (halfTime R + w) ∪ Icc (period R - w) (period R)

theorem width {R w : ℝ} (hw : 0 ≤ w) : volume.real (collars R w) ≤ 4*w := by
  unfold collars
  refine (measureReal_union_le _ _).trans
    ((add_le_add_left (measureReal_union_le _ _) _).trans ?_)
  rw [Real.volume_real_Icc_of_le hw, Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le (by linarith)]
  linarith

/-- Width w is measured in physical time and need not shrink with R. -/
structure Mask (R w : ℝ) where
  χ : ℝ → ℝ
  continuous : Continuous χ
  range : ∀ t, χ t ∈ Icc (0 : ℝ) 1
  one : ∀ t ∈ Icc (0 : ℝ) (period R), t ∉ collars R w → χ t = 1
  nonneg : 0 ≤ w

namespace Mask

variable {R w x : ℝ} (U : Mask R w) (Φ : Flat)

def patch (x t : ℝ) := profile R t + U.χ t * (x - profile R t)

theorem continuous_patch (x : ℝ) : Continuous (U.patch x) := by
  unfold patch
  exact (continuous_profile R).add (U.continuous.mul (continuous_const.sub (continuous_profile R)))

theorem patch_mem (hR : 0 < R) (hx : x ∈ Icc (1 : ℝ) 5)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (period R)) : U.patch x t ∈ Icc (1 : ℝ) 5 := by
  have hp := profile_mem hR ht
  have hu := U.range t
  unfold patch
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx.1 hu.1,
      mul_le_mul_of_nonneg_left hp.1 (sub_nonneg.mpr hu.2)]
  · linarith [mul_le_mul_of_nonneg_left hx.2 hu.1,
      mul_le_mul_of_nonneg_left hp.2 (sub_nonneg.mpr hu.2)]

theorem patch_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (period R)) (hne : t ∉ collars R w) :
    U.patch x t = x := by rw [patch, U.one t ht hne]; ring

/-- The physical chart volume element includes the full third power.
The chart integrands vanish wherever the masked profile equals p. -/
def physical (x t : ℝ) :=
  area R * (profile R t)^3 * (Φ.bulk (U.patch x t / profile R t) - Φ.bulk 1)

def curved (S : ℝ → ℝ → ℝ) (x t : ℝ) :=
  area R * (profile R t)^3 * (S (profile R t) (U.patch x t) - S (profile R t) (profile R t))

def target (x t : ℝ) := area R * Φ.bulk (U.patch x t) - area R * Φ.bulk (profile R t)

theorem off_chart (S : ℝ → ℝ → ℝ) (hR : 0 < R) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (period R)) (h : U.χ t = 0) :
    U.physical Φ x t = 0 ∧ U.curved S x t = 0 := by
  have hp : 0 < profile R t := zero_lt_one.trans_le (profile_mem hR ht).1
  simp [physical,curved,patch,h,div_self hp.ne']

theorem physical_int (hR : 0 < R) (hx : x ∈ Icc (1 : ℝ) 5) :
    IntegrableOn (U.physical Φ x) (Ioc 0 (period R)) := by
  have hr : ContinuousOn (fun t => U.patch x t / profile R t) (Icc 0 (period R)) :=
    (U.continuous_patch x).continuousOn.div (continuous_profile R).continuousOn
      (fun _ ht => (zero_lt_one.trans_le (profile_mem hR ht).1).ne')
  have hf := Φ.cont.comp hr
    (fun _ ht => div_ratios (U.patch_mem hR hx ht) (profile_mem hR ht))
  have hc : ContinuousOn (U.physical Φ x) (Icc 0 (period R)) :=
    (continuousOn_const.mul ((continuous_profile R).continuousOn.pow 3)).mul
      (hf.sub continuousOn_const)
  exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem patch_int (hR : 0 < R) (hx : x ∈ Icc (1 : ℝ) 5) :
    IntegrableOn (fun t => area R * Φ.bulk (U.patch x t)) (Ioc 0 (period R)) := by
  have hc : ContinuousOn (fun t => area R * Φ.bulk (U.patch x t)) (Icc 0 (period R)) :=
    continuousOn_const.mul (Φ.cont.comp (U.continuous_patch x).continuousOn
      (fun _ ht => in_ratios (U.patch_mem hR hx ht)))
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem base_int (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun t => area R * Φ.bulk (profile R t)) (Ioc 0 (period R)) := by
  have hc : ContinuousOn (fun t => area R * Φ.bulk (profile R t)) (Icc 0 (period R)) :=
    continuousOn_const.mul (on_profile hR (Φ.cont.mono fun _ => in_ratios))
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Area gain from replacing the constant only on the three intervals
in the reflected parametrization. -/
theorem replace {B : ℝ} (hR : 0 < R) (hx : x ∈ Icc (1 : ℝ) 5)
    (hb : ∀ a ∈ Icc (1 : ℝ) 5, |Φ.bulk a| ≤ B) :
    |(∫ t in Ioc 0 (period R), U.target Φ x t) -
      contrast R (fun a => area R * Φ.bulk a) x| ≤ (2 * area R * B) * (4*w) := by
  have hp := period_pos hR
  have ha := area_nonneg R
  have hB := (abs_nonneg _).trans (hb x hx)
  let f := fun t => area R * Φ.bulk (U.patch x t) - area R * Φ.bulk x
  have hconst : IntegrableOn (fun _ => area R * Φ.bulk x) (Ioc 0 (period R)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have he : (∫ t in Ioc 0 (period R), U.target Φ x t) -
      contrast R (fun a => area R * Φ.bulk a) x = ∫ t in Ioc 0 (period R), f t := by
    unfold target contrast f
    rw [show 2 * halfTime R = period R from rfl]
    dsimp only
    rw [intervalIntegral.integral_of_le hp.le, integral_sub (U.patch_int Φ hR hx) (base_int Φ R hR),
      integral_sub (U.patch_int Φ hR hx) hconst, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le hp.le, sub_zero]
    ring
  let E := Ioc (0 : ℝ) (period R) ∩ collars R w
  have hsub : E ⊆ Ioc 0 (period R) := inter_subset_left
  have hz (t : ℝ) (ht : t ∈ Ioc 0 (period R) \ E) : f t = 0 := by
    have hne : t ∉ collars R w := fun h => ht.2 ⟨ht.1,h⟩
    unfold f
    rw [U.patch_eq (Ioc_subset_Icc_self ht.1) hne,sub_self]
  have hw : volume.real E ≤ 4*w :=
    (measureReal_mono (show E ⊆ collars R w from inter_subset_right)
      (by unfold collars; finiteness)).trans (width U.nonneg)
  rw [he, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub hz,
    ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (lt_of_le_of_lt (measure_mono hsub)
    measure_Ioc_lt_top) ?_).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  intro t ht
  rw [Real.norm_eq_abs]
  unfold f
  have h₁ := hb _ (U.patch_mem hR hx (Ioc_subset_Icc_self ht.1))
  rw [← mul_sub, abs_mul, abs_of_nonneg ha]
  have h₂ := (abs_sub _ _).trans (add_le_add h₁ (hb x hx))
  linarith [mul_le_mul_of_nonneg_left h₂ ha]

end Mask
/-- Scalar composition through the intermediate mass 1/p. The change
of the residual in the second term is essential for the cancellation. -/
theorem scalar_chain (k b u v j j' h h' t t' : ℝ) :
    scalar k b (u+v) j (h+h') (t+t') =
      scalar k b u j h t +
      scalar k (b + 6*k*u + 48*k^2*(j-j')) v j' h' t' := by
  unfold scalar
  ring

/-- Uniform row estimate supplied by §19 after scalar composition. -/
def Curvature (Φ : Flat) (R c : ℝ) (S : ℝ → ℝ → ℝ) := ∀ p ∈ Icc (1 : ℝ) 5,
  ∀ a ∈ Icc (1 : ℝ) 5, |S p a - Φ.S p a| ≤ c / R^2

def curvatureCost (c : ℝ) := 4 * Real.pi * 125 * (2*c) * (2*Real.log 5)

namespace Mask

variable {R w x c : ℝ} (U : Mask R w) (Φ : Flat) {S : ℝ → ℝ → ℝ}

theorem pointwise (hR : 0 < R) (hx : x ∈ Icc (1 : ℝ) 5)
    (h : Curvature Φ R c S) {t : ℝ} (ht : t ∈ Icc 0 (period R)) :
    |U.physical Φ x t + U.curved S x t - U.target Φ x t| ≤
      area R * 125 * (2 * (c/R^2)) := by
  have hp := profile_mem hR ht
  have ha := U.patch_mem hR hx ht
  let p := profile R t
  let a := U.patch x t
  have he := Φ.bulk_scale ha hp
  change Φ.bulk a - Φ.bulk p = p ^ 3 * (Φ.bulk (a/p) - Φ.bulk 1 + (Φ.S p a - Φ.S p p)) at he
  have heq : U.physical Φ x t + U.curved S x t - U.target Φ x t =
      area R * p^3 * ((S p a - Φ.S p a) - (S p p - Φ.S p p)) := by
    change area R * p^3 * (Φ.bulk (a/p) - Φ.bulk 1) + area R * p^3 * (S p a - S p p)
      - (area R * Φ.bulk a - area R * Φ.bulk p) = _
    rw [← mul_sub, he]
    ring
  have h₀ : 0 ≤ p := zero_le_one.trans hp.1
  have hA := area_nonneg R
  rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hA (pow_nonneg h₀ 3))]
  apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
  · apply mul_le_mul_of_nonneg_left _ hA
    exact (pow_le_pow_left₀ h₀ hp.2 3).trans_eq (by norm_num)
  · rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (h _ hp _ ha) (h _ hp _ hp))

/-- The pointwise O(1/R²) comparison costs O(R) in physical volume. -/
theorem curvature (hR : 0 < R) (hx : x ∈ Icc (1 : ℝ) 5)
    (h : Curvature Φ R c S) (hi : IntegrableOn (U.curved S x) (Ioc 0 (period R))) :
    |(∫ t in Ioc 0 (period R), U.physical Φ x t) + (∫ t in Ioc 0 (period R), U.curved S x t)
      - ∫ t in Ioc 0 (period R), U.target Φ x t| ≤ curvatureCost c * R := by
  have hp := U.physical_int Φ hR hx
  have ht : IntegrableOn (U.target Φ x) (Ioc 0 (period R)) :=
    (U.patch_int Φ hR hx).sub (base_int Φ R hR)
  have hsum : IntegrableOn (fun t => U.physical Φ x t + U.curved S x t)
      (Ioc 0 (period R)) := hp.add hi
  rw [← integral_add hp hi, ← integral_sub hsum ht, ← Real.norm_eq_abs]
  have he : area R * 125 * (2 * (c / R^2)) * volume.real (Ioc 0 (period R)) =
      curvatureCost c * R := by
    rw [Real.volume_real_Ioc_of_le (period_pos hR).le, sub_zero]
    unfold period halfTime area curvatureCost
    field_simp
  refine le_trans ?_ he.le
  exact norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (fun t ht => by
    rw [Real.norm_eq_abs]; exact U.pointwise Φ hR hx h (Ioc_subset_Icc_self ht))

end Mask

/-- Distance in cylinder time from the nearer end of either arc. -/
def gap (R t : ℝ) := min |t| (min |t-halfTime R| |t-period R|)

/-- One explicit Lipschitz cutoff, with unchanged buffers of width b and
a transition of the same width. A smooth mask is also admitted by Mask. -/
def ramp (R : ℝ) {b : ℝ} (hb : 0 < b) : Mask R (2*b) where
  χ t := max 0 (min 1 ((gap R t - b)/b))
  continuous := by unfold gap; fun_prop
  range t := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  nonneg := by positivity
  one t ht hn := by
    have h₀ : 2*b < t := lt_of_not_ge (fun h => hn (.inl (.inl ⟨ht.1,h⟩)))
    have h₁ : 2*b ≤ |t - halfTime R| := by
      apply le_of_not_gt
      intro h
      obtain ⟨hl,hr⟩ := abs_lt.mp h
      exact hn (.inl (.inr ⟨by linarith,by linarith⟩))
    have h₂ : t < period R-2*b := lt_of_not_ge (fun h => hn (.inr ⟨h,ht.2⟩))
    have hgap : 2*b ≤ gap R t :=
      le_min (h₀.le.trans (le_abs_self _)) (le_min h₁ (by linarith [neg_le_abs (t-period R)]))
    rw [min_eq_left ((le_div_iff₀ hb).mpr (by linarith)), max_eq_right zero_le_one]

theorem ramp_buffer (R t : ℝ) {b : ℝ} (hb : 0 < b) (ht : gap R t ≤ b) (x : ℝ) :
    (ramp R hb).patch x t = profile R t := by
  have h : (ramp R hb).χ t = 0 :=
    max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hb.le))
  rw [Mask.patch, h, zero_mul, add_zero]

end Ordered.Collars
