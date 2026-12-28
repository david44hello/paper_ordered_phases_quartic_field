-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsRows
public import Std.Tactic.BVDecide.Normalize.Prop

/-! Composition of square integrable kernels on a finite measure space, and stability of the resolvent identity in the Hilbert-Schmidt norm. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Charts

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

namespace Square

def comp (μ : Measure X) (A B : X × X → ℝ) (p : X × X) := ∫ z, A (p.1,z) * B (z,p.2) ∂μ
def lcomp (μ : Measure X) (A B : X × X → ℝ≥0∞) (p : X × X) := ∫⁻ z, A (p.1,z) * B (z,p.2) ∂μ
def weigh (A : X × X → ℝ) (θ : X → ℝ) (p : X × X) := A p * θ p.2

variable [IsFiniteMeasure μ] {A B C : X × X → ℝ} {a b c : X × X → ℝ≥0∞}

theorem lcomp_meas (ha : Measurable a) (hb : Measurable b) : Measurable (lcomp μ a b) := by
  have h : Measurable (fun p : (X × X) × X => a (p.1.1,p.2) * b (p.2,p.1.2)) :=
    (ha.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hb.comp (measurable_snd.prodMk measurable_fst.snd))
  exact h.lintegral_prod_right'

theorem comp_meas (hA : Measurable A) (hB : Measurable B) : Measurable (comp μ A B) := by
  have h : Measurable (fun p : (X × X) × X => A (p.1.1,p.2) * B (p.2,p.1.2)) :=
    (hA.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hB.comp (measurable_snd.prodMk measurable_fst.snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- Cauchy-Schwarz, first in the middle variable. -/
theorem lcomp_pointwise (ha : Measurable a) (hb : Measurable b) (p : X × X) :
    lcomp μ a b p ^ 2 ≤ (∫⁻ z, a (p.1,z)^2 ∂μ) * (∫⁻ z, b (z,p.2)^2 ∂μ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩)
    (f := fun z => a (p.1,z)) (g := fun z => b (z,p.2))
    (ha.comp (measurable_const.prodMk measurable_id)).aemeasurable
    (hb.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have h2 := pow_le_pow_left₀ zero_le h 2
  refine h2.trans (le_of_eq ?_)
  have hh (x : ℝ≥0∞) : (x^(1/(2:ℝ)))^2 = x := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  rw [mul_pow,hh,hh]
  simp only [ENNReal.rpow_ofNat]

theorem lcomp_square (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ p, lcomp μ a b p ^ 2 ∂μ.prod μ) ≤
      (∫⁻ p, a p ^ 2 ∂μ.prod μ) * (∫⁻ p, b p ^ 2 ∂μ.prod μ) := by
  refine (lintegral_mono fun p => lcomp_pointwise ha hb p).trans (le_of_eq ?_)
  have h1 : Measurable (fun x => ∫⁻ z, a (x,z)^2 ∂μ) := (ha.pow_const 2).lintegral_prod_right'
  have h2 : Measurable (fun y => ∫⁻ z, b (z,y)^2 ∂μ) := (hb.pow_const 2).lintegral_prod_left'
  rw [lintegral_prod_mul h1.aemeasurable h2.aemeasurable,
    lintegral_prod _ (ha.pow_const 2).aemeasurable,
    lintegral_prod_symm _ (hb.pow_const 2).aemeasurable]

theorem square_norm (hA : Measurable A) :
    eLpNorm A 2 (μ.prod μ) ^ 2 = ∫⁻ p, ‖A p‖ₑ ^ 2 ∂μ.prod μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := A) (μ := μ.prod μ) (p := 2) (by norm_num)
  simpa using h hA.aestronglyMeasurable

theorem comp_norm (hA : Measurable A) (hB : Measurable B) :
    eLpNorm (comp μ A B) 2 (μ.prod μ) ≤
      eLpNorm A 2 (μ.prod μ) * eLpNorm B 2 (μ.prod μ) := by
  refine (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).mp ?_
  rw [mul_pow,square_norm (comp_meas hA hB),square_norm hA,square_norm hB]
  refine le_trans (lintegral_mono fun p => ?_) (lcomp_square hA.eNorm hB.eNorm)
  refine pow_le_pow_left₀ zero_le ?_ 2
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  simp only [lcomp,eNorm_mul]

theorem comp_mem (hA : Measurable A) (hB : Measurable B) (h1 : MemLp A 2 (μ.prod μ))
    (h2 : MemLp B 2 (μ.prod μ)) : MemLp (comp μ A B) 2 (μ.prod μ) :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
    ((comp_norm hA hB).trans_lt (ENNReal.mul_lt_top h1.eLpNorm_lt_top h2.eLpNorm_lt_top))

theorem square_finite (hA : Measurable A) (h : MemLp A 2 (μ.prod μ)) : (∫⁻ p, ‖A p‖ₑ ^ 2 ∂μ.prod μ) < ∞ := by
  rw [← square_norm hA]
  exact ENNReal.pow_lt_top h.eLpNorm_lt_top

theorem middle_int (hA : Measurable A) (hB : Measurable B) (h1 : MemLp A 2 (μ.prod μ))
    (h2 : MemLp B 2 (μ.prod μ)) :
    ∀ᵐ p ∂μ.prod μ, Integrable (fun z => A (p.1,z) * B (z,p.2)) μ := by
  have hf := (lcomp_square (μ := μ) hA.eNorm hB.eNorm).trans_lt
    (ENNReal.mul_lt_top (square_finite hA h1) (square_finite hB h2))
  have hm := (lcomp_meas (μ := μ) hA.eNorm hB.eNorm).pow_const 2
  filter_upwards [ae_lt_top hm hf.ne] with p hp
  refine ⟨((hA.comp (measurable_const.prodMk measurable_id)).mul
    (hB.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable,?_⟩
  have h : lcomp μ (fun p => ‖A p‖ₑ) (fun p => ‖B p‖ₑ) p < ∞ := by
    by_contra hh
    rw [not_lt,top_le_iff] at hh
    simp [hh] at hp
  simpa only [HasFiniteIntegral,lcomp,eNorm_mul] using h

theorem comp_sub_left (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (h1 : MemLp A 2 (μ.prod μ)) (h2 : MemLp B 2 (μ.prod μ)) (h3 : MemLp C 2 (μ.prod μ)) :
    comp μ (A-B) C =ᵐ[μ.prod μ] comp μ A C - comp μ B C := by
  filter_upwards [middle_int hA hC h1 h3,middle_int hB hC h2 h3] with p hp hq
  simp only [comp,Pi.sub_apply,sub_mul]
  exact integral_sub hp hq

theorem comp_sub_right (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (h1 : MemLp A 2 (μ.prod μ)) (h2 : MemLp B 2 (μ.prod μ)) (h3 : MemLp C 2 (μ.prod μ)) :
    comp μ C (A-B) =ᵐ[μ.prod μ] comp μ C A - comp μ C B := by
  filter_upwards [middle_int hC hA h3 h1,middle_int hC hB h3 h2] with p hp hq
  simp only [comp,Pi.sub_apply,mul_sub]
  exact integral_sub hp hq

theorem comp_congr_right (h : A =ᵐ[μ.prod μ] B) (C : X × X → ℝ) :
    comp μ C A =ᵐ[μ.prod μ] comp μ C B := by
  have h' : ∀ᵐ y ∂μ, ∀ᵐ z ∂μ, A (z,y) = B (z,y) := by
    have hs := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae h
    exact Measure.ae_ae_of_ae_prod hs
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae h'
  filter_upwards [h2] with p hp
  refine integral_congr_ae ?_
  filter_upwards [hp] with z hz
  rw [hz]

theorem comp_assoc (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (h1 : MemLp A 2 (μ.prod μ)) (h2 : MemLp B 2 (μ.prod μ)) (h3 : MemLp C 2 (μ.prod μ)) :
    comp μ (comp μ A B) C =ᵐ[μ.prod μ] comp μ A (comp μ B C) := by
  let k := lcomp μ (fun p => ‖B p‖ₑ) (fun p => ‖C p‖ₑ)
  have hk : Measurable k := lcomp_meas hB.eNorm hC.eNorm
  have hf : (∫⁻ p, k p ^ 2 ∂μ.prod μ) < ∞ := (lcomp_square hB.eNorm hC.eNorm).trans_lt
    (ENNReal.mul_lt_top (square_finite hB h2) (square_finite hC h3))
  have hg := (lcomp_square (μ := μ) hA.eNorm hk).trans_lt (ENNReal.mul_lt_top (square_finite hA h1) hf)
  have hm := (lcomp_meas (μ := μ) hA.eNorm hk).pow_const 2
  filter_upwards [ae_lt_top hm hg.ne] with p hp
  have ht : lcomp μ (fun p => ‖A p‖ₑ) k p < ∞ := by
    by_contra hh
    rw [not_lt,top_le_iff] at hh
    simp [hh] at hp
  have hi : Integrable (fun q : X × X => A (p.1,q.2) * B (q.2,q.1) * C (q.1,p.2)) (μ.prod μ) := by
    have hq : Measurable (fun q : X × X => A (p.1,q.2) * B (q.2,q.1) * C (q.1,p.2)) :=
      ((hA.comp (measurable_const.prodMk measurable_snd)).mul
        (hB.comp (measurable_snd.prodMk measurable_fst))).mul
        (hC.comp (measurable_fst.prodMk measurable_const))
    refine ⟨hq.aestronglyMeasurable,?_⟩
    rw [HasFiniteIntegral,lintegral_prod_symm _ hq.eNorm.aemeasurable]
    refine lt_of_le_of_lt (le_of_eq ?_) ht
    refine lintegral_congr fun z => ?_
    simp only [eNorm_mul,mul_assoc]
    exact lintegral_const_mul _ (Measurable.mul (f := fun w => ‖B (z,w)‖ₑ) (g := fun w => ‖C (w,p.2)‖ₑ)
      (hB.comp (measurable_const.prodMk measurable_id)).eNorm
      (hC.comp (measurable_id.prodMk measurable_const)).eNorm)
  calc
    comp μ (comp μ A B) C p = ∫ w, ∫ z, A (p.1,z) * B (z,w) * C (w,p.2) ∂μ ∂μ :=
      integral_congr_ae (ae_of_all _ fun w => (integral_mul_const _ _).symm)
    _ = ∫ z, ∫ w, A (p.1,z) * B (z,w) * C (w,p.2) ∂μ ∂μ := integral_integral_swap hi
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [mul_assoc,comp]
      exact integral_const_mul _ _

variable {θ : X → ℝ} {M : ℝ}

theorem weigh_meas (hA : Measurable A) (hθ : Measurable θ) : Measurable (weigh A θ) :=
  hA.mul (hθ.comp measurable_snd)

theorem weigh_norm (hA : Measurable A) (hθ : Measurable θ) (hb : ∀ x, |θ x| ≤ M) :
    eLpNorm (weigh A θ) 2 (μ.prod μ) ≤ ENNReal.ofReal M * eLpNorm A 2 (μ.prod μ) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (weigh_meas hA hθ).aestronglyMeasurable
    (ae_of_all _ fun p => ?_) 2
  rw [weigh,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem weigh_mem (hA : Measurable A) (hθ : Measurable θ) (h : MemLp A 2 (μ.prod μ))
    (hb : ∀ x, |θ x| ≤ M) : MemLp (weigh A θ) 2 (μ.prod μ) :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
    ((weigh_norm hA hθ hb).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.eLpNorm_lt_top))

theorem comp_weigh (A B : X × X → ℝ) (θ : X → ℝ) :
    comp μ A (weigh B θ) = weigh (comp μ A B) θ := by
  funext p
  simp only [comp,weigh,← mul_assoc]
  exact integral_mul_const _ _

end Square

/-- Square version of `Strong.weight`. -/
theorem Strong.weight_two [IsFiniteMeasure μ] {u a : ℕ → X → ℝ} {f b : X → ℝ}
    (hu : Strong μ 2 u f) (ha : Converges μ a b) {M : ℝ}
    (hM : ∀ n, ∀ᵐ x ∂μ, |a n x| ≤ M) :
    Strong μ 2 (fun n x => a n x * u n x) (fun x => b x * f x) := by
  have hc := ha.mul (hu.conv (by norm_num))
  have hb : ∀ᵐ x ∂μ, |b x| ≤ M := by
    obtain ⟨s, -, hs⟩ := ha.lim.exists_seq_tendsto_ae
    filter_upwards [hs, ae_all_iff.mpr hM] with x hx hx'
    exact le_of_tendsto hx.abs (Eventually.of_forall fun n => hx' (s n))
  have bound : ∀ n, MemLp (a n) ∞ μ :=
    fun n => MemLp.of_bound (ha.meas n).aestronglyMeasurable M (by simpa using hM n)
  have hl : MemLp (fun x => b x * f x) 2 μ :=
    (MemLp.of_bound (p := ∞)
      (ha.lim.aestronglyMeasurable (fun n => (ha.meas n).aestronglyMeasurable))
        M (by simpa using hb)).mul hu.limit
  have hi : UnifIntegrable (fun n x => a n x * u n x) 2 μ := by
    rw [unifIntegrable_iff_tendsto]
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
      (unifIntegrable_iff_tendsto.mp (hu.ui (by norm_num) (by norm_num))) (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    refine tendsto_nhds_bot_mono ht (Eventually.of_forall fun ε => ?_)
    refine iSup_le fun n => iSup_le fun s => iSup_le fun hs => iSup_le fun he => ?_
    refine (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (φ := a n) (f := u n)
      (μ := μ.restrict s) 2 (by norm_num)).trans ?_
    refine mul_le_mul' ?_ (le_iSup_of_le n (le_iSup_of_le s
      (le_iSup_of_le hs (le_iSup_of_le he le_rfl))))
    rw [eLpNorm_exponent_top (bound n).aestronglyMeasurable.restrict]
    apply eLpNormEssSup_le_of_ae_bound
    simpa using ae_restrict_of_ae (s := s) (hM n)
  exact ⟨hc.meas, fun n => (bound n).mul (hu.mem n), hl,
    tendsto_Lp_finite_of_tendstoInMeasure (by norm_num) (by norm_num)
      (fun n => (hc.meas n).aestronglyMeasurable) hl hi hc.lim⟩

namespace Square
variable [IsFiniteMeasure μ]

/-- If C and K satisfy the resolvent identity at each level and in the limit, and C converges, then K converges. The inverse of 1 + Cθ is 1 - Kθ, so no spectral bound is used. -/
theorem stable {C K : ℕ → X × X → ℝ} {G L : X × X → ℝ} {θ : ℕ → X → ℝ} {η : X → ℝ} {M : ℝ}
    {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hC : Strong (μ.prod μ) 2 C G) (hK : ∀ n, Measurable (K n))
    (hKb : ∀ n, eLpNorm (K n) 2 (μ.prod μ) ≤ B)
    (hG : Measurable G) (hL : Measurable L) (hL2 : MemLp L 2 (μ.prod μ))
    (hθ : Converges μ θ η) (hη : Measurable η)
    (hb : ∀ n x, |θ n x| ≤ M) (hb' : ∀ x, |η x| ≤ M)
    (h1 : ∀ n p, C n p - K n p = comp μ (weigh (C n) (θ n)) (K n) p)
    (h2 : ∀ n p, C n p - K n p = comp μ (weigh (K n) (θ n)) (C n) p)
    (h3 : G - L =ᵐ[μ.prod μ] comp μ (weigh G η) L) :
    Strong (μ.prod μ) 2 K L := by
  have hKm (n) : MemLp (K n) 2 (μ.prod μ) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ((hKb n).trans_lt hB.lt_top)
  let Z := fun n => weigh (C n) (θ n) - weigh G η
  have hwC (n) := weigh_mem (hC.meas n) (hθ.meas n) (hC.mem n) (hb n)
  have hwK (n) := weigh_mem (hK n) (hθ.meas n) (hKm n) (hb n)
  have hwG := weigh_mem hG hη hC.limit hb'
  have mC (n) := weigh_meas (hC.meas n) (hθ.meas n)
  have mK (n) := weigh_meas (hK n) (hθ.meas n)
  have mG := weigh_meas hG hη
  have hZ : Tendsto (fun n => eLpNorm (Z n) 2 (μ.prod μ)) atTop (𝓝 0) := by
    have hs : Converges (μ.prod μ) (fun n p => θ n p.2) (fun p => η p.2) := by
      refine ⟨fun n => (hθ.meas n).comp measurable_snd,?_⟩
      intro ε hε
      have h := hθ.lim ε hε
      have hh := ENNReal.Tendsto.const_mul (a := μ univ) h (.inr (measure_ne_top _ _))
      rw [mul_zero] at hh
      refine hh.congr fun n => ?_
      have he : {p : X × X | ε ≤ edist (θ n p.2) (η p.2)} =
          univ ×ˢ {x | ε ≤ edist (θ n x) (η x)} := by ext p; simp
      rw [he,Measure.prod_prod]
    have hw := hC.weight_two hs (M := M) (fun n => ae_of_all _ fun p => hb n p.2)
    refine hw.norm.congr fun n => ?_
    congr 1
    funext p
    simp only [Z,weigh,Pi.sub_apply]
    ring
  let W := fun n => (C n - G) - comp μ (Z n) L
  have mZ (n) : Measurable (Z n) := (mC n).sub mG
  have hZm (n) : MemLp (Z n) 2 (μ.prod μ) := (hwC n).sub hwG
  have mW (n) : Measurable (W n) := ((hC.meas n).sub hG).sub (comp_meas (mZ n) hL)
  have hWm (n) : MemLp (W n) 2 (μ.prod μ) :=
    ((hC.mem n).sub hC.limit).sub (comp_mem (mZ n) hL (hZm n) hL2)
  have hW : Tendsto (fun n => eLpNorm (W n) 2 (μ.prod μ)) atTop (𝓝 0) := by
    have hh := hC.norm.add (ENNReal.Tendsto.mul_const (b := eLpNorm L 2 (μ.prod μ)) hZ
      (.inr hL2.eLpNorm_ne_top))
    rw [zero_mul,add_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le)
      fun n => ?_
    refine (eLpNorm_sub_le (by norm_num)).trans ?_
    exact add_le_add le_rfl (comp_norm (mZ n) hL)
  have hid (n) : K n - L =ᵐ[μ.prod μ] W n - comp μ (weigh (K n) (θ n)) (W n) := by
    let D := K n - L
    have mD : Measurable D := (hK n).sub hL
    have hD : MemLp D 2 (μ.prod μ) := (hKm n).sub hL2
    let Q := comp μ (weigh (C n) (θ n)) D
    have mQ : Measurable Q := comp_meas (mC n) mD
    have hQ : MemLp Q 2 (μ.prod μ) := comp_mem (mC n) mD (hwC n) hD
    have e1 : W n =ᵐ[μ.prod μ] D + Q := by
      filter_upwards [h3,comp_sub_left (mC n) mG hL (hwC n) hwG hL2,
        comp_sub_right (hK n) hL (mC n) (hKm n) hL2 (hwC n)] with p p1 p2 p3
      have p4 := h1 n p
      simp only [W,D,Q,Z,Pi.sub_apply,Pi.add_apply] at *
      rw [p2,p3]
      linarith
    have e2 : comp μ (weigh (K n) (θ n)) (W n) =ᵐ[μ.prod μ]
        comp μ (weigh (K n) (θ n)) (D + Q) := comp_congr_right e1 _
    have e3 : comp μ (weigh (K n) (θ n)) (D + Q) =ᵐ[μ.prod μ]
        comp μ (weigh (K n) (θ n)) D + comp μ (weigh (K n) (θ n)) Q := by
      filter_upwards [middle_int (mK n) mD (hwK n) hD,middle_int (mK n) mQ (hwK n) hQ] with p p1 p2
      simp only [comp,Pi.add_apply,mul_add]
      exact integral_add p1 p2
    have e4 := comp_assoc (mK n) (mC n) mD (hwK n) (hwC n) hD
    have e5 : comp μ (weigh (K n) (θ n)) (weigh (C n) (θ n)) =
        weigh (C n) (θ n) - weigh (K n) (θ n) := by
      rw [comp_weigh]
      funext p
      simp only [weigh,Pi.sub_apply,← h2 n p]
      ring
    rw [e5] at e4
    filter_upwards [e1,e2,e3,e4,comp_sub_left (mC n) (mK n) mD (hwC n) (hwK n) hD]
      with p p1 p2 p3 p4 p5
    simp only [Pi.sub_apply,Pi.add_apply] at *
    rw [p2,p3,p1,← p4,p5]
    change D p = D p + Q p - (_ + (Q p - _))
    ring
  refine ⟨hK,hKm,hL2,?_⟩
  have hh := ENNReal.Tendsto.const_mul (a := 1 + ENNReal.ofReal M * B) hW
    (.inr (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB⟩))
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le)
    fun n => ?_
  dsimp only
  rw [eLpNorm_congr_ae (hid n),add_mul,one_mul]
  refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add le_rfl ?_)
  refine (comp_norm (mK n) (mW n)).trans (mul_le_mul' ?_ le_rfl)
  exact (weigh_norm (hK n) (hθ.meas n) (hb n)).trans (mul_le_mul' le_rfl (hKb n))

end Square
end Ordered.Charts
end
