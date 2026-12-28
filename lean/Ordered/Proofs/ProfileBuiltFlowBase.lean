-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGraphMatch

/-! The interacting law on the observation space. Only the terminal field is
tilted. The observation noise stays white and independent of the whole past. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.Profile.Built.FlowPath
open ScaleEvolution

variable {I : Type} [Fintype I] {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {M : Modes (I → ℝ) I} (B : Input M μ) (V : (I → ℝ) → ℝ)

/-- A polynomial interaction bounded below, in mode coordinates. -/
structure Well (V : (I → ℝ) → ℝ) : Prop where
  test : Test V
  low : ∃ c, ∀ x, -V x ≤ c

def norm := ∫ x, Real.exp (-V (B.Y x)) ∂μ
def ratio (y : I → ℝ) := Real.exp (-V y) / norm B V
def law : Measure Ω := tilt μ (ratio B V ∘ B.Y)

/-- The terminal field together with the noise up to time t. -/
def hist (t : ℝ) (x : Ω) (j : Option (Icc (0:ℝ) t)) : I → ℝ :=
  j.elim (B.Y x) (fun u => B.W u x)

def full (t : ℝ) : MeasurableSpace Ω := MeasurableSpace.comap (hist B t) inferInstance
def past (t : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun x (u : Icc (0:ℝ) t) => B.coord u x) inferInstance

/-- The normalized noise between two times. -/
def jump (t s : ℝ) (x : Ω) : I → ℝ := (Real.sqrt (s-t))⁻¹ • (B.W s x - B.W t x)

omit [IsProbabilityMeasure μ] in
lemma hist_meas (t : ℝ) : Measurable (hist B t) := by
  refine Measurable.of_eval fun j => ?_
  cases j with
  | none => exact B.my
  | some u => exact B.mw u

omit [IsProbabilityMeasure μ] in
lemma full_le (t : ℝ) : full B t ≤ mΩ := (hist_meas B t).comap_le

omit [IsProbabilityMeasure μ] in
lemma past_le_full (t : ℝ) : past B t ≤ full B t := by
  let R := fun (z : Option (Icc (0:ℝ) t) → I → ℝ) (u : Icc (0:ℝ) t) =>
    M.observe u (z none) (z (some u))
  have hR : Measurable R := by
    refine Measurable.of_eval fun u => ?_
    change Measurable (fun z : Option (Icc (0:ℝ) t) → I → ℝ => M.obsMap u (z none,z (some u)))
    exact (M.obsMap u).continuous.measurable.comp
      ((measurable_pi_apply none).prodMk (measurable_pi_apply (some u)))
  have he : (fun x (u : Icc (0:ℝ) t) => B.coord u x) = R ∘ hist B t := rfl
  unfold past full
  rw [he,← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hR.comap_le

omit [IsProbabilityMeasure μ] in
lemma past_le (t : ℝ) : past B t ≤ mΩ := (past_le_full B t).trans (full_le B t)

omit [IsProbabilityMeasure μ] in
lemma past_mono : Monotone (past B) := by
  intro s t hst
  let R := fun (z : Icc (0:ℝ) t → I → ℝ) (u : Icc (0:ℝ) s) => z ⟨u,u.2.1,u.2.2.trans hst⟩
  have hR : Measurable R := Measurable.of_eval fun u => measurable_pi_apply _
  have he : (fun x (u : Icc (0:ℝ) s) => B.coord u x) =
    R ∘ (fun x (u : Icc (0:ℝ) t) => B.coord u x) := rfl
  unfold past
  rw [he,← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hR.comap_le

omit [IsProbabilityMeasure μ] in
lemma coord_past {u t : ℝ} (hu : 0 ≤ u) (ht : u ≤ t) : Measurable[past B t] (B.coord u) := by
  have h : Measurable[past B t] (fun x (u : Icc (0:ℝ) t) => B.coord u x) := comap_measurable _
  exact Measurable.comp (g := fun z : Icc (0:ℝ) t → I → ℝ => z ⟨u,hu,ht⟩)
    (measurable_pi_apply _) h

omit [IsProbabilityMeasure μ] in
lemma jump_meas (t s : ℝ) : Measurable (jump B t s) :=
  (measurable_const_smul (Real.sqrt (s-t))⁻¹).comp ((B.mw s).sub (B.mw t))

/-- Independence of the future noise, before the tilt. -/
lemma indep_free {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) :
    IndepFun (hist B t) (fun x => B.W s x - B.W t x) μ := by
  apply IndepFun.symm
  refine IndepFun.indepFun_process (Y := fun j x => hist B t x j) ((B.mw s).sub (B.mw t))
    (fun j => (measurable_pi_apply j).comp (hist_meas B t)) (fun S => ?_)
  let J := Option (Option ↥S)
  let time : J → ℝ := fun a => a.elim s (fun b => b.elim t (fun j => j.val.elim 0 (fun u => u)))
  have hp (j) : 0 ≤ time j := by
    rcases j with _|(_|⟨(_|u),_⟩)
    · exact ht.trans hs
    · exact ht
    · exact le_rfl
    · exact u.2.1
  let R : ((I → ℝ) × (J → I → ℝ)) →L[ℝ] ((↥S × I → ℝ) × (I → ℝ)) :=
    LinearMap.toContinuousLinearMap {
      toFun := fun z => (fun p => p.1.val.elim (z.1 p.2) (fun _ => z.2 (some (some p.1)) p.2),
        z.2 none - z.2 (some none))
      map_add' := by
        intro a b
        ext p
        · rcases p with ⟨⟨(_|u),_⟩,i⟩ <;> rfl
        · simp only [Prod.snd_add,Pi.add_apply,Pi.sub_apply]; ring
      map_smul' := by
        intro c a
        ext p
        · rcases p with ⟨⟨(_|u),_⟩,i⟩ <;> rfl
        · simp only [Prod.smul_snd,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,RingHom.id_apply]; ring
    }
  let L := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
  have hY (i) : MemLp (fun x => B.Y x i) 2 μ := ((B.joint ht).fst.map_fun (L i)).memLp_two
  have hW (u) (hu : 0 ≤ u) (i) : MemLp (fun x => B.W u x i) 2 μ :=
    ((B.joint hu).snd.map_fun (L i)).memLp_two
  have hY0 (i) : (∫ x, B.Y x i ∂μ) = 0 := by
    change (∫ x, L i (B.Y x) ∂μ) = 0
    rw [(L i).integral_comp_comm (B.joint ht).fst.integrable,B.meanY,map_zero]
  have hW0 (u) (hu : 0 ≤ u) (i) : (∫ x, B.W u x i ∂μ) = 0 := by
    change (∫ x, L i (B.W u x) ∂μ) = 0
    rw [(L i).integral_comp_comm (B.joint hu).snd.integrable,B.meanW u hu,map_zero]
  have hi : IndepFun (fun x (p : ↥S × I) => hist B t x p.1.val p.2)
      (fun x i => B.W s x i - B.W t x i) μ := by
    refine HasGaussianLaw.indepFun_of_covariance_eval
      (X := fun (p : ↥S × I) x => hist B t x p.1.val p.2)
      (Y := fun i x => B.W s x i - B.W t x i) ?_ (fun p i => ?_)
    · convert (B.normal J time hp).map_fun R using 1
      funext x
      refine Prod.ext (funext fun p => ?_) rfl
      rcases p with ⟨⟨(_|u),_⟩,i⟩ <;> rfl
    · rcases p with ⟨⟨(_|u),_⟩,j⟩
      · change cov[fun x => B.Y x j,_; μ] = 0
        rw [covariance_fun_sub_right (hY j) (hW s (ht.trans hs) i) (hW t ht i),
          covariance_eq_sub (hY j) (hW s (ht.trans hs) i),
          covariance_eq_sub (hY j) (hW t ht i),hY0]
        have h₁ := B.yw s (ht.trans hs) j i
        have h₂ := B.yw t ht j i
        simp only [Pi.mul_apply,h₁,h₂]
        ring
      · change cov[fun x => B.W u x j,_; μ] = 0
        rw [covariance_fun_sub_right (hW u u.2.1 j) (hW s (ht.trans hs) i) (hW t ht i),
          covariance_eq_sub (hW u u.2.1 j) (hW s (ht.trans hs) i),
          covariance_eq_sub (hW u u.2.1 j) (hW t ht i),hW0 u u.2.1]
        have h₁ := B.ww u u.2.1 s (u.2.2.trans hs) j i
        have h₂ := B.ww u u.2.1 t u.2.2 j i
        simp only [Pi.mul_apply,h₁,h₂]
        ring
  let f := fun (z : ↥S × I → ℝ) j i => z (j,i)
  have hf : Measurable f := Measurable.of_eval fun j =>
    Measurable.of_eval fun i => measurable_pi_apply (j,i)
  exact (hi.comp hf measurable_id).symm

lemma jump_law_free {t s : ℝ} (ht : 0 ≤ t) (hs : t < s) : μ.map (jump B t s) = white I := by
  have hs' := ht.trans hs.le
  have hp : 0 < s-t := sub_pos.mpr hs
  let time : Bool → ℝ := fun b => if b then s else t
  have hj := (B.normal Bool time (fun b => by cases b <;> simp [time,ht,hs'])).snd
  let R : (Bool → I → ℝ) →L[ℝ] (I → ℝ) := (Real.sqrt (s-t))⁻¹ •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => I → ℝ) true -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => I → ℝ) false)
  have hg : HasGaussianLaw (jump B t s) μ := hj.map_fun R
  let L := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
  have hW (u) (hu : 0 ≤ u) (i) : MemLp (fun x => B.W u x i) 2 μ :=
    ((B.joint hu).snd.map_fun (L i)).memLp_two
  have h := diagonal_law (d := fun _ => 1) hg ?_ ?_
  · rw [h]
    simp [independentNormal,white]
  · change (∫ x, (Real.sqrt (s-t))⁻¹ • (B.W s x - B.W t x) ∂μ) = 0
    rw [integral_smul,integral_sub (B.joint hs').snd.integrable (B.joint ht).snd.integrable,
      B.meanW s hs',B.meanW t ht,sub_zero,smul_zero]
  · intro i j
    have hi (u v) (hu : 0 ≤ u) (hv : 0 ≤ v) : Integrable (fun x => B.W u x i * B.W v x j) μ :=
      (hW u hu i).integrable_mul (hW v hv j)
    have he (x) : jump B t s x i * jump B t s x j = (s-t)⁻¹ *
        ((B.W s x i * B.W s x j - B.W s x i * B.W t x j) -
          (B.W t x i * B.W s x j - B.W t x i * B.W t x j)) := by
      have hq : (Real.sqrt (s-t))⁻¹ * (Real.sqrt (s-t))⁻¹ = (s-t)⁻¹ := by
        rw [← mul_inv,Real.mul_self_sqrt hp.le]
      rw [← hq]
      simp only [jump,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    simp_rw [he]
    have h₁ := integral_sub (hi s s hs' hs') (hi s t hs' ht)
    have h₂ := integral_sub (hi t s ht hs') (hi t t ht ht)
    have h₃ := integral_sub ((hi s s hs' hs').sub (hi s t hs' ht))
      ((hi t s ht hs').sub (hi t t ht ht))
    simp only [Pi.sub_apply] at h₃
    rw [integral_const_mul,h₃,h₁,h₂,B.ww s hs' s le_rfl,B.ww t ht s hs.le,B.ww t ht t le_rfl]
    have hc : (∫ x, B.W s x i * B.W t x j ∂μ) = t * e i j := by
      simp_rw [mul_comm (B.W s _ i)]
      rw [B.ww t ht s hs.le]
      simp [e,Pi.single_apply,eq_comm]
    rw [hc]
    field_simp
    ring

variable {B V} (hV : Well V)
include hV

omit [IsProbabilityMeasure μ] in
lemma ratio_meas : Measurable (ratio B V) :=
  (hV.test.smooth.continuous.measurable.neg.exp).div_const _

lemma exp_int : Integrable (fun x => Real.exp (-V (B.Y x))) μ := by
  obtain ⟨c,hc⟩ := hV.low
  refine (integrable_const (Real.exp c)).mono'
    ((hV.test.smooth.continuous.measurable.comp B.my).neg.exp.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (hc _)

lemma norm_pos : 0 < norm B V := integral_exp_pos (exp_int hV)

lemma ratio_pos (y : I → ℝ) : 0 < ratio B V y := div_pos (Real.exp_pos _) (norm_pos hV)

lemma ratio_bound : ∃ C, 0 < C ∧ ∀ y, ratio B V y ≤ C := by
  obtain ⟨c,hc⟩ := hV.low
  exact ⟨_,div_pos (Real.exp_pos c) (norm_pos (B := B) hV),fun y =>
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hc y)) (norm_pos hV).le⟩

lemma probability : IsProbabilityMeasure (law B V) := by
  refine tilt_probability ((exp_int hV).div_const _) (fun x => (ratio_pos hV _).le) ?_
  change (∫ x, Real.exp (-V (B.Y x)) / norm B V ∂μ) = 1
  rw [integral_div]
  exact div_self (norm_pos hV).ne'

lemma law_int {f : Ω → ℝ} :
    Integrable f (law B V) ↔ Integrable (fun x => ratio B V (B.Y x) * f x) μ := by
  unfold law tilt
  rw [integrable_withDensity_iff_integrable_smul' ((ratio_meas hV).comp B.my).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (ratio_pos hV _).le,smul_eq_mul]

lemma law_eq (f : Ω → ℝ) :
    (∫ x, f x ∂law B V) = ∫ x, ratio B V (B.Y x) * f x ∂μ := by
  unfold law tilt
  rw [integral_withDensity_eq_integral_toReal_smul ((ratio_meas hV).comp B.my).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (ratio_pos hV _).le,smul_eq_mul]

/-- Everything integrable for the free law is integrable for the interacting law. -/
lemma int_of_free {f : Ω → ℝ} (hf : Integrable f μ) : Integrable f (law B V) := by
  obtain ⟨C,_,hC⟩ := ratio_bound (B := B) hV
  refine (law_int hV).mpr (hf.bdd_mul (c := C)
    ((ratio_meas hV).comp B.my).aestronglyMeasurable (ae_of_all _ fun x => ?_))
  rw [Real.norm_of_nonneg (ratio_pos hV _).le]
  exact hC _

lemma law_ac : law B V ≪ μ := tilt_ac μ _

/-- The noise after time t is white and independent of the past for the interacting law. -/
lemma jump_indep {t s : ℝ} (ht : 0 ≤ t) (hs : t < s) :
    (law B V).map (jump B t s) = white I ∧ IndepFun (hist B t) (jump B t s) (law B V) := by
  have hj := jump_meas B t s
  have hi : IndepFun (hist B t) (jump B t s) μ :=
    (indep_free B ht hs.le).comp measurable_id (measurable_const_smul (Real.sqrt (s-t))⁻¹)
  let w := fun z : Option (Icc (0:ℝ) t) → I → ℝ => ratio B V (z none)
  have hw : Measurable w := (ratio_meas hV).comp (measurable_pi_apply none)
  have hp : IsProbabilityMeasure (tilt μ (w ∘ hist B t)) := probability hV
  have h := weighted_independent (w := w) (hist_meas B t) hj hw hi
  exact ⟨h.1.trans (jump_law_free B ht hs),h.2⟩

/-- On every past event the triple of terminal field, present noise and future
noise is a product with the white law. The first factor does not depend on s. -/
theorem triple {t s : ℝ} (ht : 0 ≤ t) (hs : t < s) {A : Set Ω} (hA : MeasurableSet[full B t] A) :
    ((law B V).restrict A).map (fun x => ((B.Y x,B.W t x),jump B t s x)) =
      (((law B V).restrict A).map (fun x => (B.Y x,B.W t x))).prod (white I) := by
  have hp := probability (B := B) hV
  obtain ⟨S,hS,rfl⟩ := hA
  obtain ⟨hl,hi⟩ := jump_indep (B := B) hV ht hs
  have hj := jump_meas B t s
  have hy : Measurable (fun x => (B.Y x,B.W t x)) := B.my.prodMk (B.mw t)
  let R := fun z : Option (Icc (0:ℝ) t) → I → ℝ => (z none,z (some ⟨t,ht,le_rfl⟩))
  have hR : Measurable R := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  symm
  refine Measure.prod_eq fun U W hU hW => ?_
  rw [Measure.map_apply (hy.prodMk hj) (hU.prod hW),Measure.map_apply hy hU,
    Measure.restrict_apply ((hy.prodMk hj) (hU.prod hW)),Measure.restrict_apply (hy hU),
    ← hl,Measure.map_apply hj hW]
  have h := hi.measure_inter_preimage_eq_mul (S ∩ R ⁻¹' U) W (hS.inter (hR hU)) hW
  have e₁ : (fun x => ((B.Y x,B.W t x),jump B t s x)) ⁻¹' (U ×ˢ W) ∩ hist B t ⁻¹' S =
      hist B t ⁻¹' (S ∩ R ⁻¹' U) ∩ jump B t s ⁻¹' W := by
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_prod]
    change ((R (hist B t x) ∈ U ∧ _) ∧ _) ↔ _
    tauto
  have e₂ : (fun x => (B.Y x,B.W t x)) ⁻¹' U ∩ hist B t ⁻¹' S =
      hist B t ⁻¹' (S ∩ R ⁻¹' U) := by
    ext x
    simp only [mem_inter_iff,mem_preimage]
    change (R (hist B t x) ∈ U ∧ _) ↔ _
    tauto
  rw [e₁,e₂]
  exact h

end Ordered.Profile.Built.FlowPath
end
