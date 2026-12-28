-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ComparisonCylinders
public import Ordered.Proofs.ComparisonGeometry

/-! Section 25. Removing the cutoff at fixed side. The two analytic inputs
from [G] are stated below on lattice spins as explicit hypotheses. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped ENNReal Topology
namespace Ordered.Comparison

section Layer

variable {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
  {f g : Ω → ℝ} {δ C : ℝ}

/-- A bound on events persists for tests in [0,1] with the same additive
error. Integrate the signed excess over the test's superlevel sets. -/
theorem layer_le [IsFiniteMeasure μ] (hf : Measurable f) (hu : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hg : Integrable g μ)
    (h : ∀ t : ℝ, (∫ x in {x | t ≤ f x}, g x ∂μ) ≤ μ.real {x | t ≤ f x} * C + δ) :
    (∫ x, f x * g x ∂μ) ≤ (∫ x, f x ∂μ) * C + δ := by
  let D := Ioc (0 : ℝ) 1
  let L (t : ℝ) (x : Ω) := {x | t ≤ f x}.indicator (fun x => g x - C) x
  have hL : Integrable (Function.uncurry L) ((volume.restrict D).prod μ) := by
    have hh := ((hg.sub (integrable_const C)).comp_snd (volume.restrict D)).indicator
      (measurableSet_le measurable_fst (hf.comp measurable_snd))
    exact hh
  have h₁ (t : ℝ) : (∫ x, L t x ∂μ) ≤ δ := by
    unfold L
    rw [integral_indicator (measurableSet_le measurable_const hf),
      integral_sub hg.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul]
    linarith [h t]
  have h₂ (x : Ω) : (∫ t in D, L t x) = f x * (g x - C) := by
    have he : (fun t => L t x) = (Iic (f x)).indicator (fun _ => g x - C) := by
      ext t
      by_cases hx : t ≤ f x <;> simp [L, hx]
    have hi : D ∩ Iic (f x) = Ioc 0 (f x) := by
      ext t
      exact ⟨fun ht => ⟨ht.1.1, ht.2⟩, fun ht => ⟨⟨ht.1, ht.2.trans (hu x).2⟩, ht.2⟩⟩
    rw [he, setIntegral_indicator measurableSet_Iic, hi, setIntegral_const,
      Real.volume_real_Ioc_of_le (hu x).1, sub_zero, smul_eq_mul]
  have hb := integral_mono hL.integral_prod_left (integrable_const δ) h₁
  change (∫ t in D, ∫ x, L t x ∂μ) ≤ ∫ _ in D, δ at hb
  rw [integral_integral_swap hL, setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one,
    sub_zero, one_smul] at hb
  have hnorm : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1 :=
    ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hu x).1]; exact (hu x).2
  have hfi := Integrable.of_bound hf.aestronglyMeasurable 1 hnorm
  simp_rw [h₂, mul_sub] at hb
  rw [integral_sub (hg.bdd_mul hf.aestronglyMeasurable hnorm) (hfi.mul_const C),
    integral_mul_const] at hb
  linarith

theorem layer_pair [IsFiniteMeasure μ]
    (hf : Measurable f) (hu : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hg : Measurable g) (hv : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (h : ∀ t u : ℝ, μ.real ({x | u ≤ g x} ∩ {x | t ≤ f x}) ≤
      μ.real {x | u ≤ g x} * (C * μ.real {x | t ≤ f x}) + δ) :
    (∫ x, f x * g x ∂μ) ≤ (∫ x, g x ∂μ) * (C * ∫ x, f x ∂μ) + δ := by
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hu x).1]; exact (hu x).2)
  simp_rw [mul_comm (f _) (g _)]
  refine layer_le hg hv hfi fun u => ?_
  have hm : MeasurableSet {x | u ≤ g x} := measurableSet_le measurable_const hg
  have hei : Integrable ({x | u ≤ g x}.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator hm
  have hh := layer_le (C := C * μ.real {x | u ≤ g x}) (δ := δ) hf hu hei (by
    intro t
    rw [setIntegral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, inter_comm]
    exact (h t u).trans_eq (by ring))
  have he (x : Ω) : f x * {x | u ≤ g x}.indicator (fun _ => (1 : ℝ)) x =
      {x | u ≤ g x}.indicator f x := by
    by_cases hx : u ≤ g x <;> simp [hx]
  simp_rw [he] at hh
  rw [integral_indicator hm] at hh
  exact hh.trans_eq (by ring)

/-- Moving both events and their intersection across a TV error δ
costs at most (1 + 2C)δ in the rectangle inequality. -/
theorem tv_rectangle [IsZeroOrProbabilityMeasure μ] [IsZeroOrProbabilityMeasure ν]
    (htv : TVLe μ ν δ) (hc : 0 ≤ C)
    {A B : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h : ν.real (B ∩ A) ≤ ν.real B * (C * ν.real A)) :
    μ.real (B ∩ A) ≤ μ.real B * (C * μ.real A) + (1 + 2*C)*δ := by
  have hd := (abs_nonneg _).trans (htv A ha)
  have h₁ := (abs_le.mp (htv A ha)).1
  have h₂ := (abs_le.mp (htv B hb)).1
  have h₃ := (abs_le.mp (htv _ (hb.inter ha))).2
  have hprod : ν.real B * ν.real A ≤ μ.real B * μ.real A + 2*δ := by
    have e₁ := mul_le_mul_of_nonneg_left h₁ (measureReal_nonneg (μ := ν) (s := B))
    have e₂ := mul_le_mul_of_nonneg_left h₂ (measureReal_nonneg (μ := μ) (s := A))
    nlinarith [mul_le_mul_of_nonneg_left (measureReal_le_one (μ := ν) (s := B)) hd,
      mul_le_mul_of_nonneg_left (measureReal_le_one (μ := μ) (s := A)) hd]
  linarith [mul_le_mul_of_nonneg_left hprod hc]

end Layer

variable {n s : ℕ} {R w b : ℝ} {p : Parameters}

/-- The residue class used in `torusField`. -/
def residue (n s : ℕ) (x : Site) : Torus n s := fun i => (x i : ZMod (period n s))

def sites (n s : ℕ) (U : Set Space) : Set (Torus n s) :=
  {i | ∃ x : Site, point n x ∈ U ∧ residue n s x = i}

theorem mesh_period (n s : ℕ) : mesh n * (period n s : ℝ) = side s := by
  unfold mesh period
  push_cast
  rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]

theorem point_of_residue_eq {x y : Site} (h : residue n s x = residue n s y) :
    ∃ k : Site, point n x = fun i => point n y i + (side s : ℝ) * k i := by
  have hd (i : Fin 3) : (period n s : ℤ) ∣ x i - y i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h.symm i)
  choose k hk using hd
  refine ⟨k, ?_⟩
  funext i
  have he : (x i : ℝ) - y i = (period n s : ℝ) * k i := by exact_mod_cast hk i
  unfold point
  rw [← mesh_period n s, mul_assoc, ← he]
  ring

/-- The covering and separation assumptions on the two actual sets of
free torus sites. All lifts of the second set are included. -/
structure SiteCover (w : ℝ) (F : Finset E) (I J : Set (Torus n s)) : Prop where
  apart : Disjoint I J
  cover : ∀ i ∈ I, ∃ x : Site, residue n s x = i ∧
    ∃ z ∈ F, point n x ∈ Metric.ball (coord z) (w/2)
  sep : ∀ z ∈ F, ∀ x ∈ Metric.closedBall (coord z) (w/2),
    ∀ y : Site, residue n s y ∈ J → w ≤ dist (point n y) x

theorem CubeCover.siteCover {F : Finset E} (h : CubeCover s R w F) (hw : 0 < w) (n : ℕ) :
    SiteCover w F (sites n s (collar R)) (sites n s (B (5*R))) := by
  have hsep : ∀ z ∈ F, ∀ x ∈ Metric.closedBall (coord z) (w/2),
      ∀ y : Site, residue n s y ∈ sites n s (B (5*R)) → w ≤ dist (point n y) x := by
    rintro z hz x hx y ⟨u, hu, he⟩
    obtain ⟨k, hk⟩ := point_of_residue_eq he.symm
    have hd := h.separated z hz x hx (point n u) hu (-k)
    rw [hk, dist_comm, dist_eq_norm]
    rw [dist_eq_norm] at hd
    convert hd using 2
    ext i
    simp only [Pi.sub_apply, Pi.neg_apply, Int.cast_neg]
    ring
  refine ⟨disjoint_left.mpr ?_, ?_, hsep⟩
  · rintro _ ⟨x, hx, rfl⟩ hy
    obtain ⟨z, hz, hd⟩ := h.cover _ hx
    have hh := hsep z hz _ (Metric.ball_subset_closedBall hd) x hy
    rw [dist_self] at hh
    exact hw.not_ge hh
  · rintro i ⟨x, hx, he⟩
    exact ⟨x, he, h.cover _ hx⟩

abbrev Spins (n s : ℕ) := Torus n s → ℝ

/-- A measurable event in the spins indexed by I. -/
def SpinEvent (I : Set (Torus n s)) (A : Set (Spins n s)) : Prop :=
  MeasurableSet A ∧ ∀ φ ψ : Spins n s, EqOn φ ψ I → (φ ∈ A ↔ ψ ∈ A)

/-- Spin events are exactly the preimages of measurable events on the indicated
coordinates. A measurable zero extension realizes the reverse factorization. -/
theorem spinEvent_iff {I : Set (Torus n s)} {A : Set (Spins n s)} :
    SpinEvent I A ↔ ∃ D : Set (↥I → ℝ), MeasurableSet D ∧
      (fun φ : Spins n s => fun i : I => φ i.val) ⁻¹' D = A := by
  classical
  constructor
  · intro ha
    let extend (u : ↥I → ℝ) : Spins n s := fun i => if h : i ∈ I then u ⟨i,h⟩ else 0
    have hm : Measurable extend := by
      apply Measurable.of_eval
      intro i
      by_cases hi : i ∈ I
      · simp only [extend, dite_eq_left hi]
        exact measurable_pi_apply _
      · simp only [extend, dite_eq_right hi]
        exact measurable_const
    refine ⟨extend ⁻¹' A, hm ha.1, ?_⟩
    ext φ
    exact ha.2 _ _ (fun i hi => by simp [extend, hi])
  · rintro ⟨D, hd, rfl⟩
    have hm : Measurable (fun φ : Spins n s => fun i : I => φ i.val) :=
      Measurable.of_eval fun i => measurable_pi_apply i.val
    refine ⟨hm hd, fun φ ψ he => ?_⟩
    have h : (fun i : I => φ i.val) = (fun i : I => ψ i.val) :=
      funext fun i => he i.property
    simp only [mem_preimage, h]

theorem Cylinder.spin_event {U : Set Space} {f : Field → ℝ}
    (hf : Cylinder U f) (n s : ℕ) (t : ℝ) :
    SpinEvent (sites n s U) {φ | t ≤ f (torusField n s φ)} := by
  refine ⟨measurableSet_le measurable_const
    (hf.measurable.comp (measurable_torusField n s)), ?_⟩
  intro φ ψ he
  have ho : observe U (torusField n s φ) = observe U (torusField n s ψ) := by
    funext a
    unfold observe torusField
    congr 1
    apply tsum_congr
    intro x
    by_cases hx : point n x ∈ U
    · exact congrArg (a.val (point n x) * ·) (he (show residue n s x ∈ sites n s U from
        ⟨x, hx, rfl⟩))
    · have hzero := image_eq_zero_of_notMem_tsupport (f := (a.val : Space → ℝ))
        (show point n x ∉ tsupport a.val from fun h => hx (a.property h))
      rw [hzero, zero_mul, zero_mul]
  obtain ⟨I, u, _, rfl⟩ := hf
  simp only [mem_ofPred_eq, ho]

/-- The full cut in [G] restricts every periodic spin to the admissible interval. -/
def fullCut (n s : ℕ) : Set (Spins n s) := {φ | ∀ i, |φ i| ≤ (mesh n)⁻¹}

theorem measurable_fullCut (n s : ℕ) : MeasurableSet (fullCut n s) := by
  simp only [fullCut, ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).abs measurable_const

def cutLaw (p : Parameters) (n s : ℕ) : Measure (Spins n s) :=
  ProbabilityTheory.cond (periodic p n s).toMeasure (fullCut n s)

/-- Error in [G] Lemma 2.1 with all sites cut. -/
def cutError (κ : ℝ) (n s : ℕ) : ℝ :=
  2 * Fintype.card (Torus n s) * Real.exp (-κ / Real.sqrt (mesh n))

theorem cutError_tendsto {κ : ℝ} (hκ : 0 < κ) (s : ℕ) :
    Tendsto (fun n => cutError κ n s) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (mesh n)⁻¹) atTop atTop := by
    simp only [mesh, inv_pow, inv_inv]
    exact (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6 : ℕ) κ hκ).comp
    (Real.tendsto_sqrt_atTop.comp ht)
  have hl := he.const_mul (2 * (side s : ℝ)^3)
  rw [mul_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, Real.rpow_natCast, cutError, Torus, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Nat.cast_pow]
  rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (inv_nonneg.mpr (mesh_pos n).le),
    Real.sqrt_inv, ← div_eq_mul_inv]
  have hh : (period n s : ℝ) = (side s : ℝ) * (mesh n)⁻¹ := by
    rw [← mesh_period n s]
    field_simp [(mesh_pos n).ne']
  rw [hh]
  ring

/-- The unpinned full-torus instance of the TV conclusion of [G] Lemma 2.1.
Only a fixed side at a time is required. -/
def CutCost (p : Parameters) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℕ, ∀ᶠ n in atTop,
    TVLe (periodic p n s).toMeasure (cutLaw p n s) (cutError κ n s)

/-- Conditioning costs at most the probability of the excluded event,
with the supremum-over-events convention used by `TVLe`. -/
theorem tv_cond {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D : Set Ω} (hd : MeasurableSet D) :
    TVLe μ (ProbabilityTheory.cond μ D) (μ.real Dᶜ) := by
  intro A _
  have he := congrArg ENNReal.toReal (ProbabilityTheory.cond_mul_eq_inter hd A μ)
  rw [ENNReal.toReal_mul, inter_comm] at he
  let ν := ProbabilityTheory.cond μ D
  have hid : μ.real A - ν.real A = μ.real (A \ D) - ν.real A * μ.real Dᶜ := by
    change ν.real A * μ.real D = μ.real (A ∩ D) at he
    rw [probReal_compl_eq_one_sub hd]
    linarith [measureReal_inter_add_sdiff (μ := μ) (s := A) hd]
  rw [hid, abs_le]
  have hsmall : μ.real (A \ D) ≤ μ.real Dᶜ :=
    measureReal_mono fun _ hx => hx.2
  have hle : ν.real A * μ.real Dᶜ ≤ μ.real Dᶜ :=
    mul_le_of_le_one_left measureReal_nonneg measureReal_le_one
  constructor
  · linarith [measureReal_nonneg (μ := μ) (s := A \ D)]
  · exact (sub_le_self _ (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans hsmall

/-- The single-site form of [G] Lemma 2.1 already supplies the TV input. -/
theorem cutCost_of_single_site {κ : ℝ} (hκ : 0 < κ)
    (htail : ∀ s : ℕ, ∀ᶠ n in atTop, ∀ i : Torus n s,
      (periodic p n s).toMeasure.real {φ | (mesh n)⁻¹ < |φ i|} ≤
        2 * Real.exp (-κ / Real.sqrt (mesh n))) : CutCost p := by
  refine ⟨κ, hκ, fun s => ?_⟩
  filter_upwards [htail s] with n hn
  have he : (fullCut n s)ᶜ =
      ⋃ i ∈ (Finset.univ : Finset (Torus n s)), {φ : Spins n s | (mesh n)⁻¹ < |φ i|} := by
    ext φ
    simp [fullCut]
  intro A ha
  refine (tv_cond (periodic p n s).toMeasure (measurable_fullCut n s) A ha).trans ?_
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun i _ => hn i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cutError]
  ring

/-- The upper comparison with the marginal in [G] Proposition 2.2, on the
cut law, for mixtures obtained by conditioning on a positive-probability
event A of the second set of spins. I is the covered set, J the conditioning set. -/
def CutMarginal (p : Parameters) (n s : ℕ) (I J : Set (Torus n s)) (C : ℝ) : Prop :=
  let ν := cutLaw p n s
  ∀ A B, SpinEvent J A → SpinEvent I B → 0 < ν.real A →
    ν.real (B ∩ A) / ν.real A ≤ C * ν.real B

/-- [G] Proposition 2.2 specialized to the unpinned periodic cut law. -/
def FixedDistance (p : Parameters) (w b : ℝ) : Prop :=
  ∀ s : ℕ, ∀ᶠ n in atTop, ∀ (I J : Set (Torus n s)) (F : Finset E),
    SiteCover w F I J → CutMarginal p n s I J (Real.exp (b * F.card))

theorem CutMarginal.rectangle {I J : Set (Torus n s)} {C : ℝ}
    (h : CutMarginal p n s I J C) {A B : Set (Spins n s)}
    (ha : SpinEvent J A) (hb : SpinEvent I B) :
    (cutLaw p n s).real (B ∩ A) ≤
      (cutLaw p n s).real B * (C * (cutLaw p n s).real A) := by
  have : IsZeroOrProbabilityMeasure (cutLaw p n s) := by unfold cutLaw; infer_instance
  rcases (measureReal_nonneg (μ := cutLaw p n s) (s := A)).eq_or_lt with hz | hpos
  · rw [← hz, mul_zero, mul_zero]
    exact (measureReal_mono inter_subset_right).trans_eq hz.symm
  · exact ((div_le_iff₀ hpos).mp (h A B ha hb hpos)).trans_eq (by ring)

/-- Use the cut comparison on the actual spins evaluated by both smears.
The single additive term accounts for changing all three probabilities. -/
theorem mesh_tests {U W : Set Space} {C δ : ℝ} (hc : 0 ≤ C)
    (htv : TVLe (periodic p n s).toMeasure (cutLaw p n s) δ)
    (hm : CutMarginal p n s (sites n s W) (sites n s U) C)
    {f g : Field → ℝ} (hf : Cylinder U f) (hg : Cylinder W g) :
    (∫ X, f X * g X ∂(torusState p n s).toMeasure) ≤
      (∫ X, g X ∂(torusState p n s).toMeasure) *
        (C * ∫ X, f X ∂(torusState p n s).toMeasure) + (1 + 2*C)*δ := by
  have : IsZeroOrProbabilityMeasure (cutLaw p n s) := by unfold cutLaw; infer_instance
  have hmap := (measurable_torusField n s).aemeasurable (μ := (periodic p n s).toMeasure)
  change (∫ X, f X * g X ∂(periodic p n s).toMeasure.map (torusField n s)) ≤
    (∫ X, g X ∂(periodic p n s).toMeasure.map (torusField n s)) *
      (C * ∫ X, f X ∂(periodic p n s).toMeasure.map (torusField n s)) + _
  rw [integral_map (f := fun X => f X * g X) hmap
      (hf.measurable.mul hg.measurable).aestronglyMeasurable,
    integral_map hmap hg.measurable.aestronglyMeasurable,
    integral_map hmap hf.measurable.aestronglyMeasurable]
  refine layer_pair (hf.measurable.comp (measurable_torusField n s)) (fun _ => hf.unit _)
    (hg.measurable.comp (measurable_torusField n s)) (fun _ => hg.unit _) ?_
  intro t u
  have ha := hf.spin_event n s t
  have hb := hg.spin_event n s u
  exact tv_rectangle htv hc ha.1 hb.1 (hm.rectangle ha hb)

theorem mesh_of_cut {U W : Set Space} {C : ℝ} (hc : 0 ≤ C)
    (cost : CutCost p)
    (hm : ∀ᶠ n in atTop, CutMarginal p n s (sites n s W) (sites n s U) C) :
    MeshBound p s U W C := by
  obtain ⟨κ, hκ, htv⟩ := cost
  intro f g hf hg ε hε
  have he := (cutError_tendsto hκ s).const_mul (1 + 2*C)
  rw [mul_zero] at he
  filter_upwards [htv s, hm, he.eventually (gt_mem_nhds hε)] with n ht hb hd
  exact (mesh_tests hc ht hb hf hg).trans (add_le_add le_rfl (le_of_lt hd))

theorem mesh_of_cover (cost : CutCost p) (hd : FixedDistance p w b)
    (hw : 0 < w) {F : Finset E} (hF : CubeCover s R w F) :
    MeshBound p s (B (5*R)) (collar R) (Real.exp (b * F.card)) := by
  refine mesh_of_cut (Real.exp_pos _).le cost ?_
  filter_upwards [hd s] with n hn
  exact hn _ _ F (hF.siteCover hw n)

end Ordered.Comparison
end
