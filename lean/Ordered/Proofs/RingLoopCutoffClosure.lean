-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopCutoffCompare
public import Ordered.Proofs.RingLoopCutoffNorms
public import Ordered.Proofs.FreeIntervalsCutoff

/-! Section 22. The L² limit of the sharp half cutoffs lies in the closure
of the polynomials in half smears. It is enough to test against vectors
orthogonal to these polynomials, first at a fixed mollification. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real ProbabilityTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity.Rings
open RingModes Longitude

section Space
variable {Ω E ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {Q : MeridianDensity.Rings E} (S : Slice Q μ ι)

/-- The half polynomials as a real subspace of L². -/
def halfSpace : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := Set.range (halfLp (S := S))
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    refine ⟨⟨f.val+g.val,f.property.add g.property⟩,Lp.ext ?_⟩
    exact (halfLp_ae _).trans (((halfLp_ae f).add (halfLp_ae g)).symm.trans
      (Lp.coeFn_add _ _).symm)
  zero_mem' := by
    refine ⟨⟨fun _ => 0,.const 0⟩,Lp.ext ?_⟩
    exact (halfLp_ae _).trans (Lp.coeFn_zero ℝ 2 μ).symm
  smul_mem' := by
    rintro c _ ⟨f,rfl⟩
    refine ⟨⟨(fun _ => c)*f.val,(MeridianApprox.Poly.const c).mul f.property⟩,Lp.ext ?_⟩
    exact (halfLp_ae _).trans (((halfLp_ae f).const_smul c).symm.trans
      (Lp.coeFn_smul c _).symm)

theorem inner_integral (f g : Lp ℝ 2 μ) : ⟪f,g⟫_ℝ = ∫ s, f s * g s ∂μ :=
  GaussianSites.eval_inner (X := ⟨Ω,μ,fun _ => 0,fun _ _ => 0,measurable_const,
    fun _ => measurable_const⟩) f g

variable {S}

theorem ortho_poly {f : Lp ℝ 2 μ} (hf : f ∈ (halfSpace S)ᗮ) {g : Ω → ℝ} (hg : Poly S.X g) :
    (∫ s, f s * g s ∂μ) = 0 := by
  have h := ((halfSpace S).mem_orthogonal' f).mp hf (halfLp ⟨g,hg⟩) ⟨_,rfl⟩
  rw [inner_integral] at h
  rw [← h]
  exact integral_congr_ae ((halfLp_ae (S := S) ⟨g,hg⟩).mono fun s hs => by
    dsimp only
    rw [hs])

theorem pair_bound (f : Lp ℝ 2 μ) {u v : Ω → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |(∫ s, f s * u s ∂μ) - ∫ s, f s * v s ∂μ| ≤ ‖f‖ * √(∫ s, |u s - v s|^2 ∂μ) := by
  have h (w : Ω → ℝ) (hw : MemLp w 2 μ) : (∫ s, f s * w s ∂μ) = ⟪f,hw.toLp w⟫_ℝ := by
    rw [inner_integral]
    exact integral_congr_ae (hw.coeFn_toLp.mono fun s hs => by dsimp only; rw [hs])
  rw [h u hu,h v hv,← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_)
    (norm_nonneg _))
  have hd := GaussianSites.norm_gap (X := ⟨Ω,μ,fun _ => 0,fun _ _ => 0,measurable_const,
    fun _ => measurable_const⟩) (hu.toLp u) (hv.toLp v) hu.coeFn_toLp hv.coeFn_toLp
  rw [← dist_eq_norm]
  exact (sqrt_sq dist_nonneg).symm.trans (congrArg _ hd)

end Space

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

/-- At interior angles the filtered field is a limit of half polynomials. -/
def Reads {ι : Type} (X : ι → OU.State → ℝ) (q : Symbol) (ρ : ℝ) : Prop :=
  ∀ i : Fin n, ∀ θ ∈ Set.Icc ρ (π-ρ), ∃ ψ, Poly X ψ ∧
    Approach OU.μ (fun l s => filtered P q l s (i,θ)) ψ

theorem filtered_square (q : Symbol) (l : ℕ) (x : Place n) :
    (∫ s, filtered P q l s x^2 ∂OU.μ) = variance P (q.mul q) l x.1 := by
  rw [((pair P q q l x x).left 2).value,covar_diag]
  simp [gaussMoment]

theorem value_square (q : Symbol) (l : ℕ) (B : Vertex n) (x : Place n) :
    Mean OU.μ (fun s => value₀ P q l B s x^2)
      (24 * B.L x^2 * variance P (q.mul q) l x.1^4 +
        (1/2) * B.d x^2 * variance P (q.mul q) l x.1^2) := by
  refine (cross_mean P q q l B B x x).congr (fun s => (sq _).symm) ?_
  rw [covar_diag]
  ring

variable [NeZero n]

theorem total_mem (q : Symbol) (l : ℕ) {B : Vertex n} {A : ℝ} (hB : B.Bounded A) :
    MemLp (total P q l B) 2 OU.μ := by
  let F : GaussianSites (Place n) (system (fun _ => 0) (fun _ _ => 0) measurable_const
    fun _ => measurable_const) := sites P q l B
  obtain ⟨_,hf⟩ := data_bound (V := fun _ => 0) (cut := fun _ _ => 0) (hV := measurable_const)
    (hc := fun _ => measurable_const) P B hB q l
  have h := F.action_product F (places n) F.pair hf hf
  exact (memLp_two_iff_integrable_sq (total_meas P q l B).aestronglyMeasurable).mpr
    (h.integrable.congr (ae_of_all _ fun s => (sq _).symm))

section Pairing
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {Q : MeridianDensity.Rings E} {S : Slice Q OU.μ ι}

omit [NeZero n] in
theorem point_limit {q : Symbol} {ρ : ℝ} (h : Reads P S.X q ρ) (B : Vertex n)
    {f : Lp ℝ 2 OU.μ} (hf : f ∈ (halfSpace S)ᗮ) {x : Place n} (hx : x.2 ∈ Set.Icc ρ (π-ρ)) :
    Tendsto (fun l => ∫ s, f s * value₀ P q l B s x ∂OU.μ) atTop (𝓝 0) := by
  obtain ⟨ψ,hp,ha⟩ := h x.1 x.2 hx
  have h2 := ha.pair_second f
  have h4 := ha.pair_fourth f
  have hv := ha.variance_tendsto
  have e2 : (fun s => ψ s^2) = ψ*ψ := funext fun s => sq _
  have e4 : (fun s => ψ s^4) = (ψ*ψ)*(ψ*ψ) := funext fun s => by
    simp only [Pi.mul_apply]
    ring
  have z2 : (∫ s, f s * ψ s^2 ∂OU.μ) = 0 := by
    have := ortho_poly hf (hp.mul hp)
    rwa [← e2] at this
  have z4 : (∫ s, f s * ψ s^4 ∂OU.μ) = 0 := by
    have := ortho_poly hf ((hp.mul hp).mul (hp.mul hp))
    rwa [← e4] at this
  have z0 : (∫ s, f s ∂OU.μ) = 0 := by
    simpa using ortho_poly hf (MeridianApprox.Poly.const 1)
  rw [z2] at h2
  rw [z4] at h4
  have hfield (l : ℕ) := ha.mem l
  have i0 : Integrable f OU.μ := (Lp.memLp f).integrable (by norm_num)
  have i2 (l : ℕ) : Integrable (fun s => f s * filtered P q l s x^2) OU.μ := by
    have hm : MemLp (fun s => filtered P q l s x^2) 2 OU.μ := by
      refine (memLp_two_iff_integrable_sq
        ((ha.meas l).pow_const 2).aestronglyMeasurable).mpr ?_
      exact (((pair P q q l x x).left 4).congr (fun s => by ring) rfl).integrable
    exact (Lp.memLp f).integrable_mul hm
  have i4 (l : ℕ) : Integrable (fun s => f s * filtered P q l s x^4) OU.μ := by
    have hm : MemLp (fun s => filtered P q l s x^4) 2 OU.μ := by
      refine (memLp_two_iff_integrable_sq
        ((ha.meas l).pow_const 4).aestronglyMeasurable).mpr ?_
      exact (((pair P q q l x x).left 8).congr (fun s => by ring) rfl).integrable
    exact (Lp.memLp f).integrable_mul hm
  let v (l : ℕ) := variance P (q.mul q) l x.1
  have hv' : Tendsto v atTop (𝓝 (∫ s, ψ s^2 ∂OU.μ)) :=
    hv.congr fun l => filtered_square P q l x
  have he (l : ℕ) : (∫ s, f s * value₀ P q l B s x ∂OU.μ) =
      B.L x * (∫ s, f s * filtered P q l s x^4 ∂OU.μ) +
        (B.d x/2 - 6*B.L x*v l) * (∫ s, f s * filtered P q l s x^2 ∂OU.μ) := by
    have e (s : OU.State) : f s * value₀ P q l B s x =
        (B.L x * (f s * filtered P q l s x^4) +
          (B.d x/2 - 6*B.L x*v l) * (f s * filtered P q l s x^2)) +
          (3*B.L x*v l^2 - B.d x/2*v l) * f s := by
      unfold value₀ Longitude.site quadratic wick₄ wick₂ v
      ring
    have j4 : Integrable (fun s => B.L x * (f s * filtered P q l s x^4)) OU.μ :=
      (i4 l).const_mul _
    have j2 : Integrable (fun s => (B.d x/2 - 6*B.L x*v l) *
      (f s * filtered P q l s x^2)) OU.μ := (i2 l).const_mul _
    have j : Integrable (fun s => B.L x * (f s * filtered P q l s x^4) +
      (B.d x/2 - 6*B.L x*v l) * (f s * filtered P q l s x^2)) OU.μ := j4.add j2
    simp only [e]
    rw [integral_add j (i0.const_mul _),integral_add j4 j2,integral_const_mul,
      integral_const_mul,integral_const_mul,z0,mul_zero,add_zero]
  simp only [he]
  have hr := (h4.const_mul (B.L x)).add
    (((hv'.const_mul (6*B.L x)).const_sub (B.d x/2)).mul h2)
  simpa using hr

/-- Pairings with a fixed mollification vanish in the limit. -/
theorem mollified_limit {q : Symbol} {ρ : ℝ} (hρ : ρ ≤ π/2) (h : Reads P S.X q ρ)
    {B : Vertex n} {A : ℝ} (hB : B.Bounded A) {f : Lp ℝ 2 OU.μ} (hf : f ∈ (halfSpace S)ᗮ) :
    Tendsto (fun l => ∫ s, f s * total P q l (B.core ρ) s ∂OU.μ) atTop (𝓝 0) := by
  have hC := hB.core ρ
  have hm : (π/2) ∈ Set.Icc ρ (π-ρ) := ⟨hρ,by linarith⟩
  have hv (i : Fin n) : ∃ V, ∀ l, |variance P (q.mul q) l i| ≤ V := by
    obtain ⟨ψ,_,ha⟩ := h i (π/2) hm
    have ht : Tendsto (fun l => variance P (q.mul q) l i) atTop (𝓝 (∫ s, ψ s^2 ∂OU.μ)) :=
      ha.variance_tendsto.congr fun l => filtered_square P q l (i,π/2)
    obtain ⟨V,hV⟩ := ht.norm.bddAbove_range
    exact ⟨V,fun l => hV (Set.mem_range_self l)⟩
  choose V hV using hv
  let W := ∑ i, |V i|
  have hW (l : ℕ) (i : Fin n) : |variance P (q.mul q) l i| ≤ W :=
    ((hV i l).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |V i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  let D := 24*A^2*W^4 + (1/2)*A^2*W^2
  have hsq (l : ℕ) (x : Place n) : (∫ s, value₀ P q l (B.core ρ) s x^2 ∂OU.μ) ≤ D := by
    rw [(value_square P q l (B.core ρ) x).value]
    have h1 : (B.core ρ).L x^2 ≤ A^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC x).1 2
    have h2 : (B.core ρ).d x^2 ≤ A^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC x).2 2
    have h3 : variance P (q.mul q) l x.1^4 ≤ W^4 := by
      rw [← (by decide : Even 4).pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hW l x.1) 4
    have h4 : variance P (q.mul q) l x.1^2 ≤ W^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hW l x.1) 2
    refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h3 (by positivity)
      (by positivity)) (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h4
      (sq_nonneg _) (by positivity))
  let G := ((∫ s, f s^2 ∂OU.μ) + D)/2
  have i2 : Integrable (fun s => f s^2) OU.μ := (Lp.memLp f).integrable_sq
  have fm : Measurable f := (Lp.stronglyMeasurable f).measurable
  have hprod (l : ℕ) (x : Place n) :
      Mean OU.μ (fun s => f s * value₀ P q l (B.core ρ) s x)
        (∫ s, f s * value₀ P q l (B.core ρ) s x ∂OU.μ) := by
    have hm : MemLp (fun s => value₀ P q l (B.core ρ) s x) 2 OU.μ :=
      (memLp_two_iff_integrable_sq ((value₀_meas P q l (B.core ρ)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr
          (value_square P q l (B.core ρ) x).integrable
    exact ⟨(Lp.memLp f).integrable_mul hm,rfl⟩
  have hbound (l : ℕ) (x : Place n) :
      ‖∫ s, f s * value₀ P q l (B.core ρ) s x ∂OU.μ‖ ≤ G := by
    have hi := ((i2.add (value_square P q l (B.core ρ) x).integrable).div_const 2)
    refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun s => ?_)).trans ?_
    · change ‖f s * value₀ P q l (B.core ρ) s x‖ ≤ (f s^2 + value₀ P q l (B.core ρ) s x^2)/2
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> nlinarith [sq_nonneg (f s - value₀ P q l (B.core ρ) s x),
        sq_nonneg (f s + value₀ P q l (B.core ρ) s x)]
    · rw [integral_div]
      have e := integral_add i2 (value_square P q l (B.core ρ) x).integrable
      simp only [Pi.add_apply]
      rw [e]
      unfold G
      linarith [hsq l x]
  have hint (l : ℕ) : (∫ s, f s * total P q l (B.core ρ) s ∂OU.μ) =
      ∫ x, (∫ s, f s * value₀ P q l (B.core ρ) s x ∂OU.μ) ∂places n := by
    let F : GaussianSites (Place n) (system (fun _ => 0) (fun _ _ => 0) measurable_const
      fun _ => measurable_const) := sites P q l (B.core ρ)
    obtain ⟨_,hd⟩ := data_bound (V := fun _ => 0) (cut := fun _ _ => 0) (hV := measurable_const)
      (hc := fun _ => measurable_const) P (B.core ρ) hC q l
    obtain ⟨_,hs⟩ := GaussianSites.uniform_second (T := Place n) _
    exact ((F.process (hs F hd)).avg_mul (places n) fm i2 (hprod l)).value
  simp only [hint]
  have hz : Tendsto (fun l => ∫ x, (∫ s, f s * value₀ P q l (B.core ρ) s x ∂OU.μ) ∂places n)
      atTop (𝓝 (∫ _, (0:ℝ) ∂places n)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => G) (fun l => ?_)
      (integrable_const _) (fun l => ae_of_all _ (hbound l)) (ae_of_all _ fun x => ?_)
    · have hj : Measurable (fun p : OU.State × Place n =>
          f p.1 * value₀ P q l (B.core ρ) p.1 p.2) :=
        (fm.comp measurable_fst).mul (value₀_meas P q l (B.core ρ))
      exact hj.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    · by_cases hx : x ∈ inside ρ
      · exact point_limit P h (B.core ρ) hf hx
      · have h0 (l : ℕ) (s : OU.State) : value₀ P q l (B.core ρ) s x = 0 := by
          have h1 : (B.core ρ).L x = 0 := Set.indicator_of_notMem hx _
          have h2 : (B.core ρ).d x = 0 := Set.indicator_of_notMem hx _
          unfold value₀ Longitude.site quadratic
          rw [h1,h2]
          ring
        simp only [h0,mul_zero,integral_zero]
        exact tendsto_const_nhds
  simpa using hz

/-- Mollifications arbitrarily close to the identity are available. -/
def Dense {ι : Type} (P : Model n R b) (X : ι → OU.State → ℝ) : Prop :=
  ∀ ρ τ : ℝ, 0 < ρ → 0 < τ → ∃ q : Symbol, Close q τ ∧ Reads P X q ρ

theorem sharp_limit (h : Dense P S.X) {B : Vertex n} {A : ℝ} (hB : B.Bounded A)
    {f : Lp ℝ 2 OU.μ} (hf : f ∈ (halfSpace S)ᗮ) :
    Tendsto (fun l => ∫ s, f s * sharp P B l s ∂OU.μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε/(4*(‖f‖+1))
  have hn := norm_nonneg f
  have he : 0 < e := by unfold e; positivity
  have hfe : ‖f‖*e ≤ ε/4 := by
    have h1 : (‖f‖+1)*e = ε/4 := by unfold e; field_simp
    linarith
  let K := 100*A^2*rowSize P + 1
  have hr := rowSize_nonneg P
  have hK : 0 < K := by unfold K; positivity
  let ρ := min (π/2) (e^2/K)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  let δ := e^2/(4*K)
  have hδ : 0 < δ := by unfold δ; positivity
  let τ := δ*(e^2/(2*K))
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨q,hq,hR⟩ := h ρ τ hρ hτ
  have hC := hB.core ρ
  have hKs : 100*A^2*rowSize P ≤ K := by unfold K; linarith
  have d1 (l : ℕ) : √(∫ s, |sharp P B l s - sharp P (B.core ρ) l s|^2 ∂OU.μ) ≤ e := by
    rw [sqrt_le_left he.le]
    refine (core_distance P l hB hρ).2.trans ?_
    have h1 : 2*ρ/π ≤ e^2/K := by
      rw [div_le_iff₀ pi_pos]
      have h2 : ρ ≤ e^2/K := min_le_right _ _
      have h3 : 0 ≤ e^2/K := by positivity
      nlinarith [pi_gt_three]
    calc 25*A^2*rowSize P*(2*ρ/π) ≤ K*(e^2/K) :=
          mul_le_mul (by nlinarith [mul_nonneg (sq_nonneg A) hr]) h1 (by positivity) hK.le
      _ = e^2 := by field_simp
  have d2 (l : ℕ) : √(∫ s, |total P q l (B.core ρ) s - sharp P (B.core ρ) l s|^2 ∂OU.μ) ≤ e := by
    rw [sqrt_le_left he.le]
    refine (symbol_distance P hq l hC hδ).2.trans ?_
    have h1 : τ/δ + 2*δ = e^2/K := by unfold τ δ; field_simp; ring
    rw [h1]
    calc A^2*(100*rowSize P*(e^2/K)) = (100*A^2*rowSize P)*(e^2/K) := by ring
      _ ≤ K*(e^2/K) := mul_le_mul_of_nonneg_right hKs (by positivity)
      _ = e^2 := by field_simp
  have ht := Metric.tendsto_nhds.mp (mollified_limit P (min_le_left _ _) hR hB hf) (ε/2)
    (half_pos hε)
  filter_upwards [ht] with l hl
  rw [Real.dist_eq,sub_zero] at hl ⊢
  have p1 := (pair_bound f (total_mem P Symbol.one l hB) (total_mem P Symbol.one l hC)).trans
    ((mul_le_mul_of_nonneg_left (d1 l) hn).trans hfe)
  have p2 := (pair_bound f (total_mem P q l hC) (total_mem P Symbol.one l hC)).trans
    ((mul_le_mul_of_nonneg_left (d2 l) hn).trans hfe)
  rw [abs_le] at p1 p2
  rw [abs_lt] at hl ⊢
  constructor <;> linarith [p1.1,p1.2,p2.1,p2.2,hl.1,hl.2]

/-- The sharp cutoffs and a sequence of half polynomials have a common limit. -/
theorem exists_half (h : Dense P S.X) {B : Vertex n} {A : ℝ} (hB : B.Bounded A) :
    ∃ (H : Lp ℝ 2 OU.μ) (g : ℕ → S.Half),
      Tendsto (fun l => (total_mem P Symbol.one l hB).toLp _) atTop (𝓝 H) ∧
      Tendsto (fun l => halfLp (g l)) atTop (𝓝 H) := by
  obtain ⟨C,hC,ht⟩ := finite_tail P B hB
  let u (l : ℕ) : Lp ℝ 2 OU.μ := (total_mem P Symbol.one l hB).toLp _
  have hu (l : ℕ) : ⇑(u l) =ᵐ[OU.μ] sharp P B l := MemLp.coeFn_toLp _
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff'.mpr ?_
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => C * (1/2:ℝ)^n) atTop (𝓝 0) := by
      simpa using! summable_geometric_two.tendsto_atTop_zero.const_mul C
    obtain ⟨m,hm,hε'⟩ := ((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hε))).exists
    refine ⟨m,fun l hl => lt_of_le_of_lt ?_ hε'⟩
    have hb := (ht m hm l hl).2
    have hd := GaussianSites.norm_gap (X := sharpSystem P B) (u l) (u m) (hu l) (hu m)
    exact le_of_sq_le_sq (hd.trans_le hb) (by positivity)
  obtain ⟨H,hH⟩ := cauchySeq_tendsto_of_complete hc
  have hmem : H ∈ (halfSpace S).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    intro f hf
    have h1 : Tendsto (fun l => ⟪f,u l⟫_ℝ) atTop (𝓝 ⟪f,H⟫_ℝ) :=
      (tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) hH
    refine tendsto_nhds_unique h1 ((sharp_limit P h hB hf).congr fun l => ?_)
    rw [inner_integral]
    exact integral_congr_ae ((hu l).mono fun s hs => by dsimp only; rw [hs])
  have hx : H ∈ closure (halfSpace S : Set (Lp ℝ 2 OU.μ)) := hmem
  obtain ⟨y,hy,hyt⟩ := mem_closure_iff_seq_limit.mp hx
  choose g hg using hy
  exact ⟨H,g,hH,by simpa only [hg] using hyt⟩

end Pairing
end Ordered.RingLoop
end
