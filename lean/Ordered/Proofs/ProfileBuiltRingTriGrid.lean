-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingTriPower
public import Ordered.Proofs.LatitudeGeoRingCubeTails

/-! Triangle row on the ring grids. The differences of the triangles converge in measure on triples of points. Their power 16/15 is bounded, so they converge in L¹, and the rows converge to the integral of the limit. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal
namespace Ordered.Profile.Built.TriGrid
open Charts Charts.Physical

section General
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A uniform bound above the exponent one. -/
theorem strong_of_higher [IsFiniteMeasure μ] {u : ℕ → X → ℝ} {v : X → ℝ} (h : Converges μ u v)
    {p K : ℝ≥0∞} (hp : 1 ≤ p) (he : 0 < 1/(1:ℝ) - 1/p.toReal)
    (hK : K ≠ ∞) (hb : ∀ n, eLpNorm (u n) p μ ≤ K) : Strong μ 1 u v := by
  let r := 1/(1:ℝ) - 1/p.toReal
  have h0 : 0 < r := he
  have hu (n : ℕ) (s : Set X) : eLpNorm (u n) 1 (μ.restrict s) ≤ K * (μ s)^r := by
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (h.meas n).aestronglyMeasurable.restrict
      (μ := μ.restrict s)
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one] at hh
    exact hh.trans (mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (hb n)) le_rfl)
  have hUI : UniformIntegrable u 1 μ := by
    constructor
    · have ht : Tendsto (fun ε : ℝ≥0∞ => K * ε^r) (𝓝 0) (𝓝 0) := by
        have hs := ENNReal.Tendsto.const_mul (a := K)
          ((ENNReal.continuous_rpow_const (y := r)).tendsto 0) (Or.inr hK)
        simpa only [ENNReal.zero_rpow_of_pos h0, mul_zero] using hs
      refine tendsto_nhds_bot_mono ht (Eventually.of_forall fun ε =>
        iSup_le fun n => iSup_le fun s => iSup_le fun hs => ?_)
      exact (hu n s).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hs h0.le))
    · have hh (n : ℕ) : eLpNorm (u n) 1 μ ≤ K * (μ univ)^r := by simpa using hu n univ
      exact (iSup_le hh).trans_lt (ENNReal.mul_lt_top hK.lt_top
        (ENNReal.rpow_lt_top_of_nonneg h0.le (measure_ne_top _ _)))
  have hv := hUI.memLp_of_tendstoInMeasure h.lim one_ne_zero
  exact ⟨h.meas, fun n => hUI.memLp one_ne_zero n, hv,
    tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
      (fun n => (h.meas n).aestronglyMeasurable) hv hUI.unifIntegrable h.lim⟩

def weight (l : ℤ) : ℝ := 1/(l:ℝ)^2 + if l = 0 then 1 else 0

theorem weight_pos (l : ℤ) : 0 < weight l := by
  unfold weight
  split
  next h => subst h; norm_num
  next h => have : (l:ℝ) ≠ 0 := by exact_mod_cast h
            positivity

theorem weight_summable : Summable weight :=
  (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).add (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable

/-- One subsequence serves countably many limits in measure. -/
theorem common_sequence [IsFiniteMeasure μ] {w : ℤ → ℕ → X → ℝ} {F : ℤ → X → ℝ}
    (h : ∀ l, Converges μ (w l) (F l)) (hF : ∀ l, Measurable (F l)) {ns : ℕ → ℕ} (hns : StrictMono ns) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂μ, ∀ l, Tendsto (fun i => w l (ns (s i)) x) atTop (𝓝 (F l x)) := by
  let q := fun (l : ℤ) (n : ℕ) (x : X) => min 1 |w l n x - F l x| * weight l
  have q0 (l n x) : 0 ≤ q l n x := mul_nonneg (le_min zero_le_one (abs_nonneg _)) (weight_pos l).le
  have q1 (l n x) : q l n x ≤ weight l := mul_le_of_le_one_left (weight_pos l).le (min_le_left _ _)
  have hq (l) : Converges μ (q l) (fun _ => 0) := by
    have hc : Converges μ (fun _ : ℕ => F l) (F l) :=
      Converges.ae (fun _ => hF l) (ae_of_all _ fun _ => tendsto_const_nhds)
    have hop : Continuous (Function.uncurry fun a b : ℝ => min 1 |a-b| * weight l) := by
      unfold Function.uncurry
      fun_prop
    exact ((h l).combine hc _ hop.measurable (ae_of_all _ fun _ => hop.continuousAt)).congr
      (fun _ _ => rfl) (fun x => by simp)
  have hs := Converges.series (F := fun _ _ => 0) (a := weight)
    (fun n => (StronglyMeasurable.tsum fun l => ((hq l).meas n).stronglyMeasurable).measurable)
    hq weight_summable (fun l => (weight_pos l).le) q0 (fun _ _ => le_rfl) (fun l _ => q1 l)
  obtain ⟨s,hs',h1⟩ := (hs.lim.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨s,hs',?_⟩
  filter_upwards [h1] with x hx l
  rw [tsum_zero] at hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < min 1 ε * weight l := mul_pos (lt_min one_pos hε) (weight_pos l)
  filter_upwards [hx.eventually (gt_mem_nhds hd)] with i hi
  have h2 : q l (ns (s i)) x ≤ ∑' l, q l (ns (s i)) x :=
    (Summable.of_nonneg_of_le (fun l => q0 l _ x) (fun l => q1 l _ x) weight_summable).le_tsum l
      fun j _ => q0 j _ x
  have h3 := lt_of_mul_lt_mul_right (h2.trans_lt hi) (weight_pos l).le
  rw [Real.dist_eq]
  rcases min_lt_iff.mp (h3.trans_le le_rfl) with h4 | h4
  · exact absurd (h4.trans_le (min_le_left _ _)) (lt_irrefl _)
  · exact h4.trans_le (min_le_right _ _)

/-- Pointwise limit of the triangle series. -/
theorem tri_tendsto {a b c : ℕ → ℤ → ℝ} {A B C : ℤ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha : ∀ r i, 0 ≤ a r i) (hb : ∀ r i, 0 ≤ b r i) (hc : ∀ r i, 0 ≤ c r i)
    (ha' : ∀ r (i : ℤ), 2 ≤ |i| → a r i ≤ T/(i:ℝ)^2) (hb' : ∀ r (i : ℤ), 2 ≤ |i| → b r i ≤ T/(i:ℝ)^2)
    (hc' : ∀ r (i : ℤ), 2 ≤ |i| → c r i ≤ T/(i:ℝ)^2)
    (la : ∀ i, Tendsto (fun r => a r i) atTop (𝓝 (A i))) (lb : ∀ i, Tendsto (fun r => b r i) atTop (𝓝 (B i)))
    (lc : ∀ i, Tendsto (fun r => c r i) atTop (𝓝 (C i))) :
    Tendsto (fun r => ∑' l, triTerm (a r) (b r) (c r) l) atTop (𝓝 (∑' l, triTerm A B C l)) := by
  have bound {a : ℕ → ℤ → ℝ} {A : ℤ → ℝ} (ha : ∀ r i, 0 ≤ a r i)
      (ha' : ∀ r (i : ℤ), 2 ≤ |i| → a r i ≤ T/(i:ℝ)^2)
      (la : ∀ i, Tendsto (fun r => a r i) atTop (𝓝 (A i))) :
      ∃ (α : ℤ → ℝ) (M : ℝ), (∀ r i, a r i^2 ≤ α i) ∧ (∀ i, 0 ≤ α i) ∧ Summable α ∧ 0 ≤ M ∧
        ∀ r i, a r i^2 ≤ M := by
    choose m hm using fun i => (la i).bddAbove_range
    have hm' (r i) : a r i ≤ m i := hm i ⟨r,rfl⟩
    let α := fun i : ℤ => (if i ∈ Finset.Icc (-1:ℤ) 1 then m i^2 else 0) + T^2*(1/(i:ℝ)^4)
    have h1 (r i) : a r i^2 ≤ α i := by
      unfold α
      split
      · have := pow_le_pow_left₀ (ha r i) (hm' r i) 2
        have : 0 ≤ T^2*(1/(i:ℝ)^4) := by positivity
        linarith
      next h =>
        have hi : 2 ≤ |i| := by
          by_contra! hh
          apply h
          rw [Finset.mem_Icc]
          have := abs_lt.mp hh
          omega
        have := pow_le_pow_left₀ (ha r i) (ha' r i hi) 2
        rw [zero_add]
        refine this.trans_eq ?_
        rw [div_pow,← pow_mul,mul_one_div]
    have h2 : Summable α := (summable_of_ne_finset_zero (s := Finset.Icc (-1:ℤ) 1)
      (fun i hi => by simp only [hi,ite_false])).add
        ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 4)).mul_left _)
    have h0 (i) : 0 ≤ α i := (sq_nonneg _).trans (h1 0 i)
    exact ⟨α,∑' i, α i,h1,h0,h2,tsum_nonneg h0,fun r i => (h1 r i).trans (h2.le_tsum i fun j _ => h0 j)⟩
  obtain ⟨α,-,a1,a0,as,-,-⟩ := bound ha ha' la
  obtain ⟨-,M,-,-,-,hM,b1⟩ := bound hb hb' lb
  obtain ⟨γ,-,c1,c0,cs,-,-⟩ := bound hc hc' lc
  have cs' : Summable (fun i => γ (-i)) := (Equiv.neg ℤ).summable_iff.mpr cs
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun l : ℤ × ℤ => M*(α l.1*γ (-l.2)))
    ((as.mul_of_nonneg cs' a0 fun _ => c0 _).mul_left M) (fun l => ?_)
    (Eventually.of_forall fun r l => ?_)
  · exact (((la _).pow 2).mul ((lb _).pow 2)).mul ((lc _).pow 2)
  · rw [Real.norm_of_nonneg (by unfold triTerm; positivity)]
    unfold triTerm
    calc _ = b r (l.2-l.1)^2*(a r l.1^2*c r (-l.2)^2) := by ring
      _ ≤ _ := mul_le_mul (b1 _ _) (mul_le_mul (a1 _ _) (c1 _ _) (sq_nonneg _) (a0 _))
        (by positivity) hM

variable {ι : Type*} [Fintype ι] {G : Mesh ι} (Q : Cells μ G)

theorem measurable_triple (f : ι → ι → ι → ℝ) :
    Measurable fun p : X × X × X => f (Q.site p.1) (Q.site p.2.1) (Q.site p.2.2) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hs : Measurable Q.site := measurable_to_countable' Q.measurable
  have hf : Measurable (fun q : ι × ι × ι => f q.1 q.2.1 q.2.2) := measurable_of_countable _
  exact hf.comp ((hs.comp measurable_fst).prodMk
    ((hs.comp (measurable_fst.comp measurable_snd)).prodMk (hs.comp (measurable_snd.comp measurable_snd))))

theorem triple_bound (f : ι → ι → ι → ℝ) (i j k : ι) : |f i j k| ≤ ∑ i, ∑ j, ∑ k, |f i j k| :=
  (Finset.single_le_sum (f := fun k => |f i j k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
    ((Finset.single_le_sum (f := fun j => ∑ k, |f i j k|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, |f i j k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)))

variable [IsFiniteMeasure μ]

theorem triple_mem (f : ι → ι → ι → ℝ) (p : ℝ≥0∞) : MemLp (fun p : X × X × X =>
    f (Q.site p.1) (Q.site p.2.1) (Q.site p.2.2)) p (μ.prod (μ.prod μ)) :=
  MemLp.of_bound (measurable_triple Q f).aestronglyMeasurable _
    (ae_of_all _ fun _ => triple_bound f _ _ _)

/-- Integrate two points of a triple. -/
theorem triple_row (f : ι → ι → ι → ℝ) (x : X) :
    (∫ q : X × X, Q.density (Q.site q.1) * Q.density (Q.site q.2) *
      f (Q.site x) (Q.site q.1) (Q.site q.2) ∂μ.prod μ) =
      ∑ y, ∑ z, G.w y * G.w z * f (Q.site x) y z := by
  have hi := memLp_one_iff_integrable.mp
    (Q.pair_mem (fun i j => Q.density i * Q.density j * f (Q.site x) i j) 1)
  rw [integral_prod _ hi]
  have h1 (y : X) : (∫ z, Q.density (Q.site y) * Q.density (Q.site z) *
      f (Q.site x) (Q.site y) (Q.site z) ∂μ) =
      Q.density (Q.site y) * ∑ z, G.w z * f (Q.site x) (Q.site y) z := by
    rw [← Q.sum_eq (fun z => f (Q.site x) (Q.site y) z),← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  simp only [h1]
  rw [Q.sum_eq (fun y => ∑ z, G.w z * f (Q.site x) y z)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

end General

variable (P : Charts.Physical) {v : E} (e : Motion.Axes v) (K : FiniteParts.Flux.Resolution P.R)
  (S : P.HeatFamily (factor P))

/-- The limit of the local triangle difference. -/
def triDensity (x y z : Coordinates) : ℝ :=
  (∑' l : ℤ × ℤ, P.image e K l.1 x y^2 * P.image e K (l.2-l.1) y z^2 * P.image e K (-l.2) z x^2) /
    ((factor P).f (P.clock y)^3 * (factor P).f (P.clock z)^3) -
      P.resolvent S (x,y)^2 * P.resolvent S (y,z)^2 * P.resolvent S (z,x)^2

/-- The limit of the triangle rows. -/
def triLimit (x : Coordinates) : ℝ :=
  ∫ q, triDensity P e K S x q.1 q.2 ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))

variable (hS : P.RingLimit width_pos (width_small P) S)
  {n m N : ℕ → ℕ} [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)]
  (hn : ∀ r, 2 ≤ n r) (hn' : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
  (hN : Tendsto N atTop atTop) (hN2 : ∀ r, 2 ≤ N r)

abbrev triCells (n m N : ℕ → ℕ) [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)] (r : ℕ) :=
  P.partition width_pos (width_small P) (n r) (m r) (N r)

/-- The local difference on triples of points, with the densities of the cells. -/
def triStep (n m N : ℕ → ℕ) [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)] (r : ℕ)
    (p : Coordinates × Coordinates × Coordinates) : ℝ :=
  let Q := triCells P n m N r
  Q.density (Q.site p.2.1) * Q.density (Q.site p.2.2) *
    P.srTri (factor P) (Q.site p.1) (Q.site p.2.1) (Q.site p.2.2)

include hS hn hn' hm hN hN2

theorem triStep_converges : Converges ((P.coordMeasure (factor P)).prod
    ((P.coordMeasure (factor P)).prod (P.coordMeasure (factor P)))) (triStep P n m N)
    (fun p => triDensity P e K S p.1 p.2.1 p.2.2) := by
  let F := factor P
  let ν := P.coordMeasure F
  let Q := triCells P n m N
  have hmeas (r) : Measurable (triStep P n m N r) :=
    measurable_triple (Q r) fun i j k => (Q r).density j * (Q r).density k * P.srTri F i j k
  refine ⟨hmeas,(exists_seq_tendstoInMeasure_atTop_iff
    (fun r => (hmeas r).aestronglyMeasurable)).mpr fun ns hns => ?_⟩
  have hI (l : ℤ) := (P.image_strong e K width_pos (width_small P) S hS hn hn' hm hN l).conv
    (by norm_num)
  have hC := (P.resolvent_strong width_pos (width_small P) S hS hn hn' hm hN).conv (by norm_num)
  obtain ⟨s,hs,h1⟩ := common_sequence hI (fun l => P.cube_image_measurable e K l) hns
  obtain ⟨t,ht,h2⟩ := (hC.lim.comp (hns.comp hs).tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨T,hT,htail⟩ := P.image_tail
  refine ⟨s ∘ t,hs.comp ht,?_⟩
  let k := fun i => ns (s (t i))
  have hk : Tendsto k atTop atTop := hns.tendsto_atTop.comp (hs.tendsto_atTop.comp ht.tendsto_atTop)
  let H := fun q : Coordinates × Coordinates =>
    (∀ l, Tendsto (fun i => P.ringImage (n (k i)) (m (k i)) (N (k i)) l
      ((Q (k i)).site q.1) ((Q (k i)).site q.2)) atTop (𝓝 (P.image e K l q.1 q.2))) ∧
    Tendsto (fun i => (P.ringModel F (n (k i)) (m (k i)) (N (k i))).C
      ((Q (k i)).site q.1) ((Q (k i)).site q.2)) atTop (𝓝 (P.resolvent S q))
  have hH : ∀ᵐ q ∂ν.prod ν, H q := by
    filter_upwards [h1,h2] with q hq hq'
    exact ⟨fun l => (hq l).comp ht.tendsto_atTop,hq'⟩
  have qid : QuasiMeasurePreserving (id : Coordinates → Coordinates) ν ν := .id ν
  have q1 : QuasiMeasurePreserving
      (Prod.map id Prod.fst : Coordinates × Coordinates × Coordinates → Coordinates × Coordinates)
      (ν.prod (ν.prod ν)) (ν.prod ν) := qid.prodMap Measure.quasiMeasurePreserving_fst
  have q2 : QuasiMeasurePreserving
      (Prod.map id Prod.snd : Coordinates × Coordinates × Coordinates → Coordinates × Coordinates)
      (ν.prod (ν.prod ν)) (ν.prod ν) := qid.prodMap Measure.quasiMeasurePreserving_snd
  have q3 : QuasiMeasurePreserving (Prod.snd : Coordinates × Coordinates × Coordinates → _)
      (ν.prod (ν.prod ν)) (ν.prod ν) := Measure.quasiMeasurePreserving_snd
  have q4 : QuasiMeasurePreserving (Prod.swap : Coordinates × Coordinates → _)
      (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap.quasiMeasurePreserving
  filter_upwards [q1.ae hH,q3.ae hH,(q4.comp q2).ae hH] with p hxy hyz hzx
  obtain ⟨x,y,z⟩ := p
  have hc : Continuous F.f := F.continuous.pow 2
  have hf (u : Coordinates) : Tendsto (fun i => F.f (P.instant ((Q (k i)).site u).1)) atTop
      (𝓝 (F.f (P.clock u))) :=
    (hc.continuousAt.tendsto.comp (P.sampled_time (n' := n) (m' := m) hN u)).comp hk
  have hd (u : Coordinates) : Tendsto (fun i => (Q (k i)).density ((Q (k i)).site u)) atTop (𝓝 1) :=
    (P.partition_density width_pos (width_small P) (n' := n) (m' := m) hN u).comp hk
  have h0 (i l) (u w : RingSites (n (k i)) (m (k i)) (N (k i))) :=
    P.image_nonneg (hn (k i)) (m (k i)) (N (k i)) l u w
  have h3 (i) (l : ℤ) (u w : RingSites (n (k i)) (m (k i)) (N (k i))) (hl : 2 ≤ |l|) :=
    htail _ _ _ (hn (k i)) (hN2 (k i)) u w l hl
  have ht' := tri_tendsto (T := T) hT (fun i l => h0 i l ((Q (k i)).site x) ((Q (k i)).site y))
    (fun i l => h0 i l ((Q (k i)).site y) ((Q (k i)).site z))
    (fun i l => h0 i l ((Q (k i)).site z) ((Q (k i)).site x))
    (fun i l hl => h3 i l _ _ hl) (fun i l hl => h3 i l _ _ hl) (fun i l hl => h3 i l _ _ hl)
    hxy.1 hyz.1 hzx.1
  have hne : F.f (P.clock y)^3 * F.f (P.clock z)^3 ≠ 0 :=
    (mul_pos (pow_pos (F.positive _) 3) (pow_pos (F.positive _) 3)).ne'
  have h := ((hd y).mul (hd z)).mul ((ht'.div (((hf y).pow 3).mul ((hf z).pow 3)) hne).sub
    (((hxy.2.pow 2).mul (hyz.2.pow 2)).mul (hzx.2.pow 2)))
  rw [one_mul,one_mul] at h
  exact h

theorem triStep_strong : Strong ((P.coordMeasure (factor P)).prod
    ((P.coordMeasure (factor P)).prod (P.coordMeasure (factor P)))) 1 (triStep P n m N)
    (fun p => triDensity P e K S p.1 p.2.1 p.2.2) := by
  let F := factor P
  let ν := P.coordMeasure F
  let Q := triCells P n m N
  let α : ℝ := 16/15
  have hα : 0 < α := by norm_num [α]
  obtain ⟨s,hs0,hs⟩ := srTri_power P width_pos (width_small P)
  let D : ℝ := 25^3
  let B := ν.real univ * ((D*D)*s)
  have hB : 0 ≤ B := by unfold B D; positivity
  refine strong_of_higher (triStep_converges P e K S hS hn hn' hm hN hN2)
    (p := ENNReal.ofReal α) (K := ENNReal.ofReal (B^α⁻¹)) ?_ ?_ ENNReal.ofReal_ne_top fun r => ?_
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num [α])
  · rw [ENNReal.toReal_ofReal hα.le]
    norm_num [α]
  have hd (i) : 0 ≤ (Q r).density i ∧ (Q r).density i ≤ D := by
    have h := P.partition_bounds width_pos (width_small P) i (n := n r) (m := m r) (N := N r)
    refine ⟨?_,h.2⟩
    by_contra! hx
    have := h.1
    change 1 ≤ 25^3*(Q r).density i at this
    linarith
  have hdp (i) : (Q r).density i^α ≤ D*(Q r).density i := by
    obtain ⟨h1,h2⟩ := hd i
    rcases h1.eq_or_lt with h | h
    · rw [← h,Real.zero_rpow hα.ne',mul_zero]
    · have he : α = (1/15:ℝ)+1 := by norm_num [α]
      rw [he,Real.rpow_add h,Real.rpow_one]
      refine mul_le_mul_of_nonneg_right ?_ h1
      refine (Real.rpow_le_rpow h1 h2 (by norm_num)).trans ?_
      calc D^(1/15:ℝ) ≤ D^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num [D]) (by norm_num)
        _ = D := Real.rpow_one D
  let f := fun i j l => (Q r).density j * (Q r).density l * P.srTri F i j l
  let g := fun i j l => (Q r).density j * (Q r).density l * |P.srTri F i j l|^α
  have hfm := triple_mem (Q r) f (ENNReal.ofReal α)
  have hgm := memLp_one_iff_integrable.mp (triple_mem (Q r) g 1)
  change eLpNorm (fun p : Coordinates × Coordinates × Coordinates =>
    f ((Q r).site p.1) ((Q r).site p.2.1) ((Q r).site p.2.2)) _ (ν.prod (ν.prod ν)) ≤ _
  refine (hfm.eLpNorm_eq_integral_rpow_norm (by simpa using hα) ENNReal.ofReal_ne_top).trans_le ?_
  rw [ENNReal.toReal_ofReal hα.le]
  apply ENNReal.ofReal_le_ofReal
  refine Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) ?_ (by positivity)
  have hfg (i j l) : ‖f i j l‖^α ≤ (D*D)*g i j l := by
    obtain ⟨a1,-⟩ := hd j
    obtain ⟨b1,-⟩ := hd l
    unfold f g
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg a1 b1),
      Real.mul_rpow (mul_nonneg a1 b1) (abs_nonneg _),Real.mul_rpow a1 b1]
    have h := mul_le_mul (hdp j) (hdp l) (Real.rpow_nonneg b1 _) (mul_nonneg (by norm_num [D]) a1)
    calc _ ≤ (D*(Q r).density j*(D*(Q r).density l))*|P.srTri F i j l|^α :=
          mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (abs_nonneg _) _)
      _ = _ := by ring
  have hfi := memLp_one_iff_integrable.mp (triple_mem (Q r) (fun i j l => ‖f i j l‖^α) 1)
  refine (integral_mono hfi (hgm.const_mul (D*D)) fun p => hfg _ _ _).trans ?_
  rw [integral_const_mul,integral_prod _ hgm]
  have h1 : (∫ x, ∫ q : Coordinates × Coordinates, g ((Q r).site x) ((Q r).site q.1) ((Q r).site q.2)
      ∂ν.prod ν ∂ν) ≤ ∫ _x : Coordinates, s ∂ν := by
    refine integral_mono hgm.integral_prod_left (integrable_const _) fun x => ?_
    change (∫ q : Coordinates × Coordinates, g ((Q r).site x) ((Q r).site q.1) ((Q r).site q.2)
      ∂ν.prod ν) ≤ s
    refine (triple_row (Q r) (fun i j l => |P.srTri F i j l|^α) x).trans_le ?_
    exact hs (n r) (m r) (N r) (hn r) (hN2 r) _
  rw [integral_const,smul_eq_mul] at h1
  refine (mul_le_mul_of_nonneg_left h1 (by norm_num [D])).trans_eq ?_
  unfold B
  ring

/-- The grid half of the limit of the triangle row. -/
theorem tri_grid_limit : Strong (P.coordMeasure (factor P)) 1 (fun r x =>
      ∑ y, ∑ z, (P.ringModel (factor P) (n r) (m r) (N r)).mesh.w y *
        (P.ringModel (factor P) (n r) (m r) (N r)).mesh.w z *
          P.srTri (factor P) (P.label (n r) (m r) (N r) x) y z) (triLimit P e K S) := by
  have h := (triStep_strong P e K S hS hn hn' hm hN hN2).rows
  have he : (fun (r : ℕ) (x : Coordinates) => ∫ q, triStep P n m N r (x,q)
      ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))) = fun r x =>
      ∑ y, ∑ z, (P.ringModel (factor P) (n r) (m r) (N r)).mesh.w y *
        (P.ringModel (factor P) (n r) (m r) (N r)).mesh.w z *
          P.srTri (factor P) (P.label (n r) (m r) (N r) x) y z := by
    funext r x
    exact triple_row (triCells P n m N r) (P.srTri (factor P)) x
  rw [he] at h
  exact h

/-- The limit is integrable over pairs for almost every base point. -/
theorem tri_density_integrable : ∀ᵐ x ∂P.coordMeasure (factor P),
    Integrable (fun q : Coordinates × Coordinates => triDensity P e K S x q.1 q.2)
      ((P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))) :=
  (memLp_one_iff_integrable.mp (triStep_strong P e K S hS hn hn' hm hN hN2).limit).prod_right_ae

end Ordered.Profile.Built.TriGrid
end
