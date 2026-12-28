-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchRing
public import Ordered.Proofs.LatitudeGeoRingCubeLimit

/-! Free limits of the ring graphs for tests which converge. The residual converges to the formula of the ring with the limit of the diagonal and of the cube. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying Charts Charts.Latitude

/-- Uniformly Lipschitz tests with a uniform limit. -/
structure MatchTests (Q : Charts.Physical) (Λ : ℝ) (q : ℕ → ℝ → ℝ) (r : ℝ → ℝ) : Prop where
  each : ∀ i, Q.LipProfile Λ (q i)
  limit : Q.LipProfile Λ r
  lim : TendstoUniformlyOn q r atTop (Icc 0 Q.period)

variable (Q : Charts.Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < Q.period)
  (S : Q.HeatFamily (Q.smoothFactor ℓ hℓ hT))

/-- The increment row of the coupling of r against the limiting resolvent. -/
def matchCorrection (r : ℝ → ℝ) (x : Coordinates) : ℝ :=
  let k := fun x => Q.k (r (Q.clock x)) ((Q.smoothFactor ℓ hℓ hT).f (Q.clock x))
  ∫ y, (k x - k y) * Q.resolvent S (x,y) ^ 3 ∂Q.coordMeasure (Q.smoothFactor ℓ hℓ hT)

/-- The common limit of the residuals of both graph families, before the division by two. -/
def matchMass (D₁ D₃ : Coordinates → ℝ) (r : ℝ → ℝ) (x : Coordinates) : ℝ :=
  let F := Q.smoothFactor ℓ hℓ hT
  let t := Q.clock x
  Q.ringE (r t) (F.f t) (F.potential t) (D₁ x)
    (Charts.Physical.bracket (Q.k (r t) (F.f t)) (D₃ x) (matchCorrection Q hℓ hT S r x)) / 2

variable {Q}
theorem match_clock_mem (x : Coordinates) : Q.clock x ∈ Icc 0 Q.period :=
  Ico_subset_Icc_self (AxisCells.rep_mem Q.period_pos x.1)

theorem MatchTests.sampled {Λ : ℝ} {q : ℕ → ℝ → ℝ} {r : ℝ → ℝ} (h : MatchTests Q Λ q r) {t : ℕ → ℝ} {u : ℝ}
    (ht : ∀ i, t i ∈ Icc 0 Q.period) (hu : u ∈ Icc 0 Q.period) (hl : Tendsto t atTop (𝓝 u)) :
    Tendsto (fun i => q i (t i)) atTop (𝓝 (r u)) := by
  have h₁ : Tendsto (fun i => r (t i)) atTop (𝓝 (r u)) :=
    ((h.limit.continuousOn u hu).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall ht⟩)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.lim (ε/2) (by positivity),
    Metric.tendsto_nhds.mp h₁ (ε/2) (by positivity)] with i hi hj
  have h₂ := hi (t i) (ht i)
  rw [dist_comm] at h₂
  exact (dist_triangle _ (r (t i)) _).trans_lt (by linarith)

variable {n : ℕ → ℕ} [∀ i, NeZero (n i)] (H : ∀ i, Model (n i) Q.R Q.period)
  (g : ℕ → Grid Q.period Q.R) [∀ i, NeZero (g i).N] [∀ i, NeZero (g i).m]

abbrev matchLabel (i : ℕ) (x : Coordinates) := Q.label (n i) (g i).m (g i).N x

theorem match_vertex (i : ℕ) (x : Coordinates) :
    position Q (g i) (n i) ((placement Q (H i) (g i) hℓ hT).site x) = matchLabel g i x (n := n) :=
  (position Q (g i) (n i)).apply_symm_apply _

variable {Λ d a b : ℝ} (C : MatchCaps Q hℓ hT Λ d a b) (hN : ∀ i, 2 ≤ (g i).N)
  {q : ℕ → ℝ → ℝ} {r : ℝ → ℝ} (hq : MatchTests Q Λ q r)
  (hr : ∀ i y, |profileResidual Q hℓ hT (H i) (g i) (hN i) (q i) y| ≤ d)
  (hn' : Tendsto n atTop atTop) (hm : Tendsto (fun i => (g i).m) atTop atTop)
  (hN' : Tendsto (fun i => (g i).N) atTop atTop) (hS : Q.RingLimit hℓ hT S)

abbrev matchRings (i : ℕ) := matchRing Q hℓ hT (H i) (g i) C (hN i) (hq.each i) (hr i)

def matchRings_heat :
    ScaleEvolution.Grid.HeatLimit (matchRings hℓ hT H g C hN hq hr) (fun t => (S.kernel t).val) where
  D := 25^3
  pos := by positivity
  lower i y := (Q.partition_bounds hℓ hT (position Q (g i) (n i) y)).1
  upper i y := by
    have h := (Q.partition_bounds hℓ hT (position Q (g i) (n i) y)).2
    exact Real.sqrt_le_iff.mpr ⟨by positivity,h.trans (by norm_num)⟩
  densities x := (Q.partition_density hℓ hT (n' := n) (m' := fun i => (g i).m) hN' x).congr
    fun i => congrArg (Q.partition hℓ hT (n i) (g i).m (g i).N).density
      ((position Q (g i) (n i)).apply_symm_apply _).symm
  meas := S.measurable
  heat t ht := by
    have hrings (i) : 2 ≤ n i := (H i).rings
    have he := (Q.coordinate_heat hℓ hT hrings hN' S.kernel S.half
      (hS n (fun i => (g i).m) (fun i => (g i).N) hrings hn' hm hN') t ht).1
    have h : (fun i => ((matchRings hℓ hT H g C hN hq hr i).cells.embedded t).val) =
        (fun i => ((Q.partition hℓ hT (n i) (g i).m (g i).N).embedded t).val) :=
      funext fun i => embedded_eq Q (H i) (g i) hℓ hT (hN i) t
    rw [h]
    exact he

include hN' in
theorem match_sample (x : Coordinates) :
    Tendsto (fun i => Q.instant (matchLabel g i x (n := n)).1) atTop (𝓝 (Q.clock x)) :=
  Q.sampled_time (n' := n) (m' := fun i => (g i).m) hN' x

include hN' hq in
theorem match_test_limit : Converges (Q.coordMeasure (Q.smoothFactor ℓ hℓ hT))
    (fun i x => q i (Q.instant (matchLabel g i x (n := n)).1)) (fun x => r (Q.clock x)) := by
  refine Converges.ae (fun i => (Q.partition hℓ hT (n i) (g i).m (g i).N).step
    (fun y => q i (Q.instant y.1))) (ae_of_all _ fun x => ?_)
  exact hq.sampled (fun i => Q.instant_mem _) (match_clock_mem x) (match_sample g hN' x)

include hN' in
theorem match_factor_limit : Converges (Q.coordMeasure (Q.smoothFactor ℓ hℓ hT))
    (fun i x => (Q.smoothFactor ℓ hℓ hT).f (Q.instant (matchLabel g i x (n := n)).1))
    (fun x => (Q.smoothFactor ℓ hℓ hT).f (Q.clock x)) := by
  refine Converges.ae (fun i => (Q.partition hℓ hT (n i) (g i).m (g i).N).step
    (fun y => (Q.smoothFactor ℓ hℓ hT).f (Q.instant y.1))) (ae_of_all _ fun x => ?_)
  have hc : Continuous (Q.smoothFactor ℓ hℓ hT).f := (Q.smoothFactor ℓ hℓ hT).continuous.pow 2
  exact (hc.tendsto _).comp (match_sample g hN' x)

theorem match_offset {N : ℕ} (i : Fin N) : Winding.offset i i = 0 := by
  simp [Winding.offset]

/-- The cube row on the native labels in terms of the images on the product mesh. -/
theorem match_native_cube {n : ℕ} (H : Model n Q.R Q.period) (g : Grid Q.period Q.R)
    [NeZero g.N] [NeZero g.m] (hN : 2 ≤ g.N) (y : IndexAt n g) :
    H.Jg g unitWeight y.2.1 0 -
      ((H.native g).change (profileFactor Q hℓ hT g)).row (profileC Q hℓ hT H g hN) 1 y =
    let G := Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N
    ∑ z, G.mesh.w z * ((∑' l : ℤ, Q.ringImage n g.m g.N l (position Q g n y) z ^ 3) / G.f z ^ 3 -
      G.C (position Q g n y) z ^ 3) := by
  let G := Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N
  dsimp only
  rw [← (position Q g n).sum_comp,H.line_row,Charts.Mesh.row,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : 0 < profileFactor Q hℓ hT g z := (physicalClock Q g hℓ hT).pos z
  have hf : G.f (position Q g n z) = profileFactor Q hℓ hT g z := rfl
  have hw : G.mesh.w (position Q g n z) = profileFactor Q hℓ hT g z ^ 3 * H.volumeCell g z :=
    ((changed_relabel Q H g hℓ hT).mass z).symm
  have hv : ((H.native g).change (profileFactor Q hℓ hT g)).w z =
      profileFactor Q hℓ hT g z ^ 3 * H.volumeCell g z := rfl
  rw [wrap_cubes Q H g,hw,hf,hv,profileC_ring]
  change _ - _ * 1 * _ = _
  field_simp

theorem match_native_residual {n : ℕ} (H : Model n Q.R Q.period) (g : Grid Q.period Q.R)
    [NeZero g.N] [NeZero g.m] (hN : 2 ≤ g.N) (q : ℝ → ℝ) (y : IndexAt n g) :
    profileResidual Q hℓ hT H g hN q y =
      let F := Q.smoothFactor ℓ hℓ hT
      let G := Q.ringModel F n g.m g.N
      let y := position Q g n y
      let t := Q.instant y.1
      Q.ringE (q t) (F.f t) (G.V y)
        (G.C y y - Q.ringImage n g.m g.N 0 y y / F.f t)
        (Charts.Physical.bracket (Q.k (q t) (F.f t))
          (∑ z, G.mesh.w z * ((∑' l : ℤ, Q.ringImage n g.m g.N l y z ^ 3) / G.f z ^ 3 -
            G.C y z ^ 3))
          (G.deltaRow Q (fun z => q (Q.instant z.1)) y)) := by
  let F := Q.smoothFactor ℓ hℓ hT
  let G := Q.ringModel F n g.m g.N
  let y' := position Q g n y
  let t := Q.instant y'.1
  have hf : profileFactor Q hℓ hT g y = F.f t := rfl
  have hk : profileK Q hℓ hT g q y = Q.k (q t) (F.f t) := by
    rw [profileK,profile_time Q g y]
    rfl
  have hp : (H.native g).pot (profileFactor Q hℓ hT g) y = G.V y' :=
    (native_relabel Q H g).pot G.f y
  have hv : (H.S g).v y.2 = Q.ringImage n g.m g.N 0 y' y' := by
    rw [H.variance_wrap,wrap_ring Q H g,match_offset,zero_add]
  have hi : ((H.native g).change (profileFactor Q hℓ hT g)).increment (profileC Q hℓ hT H g hN)
      (profileK Q hℓ hT g q) y = G.deltaRow Q (fun z => q (Q.instant z.1)) y' := by
    rw [profileK_ring]
    exact (changed_relabel Q H g hℓ hT).increment (profile_valid Q hℓ hT H g hN) G.ok
      (G.k Q (fun z => q (Q.instant z.1))) y
  unfold profileResidual
  dsimp only
  rw [match_native_cube,hp,hv,hi,hk,hf,profileC_ring,profile_time Q g y] <;> rfl

/-- The residual of a ring graph at the vertex of x, in the labels of the product mesh. -/
theorem match_ring_mass (i : ℕ) (x : Coordinates) :
    ScaleEvolution.Grid.mass (matchRings hℓ hT H g C hN hq hr) i x =
      let F := Q.smoothFactor ℓ hℓ hT
      let G := Q.ringModel F (n i) (g i).m (g i).N
      let y := matchLabel g i x (n := n)
      let t := Q.instant y.1
      Q.ringE (q i t) (F.f t) (G.V y)
        (G.C y y - Q.ringImage (n i) (g i).m (g i).N 0 y y / F.f t)
        (Charts.Physical.bracket (Q.k (q i t) (F.f t))
          (∑ z, G.mesh.w z * ((∑' l : ℤ, Q.ringImage (n i) (g i).m (g i).N l y z ^ 3) / G.f z ^ 3 -
            G.C y z ^ 3))
          (G.deltaRow Q (fun z => q i (Q.instant z.1)) y)) / 2 := by
  dsimp only
  change profileResidual Q hℓ hT (H i) (g i) (hN i) (q i) ((placement Q (H i) (g i) hℓ hT).site x)/2 = _
  rw [match_native_residual,match_vertex]

def matchRings_free {D₁ D₃ : Coordinates → ℝ}
    (h₁ : Converges (Q.coordMeasure (Q.smoothFactor ℓ hℓ hT)) (fun i x =>
        let y := Q.label (n i) (g i).m (g i).N x
        (Q.ringModel (Q.smoothFactor ℓ hℓ hT) (n i) (g i).m (g i).N).C y y -
          Q.ringImage (n i) (g i).m (g i).N 0 y y / (Q.smoothFactor ℓ hℓ hT).f (Q.instant y.1)) D₁)
    (h₃ : Converges (Q.coordMeasure (Q.smoothFactor ℓ hℓ hT)) (fun i x =>
        let y := Q.label (n i) (g i).m (g i).N x
        let G := Q.ringModel (Q.smoothFactor ℓ hℓ hT) (n i) (g i).m (g i).N
        ∑ z, G.mesh.w z * ((∑' l : ℤ, Q.ringImage (n i) (g i).m (g i).N l y z ^ 3) / G.f z ^ 3 -
          G.C y z ^ 3)) D₃) :
    ScaleEvolution.Grid.Free (matchRings hℓ hT H g C hN hq hr) (fun t => (S.kernel t).val)
      (fun x => Q.k (r (Q.clock x)) ((Q.smoothFactor ℓ hℓ hT).f (Q.clock x)))
      (matchMass Q hℓ hT S D₁ D₃ r) where
  heat := matchRings_heat hℓ hT S H g C hN hq hr hn' hm hN' hS
  coupling := by
    refine (Q.k_limit (match_test_limit hℓ hT g (n := n) hq hN') (match_factor_limit hℓ hT g (n := n) hN')
      (fun x => (Q.smoothFactor ℓ hℓ hT).positive _)).congr (fun i x => ?_) (fun _ => rfl)
    change _ = profileK Q hℓ hT (g i) (q i) ((placement Q (H i) (g i) hℓ hT).site x)
    rw [profileK_ring,Function.comp_apply,match_vertex]
    rfl
  residual := by
    have hrings (i) : 2 ≤ n i := (H i).rings
    have hc := (Q.coordinate_rows hℓ hT hrings hN' S.kernel S.half
      (hS n (fun i => (g i).m) (fun i => (g i).N) hrings hn' hm hN') S.measurable
      hq.limit.continuousOn hq.lim (by norm_num : (0:ℝ) ≤ 5) C.lip
      (fun i => (hq.each i).bounds C.lip)).2.conv one_ne_zero
    refine (Q.ring_limit (match_test_limit hℓ hT g (n := n) hq hN') (match_factor_limit hℓ hT g (n := n) hN')
      (Q.coordinate_potential hℓ hT hN' n (fun i => (g i).m)) h₁ h₃ hc
      (fun x => zero_lt_one.trans_le (hq.limit.range _ (match_clock_mem x)).1)
      (fun x => (Q.smoothFactor ℓ hℓ hT).positive _)).congr (fun i x => ?_) (fun _ => rfl)
    exact (match_ring_mass hℓ hT H g C hN hq hr i x).symm

end Ordered.RingModes.Model
end
