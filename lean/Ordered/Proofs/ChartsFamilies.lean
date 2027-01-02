-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsLinked
public import Ordered.Proofs.ChartsPartition
public import Ordered.Proofs.ChartsEnergy

/-!
# Explicit sequences of mesh sizes and graphs
A dyadic refinement
of a seeded atlas and ring meshes with an even number of time steps.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace Ordered.Charts

namespace Atlas

variable {X : Type*} [MetricSpace X] (A : Atlas X)

theorem small_dyadic : ∃ m : ℕ, ∀ n ≥ m, 6 * (1 / 2 : ℝ) ^ n ≤ A.gap := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).const_mul 6
  rw [mul_zero] at ht
  exact eventually_atTop.1 ((ht.eventually (gt_mem_nhds A.positive)).mono
    fun _ hn => hn.le)

def spacing (n : ℕ) := (1 / 2 : ℝ) ^ (n + A.small_dyadic.choose)

theorem spacing_pos (n : ℕ) : 0 < A.spacing n := by unfold spacing; positivity

theorem spacing_small (n : ℕ) : 6 * A.spacing n ≤ A.gap :=
  A.small_dyadic.choose_spec _ (Nat.le_add_left ..)

theorem spacing_lim : Tendsto A.spacing atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp
    (tendsto_add_atTop_nat A.small_dyadic.choose)

variable [CompactSpace X]

def net (n : ℕ) : Net (A.spacing n) (A.seeds (A.spacing n)) :=
  Classical.choice (A.exists_family (A.spacing_pos n)
    (by linarith [A.spacing_small n, A.spacing_pos n]))

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [μ.IsOpenPosMeasure] (area : Set X → ℝ)

def graphs (μ : Measure X) (area : Set X → ℝ) (n : ℕ) :=
  (A.net n).mesh μ.real area

omit [BorelSpace X] in
theorem valid (ha : ∀ S, 0 ≤ area S) (n : ℕ) : (A.graphs μ area n).Valid :=
  (A.net n).valid_mesh ((A.net n).positive (A.spacing_pos n)) ha

omit [BorelSpace X] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
/-- A single fixed positive buffer works simultaneously at all later mesh
sizes in both copies of the annulus. -/
theorem exact_eventually (he : A.Rectangles μ.real area) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ (b : Bool) (i : (A.net n).centers), A.Inside b i r →
      (A.graphs μ area n).w i = A.spacing n ^ 3 ∧
      (∀ j, (A.graphs μ area n).c i j =
        if dist (i : X) (j : X) = A.spacing n then A.spacing n else 0) ∧
      (∃ z : Lattice, A.coord b i = Grid.point (A.spacing n) z ∧
        ∃ e : (Axis × Bool) ≃ {j : (A.net n).centers // 0 < (A.graphs μ area n).c i j},
          ∀ d, A.coord b (e d).val = Grid.point (A.spacing n) (Grid.step z d)) := by
  have ht := A.spacing_lim.const_mul 6
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn
  intro b i hx
  have hp := A.spacing_pos n
  have hg := A.spacing_small n
  have shrink {s : ℝ} (hs : s ≤ r) : A.Inside b i s :=
    ⟨hx.mem, (Metric.ball_subset_ball hs).trans hx.ambient,
      (Metric.ball_subset_ball hs).trans hx.euclid⟩
  have h4 : A.Inside b i (4 * A.spacing n) := shrink (by linarith)
  have h6 : A.Inside b i (6 * A.spacing n) := shrink hn.le
  exact ⟨site_volume _ he hp (by linarith) h4 i.property,
    fun j => conductance _ he hp hg i j h6, six _ he hp hg i h6⟩

/-- This local hypothesis about metric bisectors is used only to identify
the volumes of closed cells with the masses of the tie-broken partition. -/
def NullBisectors (μ : Measure X) : Prop :=
  ∀ i j : X, i ≠ j → μ {x | dist x i = dist x j} = 0

omit [BorelSpace X] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
theorem no_ties (h : NullBisectors μ) (n : ℕ) : (A.net n).NoTies μ :=
  (A.net n).noTies_of_bisectors fun i j hij => h i j (fun he => hij (Subtype.ext he))

def cells (h : NullBisectors μ) (n : ℕ) : Cells μ (A.graphs μ area n) :=
  (A.net n).partition area (A.no_ties h n)

omit [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
theorem shrinking (h : NullBisectors μ) : Cells.Shrinking (A.cells area h) :=
  Net.shrinking A.net area (A.no_ties h) A.spacing_lim

omit [μ.IsOpenPosMeasure] in
theorem profiles (h : NullBisectors μ) {a : X → ℝ} {aN : ℕ → X → ℝ}
    (hc : Continuous a) (ha : TendstoUniformly aN a atTop) :
    Converges μ (fun n x => aN n ((A.cells area h n).site x)) a :=
  Net.sample_limit A.net area (A.no_ties h) A.spacing_lim hc ha

theorem base_limit [μ.WeaklyRegular] (ha : ∀ S, 0 ≤ area S)
    (h : NullBisectors μ) {e : X → ℝ} (he : Integrable e μ) :
    Converges μ (fun n x => (A.cells area h n).avg e ((A.cells area h n).site x)) e :=
  Cells.avg_limit (A.cells area h) (A.valid area ha) (A.shrinking area h) he

end Atlas

namespace Physical

variable (P : Physical)

/-- One choice of simultaneous refinement. The individual graph theorems
allow the longitude and time counts to vary independently. -/
def count (n : ℕ) := n + 3
instance count_neZero (n : ℕ) : NeZero (count n) := ⟨by unfold count; omega⟩
instance double_neZero (n : ℕ) : NeZero (2 * count n) :=
  ⟨by unfold count; omega⟩

def rings (F : Factor P) (n : ℕ) :=
  P.ringModel F (count n) (count n) (2 * count n)

theorem sizes :
    Tendsto (fun n => Latitude.width P.R (count n)) atTop (𝓝 0) ∧
    Tendsto (fun n => Latitude.longitude (count n)) atTop (𝓝 0) ∧
    Tendsto (fun n => P.period / (2 * count n : ℕ)) atTop (𝓝 0) := by
  have ht : Tendsto count atTop atTop := tendsto_add_atTop_nat 3
  have hs : Tendsto (fun n => 2 * count n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * count n; unfold count; omega) tendsto_id
  exact ⟨(tendsto_const_div_atTop_nhds_zero_nat (Real.pi * P.R)).comp ht,
    (tendsto_const_div_atTop_nhds_zero_nat (2*Real.pi)).comp ht,
    (tendsto_const_div_atTop_nhds_zero_nat P.period).comp hs⟩

theorem V_uniform (F : Factor P) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ i, |(P.rings F n).V i - F.potential (P.instant i.1)| < η := by
  obtain ⟨N,hN⟩ := F.ring_uniform hη
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN _ (by unfold count; omega) (count n) (count n)

end Physical

end Ordered.Charts
