-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsReflect
public import Ordered.Proofs.CollarsSize
public import Ordered.Proofs.CollarsDrift
public import Ordered.Proofs.CollarsSpin
public import Ordered.Proofs.CollarsCost
public import Ordered.Proofs.CollarsGlue
public import Ordered.Proofs.CollarsChart
public import Ordered.Proofs.CollarsDilation
public import Ordered.Proofs.CollarsTilt
public import Ordered.Proofs.CollarsSlices
public import Ordered.Proofs.CollarsWeight
public import Ordered.Proofs.CollarsLimit
public import Ordered.Proofs.CollarsEvolution
public import Ordered.Proofs.CollarsBackward
public import Ordered.Proofs.CollarsGradient

/-!
# Collar comparison for the reflected profile

Sections 20, 21 and 23 of the paper.

## How the results fit together

* `Grid.collar` compares two local prescriptions on one finite graph.
  `Grid.Inputs.estimate` gives the same conclusion from the lower inputs
  below. `Sample.of_inputs` feeds this construction into a ring diagonal.
* `Lattices.flat` supplies the flat pressure from scaled finite graphs and
  rectangular transfer spectra. `site_reflection` applies on every even
  cubic torus. `reverse_flat` handles the two charts including the cuts.
* `geometric` supplies the convergent-test premise of `Pressure.pr_change`.
  `pr_change` averages the line rows and the extensive bulk term.
  `eventually_pr_change` quantifies one coefficient for all large radii.
  `mass_lower` adds the thermal bound at fixed radius.

## Open physical inputs

* For §20, instantiate the compact Gaussian with its Wick diagram rule.
  Supply the free heat windows and the estimates of `Grid.Windows.Inputs`
  on each window, the strip and image bounds and the two centered spin
  diagonal bounds in `Grid.Inputs`. The volume factor in the window
  estimates is spatial area. No bound on total spacetime volume is used.
* Construct the same-noise paths and conditional gradient identities
  of `Backward`, including the five norm bounds in `Hessians`, the row and
  polynomial estimates and the segment gradient estimate. The concrete
  field and coefficient derivatives are in `Polynomial`. Supply the test
  algebra, Gaussian and interacting propagation and the identifications
  in `Grid.Coefficients`. Time in these interfaces is 1 + the scale.
* For §21, `Lattices` needs the Gaussian dilation identity, free row and
  fixed-volume limits in `Approximation`, parameter continuity, continuous
  combined row limits and rectangular transfer spectra with a short
  thermal estimate. `Bond.Split.of_partition` needs the three exact
  half-spin integral identities. `Cut.of_wick` uses the free diagonal,
  pair, Wick eighth moment and site count. `Gluing` needs the conditional
  independence identity and the pinned marginal bounds of [G] Prop. 2.2
  with a combined area cost. The pin law itself can be correlated.
* For §23, supply the converging-test diagonals of `Comparisons`.
  This includes approximation of both ring integrals with a common free
  normalization, fixed-volume transport of the masked test, §19 curvature,
  integrability and flat comparison data. `fixed_uniform` and
  `Sampling.riemann` reduce the mesh limits to sequential convergence,
  equal cell volumes, a.e. profile convergence and the chart Jacobian.
  No construction of the physical graph families is asserted here.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

open Ordered.Pressure

/-- Three local log integrals on a common finite grid. The constant and
masked profiles are compared by the collar estimate. The physical
profile is used only in the fixed-volume transport step. -/
structure Sample (R c : ℝ) where
  n : ℕ
  G : Grid (Fin n)
  K : Rows (Fin n)
  k : Fin n → ℝ
  b : Fin n → ℝ
  l : Fin n → ℝ
  d : Fin n → ℝ
  k₀ : Fin n → ℝ
  b₀ : Fin n → ℝ
  heat : G.Heat K k b l d (area R) c
  spins : G.Spins k (G.residual K k b) c
  shifted : G.Spins k (G.residual K l d) c
  positive : 0 < G.Z l (G.residual K l d)
  path : G.Path k l (G.residual K l d) (area R) c

namespace Sample

variable {R c : ℝ} (P : Sample R c)

def frozen := P.G.localPressure P.K P.k P.b
def masked := P.G.localPressure P.K P.l P.d
def physical := P.G.localPressure P.K P.k₀ P.b₀

theorem cost : P.frozen - P.masked ≤ Grid.cost c * area R :=
  (abs_le.mp (Grid.collar P.heat P.spins P.shifted P.positive P.path)).2

end Sample

/-- A diagonal of auxiliary grids for one converging sequence of
constant tests. The time/longitude approximations share a free
normalization. The transport error and Riemann error are taken only
at the fixed radius R. The constants V,M in the cut may depend on R. -/
structure Comparison (R w c : ℝ) (Φ : Flat) (D : ℕ → Traces)
    (row : ℕ → ℝ → ℝ) (a : ℕ → ℝ) (x : ℝ) where
  U : Mask R w
  S : ℝ → ℝ → ℝ
  curvature : Curvature Φ R c S
  integrable : IntegrableOn (U.curved S x) (Ioc 0 (period R))
  sample : ℕ → Sample R c
  free : ℕ → ℝ
  frozen : Tendsto (fun i => (D i).logT (a i) + period R * row i (a i) -
    (free i + (sample i).frozen)) atTop (𝓝 0)
  loop : Tendsto (fun i => Real.log (D i).loop +
    (∫ t in Ioc 0 (period R), row i (profile R t)) -
    (free i + (sample i).physical)) atTop (𝓝 0)
  chart : ℕ → ℝ
  transport : Tendsto (fun i => (sample i).masked - (sample i).physical - chart i)
    atTop (𝓝 (∫ t in Ioc 0 (period R), U.curved S x t))
  H : ℝ
  side : 2 ≤ H
  comparable : H ≤ c*R
  W : ℕ → Mesh H
  mesh : Tendsto (fun i => (W i).step) atTop (𝓝 0)
  homogeneous : TendstoUniformlyOn (fun i => (W i).pressure) (Φ.P H) atTop ratios
  riemann : Tendsto (fun i => (W i).bulkSum Φ) atTop
    (𝓝 (∫ t in Ioc 0 (period R), U.physical Φ x t))
  V : ℝ
  M : ℝ
  moment : 0 ≤ M
  buffers : ∀ᶠ i in atTop, (W i).Buffers V M (c*R^2) (chart i)

/-- The five costs are the grid collar, the two buffers together, finite
size, curvature and removal of the mask. -/
def comparisonCost (Φ : Flat) (w c B : ℝ) :=
  4*Real.pi * Grid.cost c + c + 2*Φ.C*c^2 + curvatureCost c + 8*Real.pi*B*(4*w)

def bulk (Φ : Flat) (R a : ℝ) := area R * Φ.bulk a

theorem continuous_bulk (Φ : Flat) (R : ℝ) : ContinuousOn (bulk Φ R) (Icc 1 5) :=
  continuousOn_const.mul (Φ.cont.mono fun _ => in_ratios)

variable {R w c B x : ℝ} {Φ : Flat} {D : ℕ → Traces} {row : ℕ → ℝ → ℝ} {a : ℕ → ℝ}

/-- The fixed-radius estimate before the last average. -/
theorem geometric (hR : 1 ≤ R) (hc : 0 ≤ c)
    (hb : ∀ a ∈ Icc (1 : ℝ) 5, |Φ.bulk a| ≤ B)
    (ha : ∀ i, a i ∈ Icc (1 : ℝ) 5) (hx : x ∈ Icc (1 : ℝ) 5)
    (ha' : Tendsto a atTop (𝓝 x)) (P : Comparison R w c Φ D row a x) :
    UpperLimit (fun i => Pressure.error R (D i) (row i) (bulk Φ R) (a i))
      (comparisonCost Φ w c B * R^2) := by
  have hr := zero_lt_one.trans_le hR
  have hcmp := reverse_flat Φ P.side P.moment P.W P.chart P.mesh P.homogeneous P.riemann P.buffers
  have hl := (contrast_cont R (continuous_bulk Φ R) x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ha', Eventually.of_forall ha⟩)
  have hcurv := (abs_le.mp (P.U.curvature Φ hr hx P.curvature P.integrable)).2
  have hrepl := (abs_le.mp (P.U.replace Φ hr hx hb)).2
  have hsize : 2*Φ.C*P.H^2 ≤ 2*Φ.C*c^2*R^2 := by
    rw [mul_assoc (2*Φ.C), ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [P.side]) P.comparable 2) (mul_nonneg (by norm_num) Φ.nonneg)
  have he : curvatureCost c * R ≤ curvatureCost c * R^2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ)<5)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by unfold curvatureCost; positivity)
  intro δ hδ
  have hd : 0 < δ/5 := by positivity
  filter_upwards [hcmp _ hd,
    P.frozen.eventually (gt_mem_nhds hd), P.loop.eventually (lt_mem_nhds (neg_lt_zero.mpr hd)),
    P.transport.eventually (gt_mem_nhds (lt_add_of_pos_right _ hd)),
    hl.eventually (lt_mem_nhds (sub_lt_self _ hd))] with i hi hf hp ht hu
  change contrast R (bulk Φ R) x - δ/5 < contrast R (bulk Φ R) (a i) at hu
  have hcollar := (P.sample i).cost
  unfold Pressure.error
  rw [show contrast R (row i) (a i) = period R * row i (a i) -
      (∫ t in 0..period R, row i (profile R t)) from rfl,
    intervalIntegral.integral_of_le (period_pos hr).le]
  unfold bulk at hu ⊢
  unfold comparisonCost
  unfold area at hcollar hrepl hu ⊢
  linarith only [hi,hf,hp,ht,hu,hcollar,hsize,he,hcurv,hrepl]

/-- All diagonal approximations are only needed along convergent parameter
sequences. Width and cost coefficients are uniform in those sequences. -/
def Comparisons (R w c : ℝ) (Φ : Flat) (D : ℕ → Traces) (row : ℕ → ℝ → ℝ) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a : ℕ → ℝ, (∀ i, a i ∈ Icc (1 : ℝ) 5) →
    ∀ x ∈ Icc (1 : ℝ) 5, Tendsto a atTop (𝓝 x) →
      Nonempty (Comparison R w c Φ (D ∘ φ) (row ∘ φ) a x)

/-- (pr:change), in the precise eventual form used by Pressure.pr_paired. -/
theorem pr_change (hR : 1 ≤ R) (hc : 0 ≤ c)
    (hb : ∀ a ∈ Icc (1 : ℝ) 5, |Φ.bulk a| ≤ B)
    (hr : ∀ n, ContinuousOn (row n) (Icc 1 5)) (P : Comparisons R w c Φ D row) :
    UpperLimit (fun i => (D i).change R) (comparisonCost Φ w c B * R^2) := by
  apply Pressure.pr_change (zero_lt_one.trans_le hR) D hr (continuous_bulk Φ R)
  intro φ hφ a ha x hx ha'
  obtain ⟨Q⟩ := P φ hφ a ha x hx ha'
  exact geometric hR hc hb ha hx ha' Q

/-- Stationary line counterterms integrated over the spatial slice. -/
def line (lam h tri a : ℝ) := vacuum (lam*a) h tri

theorem line_cont (lam h tri : ℝ) : ContinuousOn (line lam h tri) (Icc 1 5) := by
  unfold line vacuum
  fun_prop

/-- One C works for all large R. Here h and tri are the spatially
integrated fourth and triangle line rows. They can diverge with n. -/
theorem eventually_pr_change (Φ : Flat) (D : ℝ → ℕ → Traces)
    (h tri : ℝ → ℕ → ℝ) (lam w c : ℝ) (hc : 0 ≤ c)
    (P : ∀ᶠ R in atTop, Comparisons R w c Φ (D R)
      (fun i => line lam (h R i) (tri R i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
      UpperLimit (fun i => (D R i).change R) (C * R^2) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Φ.cont.mono (show Icc (1:ℝ) 5 ⊆ ratios from fun _ => in_ratios))
  have hb (a : ℝ) (ha : a ∈ Icc (1 : ℝ) 5) : |Φ.bulk a| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB a ha
  refine ⟨max 0 (comparisonCost Φ w c B),le_max_left _ _,?_⟩
  filter_upwards [P,eventually_ge_atTop (1:ℝ)] with R hP hR
  intro ε hε
  have hn := pr_change hR hc hb (fun i => line_cont lam (h R i) (tri R i)) hP ε hε
  exact hn.mono fun i hi => hi.trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg R)) _)

/-- The loss is charged once around the loop, with the same ring-count
threshold for every subsequent choice of cuts. -/
theorem mass_lower (hR : 1 ≤ R) (hc : 0 ≤ c)
    (hb : ∀ a ∈ Icc (1 : ℝ) 5, |Φ.bulk a| ≤ B)
    (hr : ∀ n, ContinuousOn (row n) (Icc 1 5)) (P : Comparisons R w c Φ D row)
    {A δ : ℝ} (ht : ∀ᶠ i in atTop, (D i).ThermalBound (A * R^2)) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, Real.exp (-((A + comparisonCost Φ w c B + δ)*R^2)) ≤ (D i).mass R :=
  Pressure.eventually_mass_lower (zero_lt_one.trans_le hR) D ht (pr_change hR hc hb hr P) hδ

namespace Grid

open Ordered.Scale

variable {ι : Type} [Fintype ι] (G : Grid ι) (K : Rows ι) (k b l e : ι → ℝ)

/-- Lower-level inputs to the area bound. The constants d, c
control the heat estimates and the path estimates respectively. The
free law needs Wick moments only to degree twelve. Only the diagonal of
the interacting pair is used in changing the residual. -/
structure Inputs (A d c : ℝ) where
  probability : IsProbabilityMeasure G.μ
  wick : WickRule G.μ G.C (fun i x => x i)
  windows : G.Windows d
  images : windows.Inputs K k b l e A
  dominates : 32000*d^7 ≤ 32*c
  positive_k : ∀ i, 0 < k i
  positive_l : ∀ i, 0 < l i
  spin_k : ∀ i, |G.spin k (G.residual K k b) i - G.C i i| ≤ 32*c
  spin_l : ∀ i, |G.spin k (G.residual K l e) i - G.C i i| ≤ 32*c
  M : ℝ
  mass : 0 ≤ M
  localized : M ≤ 32*c*A
  equations : ∀ u ∈ Ioo (0:ℝ) 1, ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (B : Backward E c)
    (F : Type) (_ : CommRing F) (_ : Algebra ℝ F),
    Nonempty (G.Coefficients k l (G.residual K l e) B.path F M u)

namespace Inputs

variable {G K k b l e} {A d c : ℝ} (P : G.Inputs K k b l e A d c)

include P in
theorem second_moment (i : ι) : Integrable (fun x => x i ^ 2) G.μ := by
  let := P.probability
  have h := (P.wick.one i false).1.add (integrable_const (G.C i i))
  simpa only [Pi.add_def,Scale.wick,Bool.false_eq_true,ite_false,sub_add_cancel] using h

include P in
theorem scale : G.Path k l (G.residual K l e) A (32*c) := by
  let := P.probability
  refine G.path_of_evolution k l _ P.positive_k P.positive_l P.mass P.localized ?_
  intro u hu
  obtain ⟨E,e₁,e₂,B,F,f₁,f₂,⟨Q⟩⟩ := P.equations u hu
  exact ⟨E,e₁,e₂,B.path,Q.evolution P.wick⟩

include P in
theorem estimate : |G.localPressure K k b - G.localPressure K l e| ≤ cost (32*c)*A := by
  let := P.probability
  exact collar (P.windows.heat P.images P.dominates)
    (G.spins_of_pair k _ P.positive_k P.second_moment P.spin_k)
    (G.spins_of_pair k _ P.positive_k P.second_moment P.spin_l)
    (G.partition_pos l _ P.positive_l) P.scale

end Inputs
end Grid

/-- Constructor for each term of the comparison diagonal, given the
physical profile coefficients k₀,b₀ on that grid. -/
def Sample.of_inputs {n : ℕ} {G : Grid (Fin n)} {K : Rows (Fin n)}
    {k b l e : Fin n → ℝ} {R d c : ℝ} (P : G.Inputs K k b l e (area R) d c)
    (k₀ b₀ : Fin n → ℝ) : Sample R (32*c) := by
  let := P.probability
  exact ⟨n,G,K,k,b,l,e,k₀,b₀,P.windows.heat P.images P.dominates,
    G.spins_of_pair k _ P.positive_k P.second_moment P.spin_k,
    G.spins_of_pair k _ P.positive_k P.second_moment P.spin_l,
    G.partition_pos l _ P.positive_l,P.scale⟩


end Ordered.Collars
