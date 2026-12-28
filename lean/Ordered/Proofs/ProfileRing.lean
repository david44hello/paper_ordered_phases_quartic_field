-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileLaw
public import Ordered.Proofs.Collars

/-!
# Cylinder and physical grid integrals on the same labels

Sections 18 to 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Profile

open Filter Topology MeasureTheory Set

open Ordered.Collars Ordered.Curvature Ordered.Pressure

/-- A finite ring grid in cylinder units, before the conformal change.
The line rows and finite-mesh quadratic parameter can vary by site. -/
structure Ring (R lam : ℝ) where
  n : ℕ
  G : Grid (Fin n)
  probability : IsProbabilityMeasure G.μ
  F : Fin n → LocalRows
  time : Fin n → ℝ
  d : Fin n → ℝ → ℝ
  ht : ∀ i, time i ∈ Icc 0 (period R)
  hR : 0 < R
  coupling : 0 < lam

variable {R lam w : ℝ}

def Valid (R : ℝ) (a : ℝ → ℝ) := ∀ t ∈ Icc 0 (period R), a t ∈ Icc (1:ℝ) 5

def test (U : Mask R w) (a : ℝ) (v : Bool) : ℝ → ℝ :=
  if v then U.patch a else profile R

theorem valid_test (U : Mask R w) {a : ℝ} (hR : 0 < R) (ha : a ∈ Icc (1:ℝ) 5)
    (v : Bool) : Valid R (test U a v) := by
  cases v
  · exact fun _ ht => profile_mem hR ht
  · exact fun _ ht => U.patch_mem hR ha ht

namespace Ring

variable (P : Ring R lam) (a : ℝ → ℝ)

def k (i : Fin P.n) := lam*a (P.time i)
def b (i : Fin P.n) := P.d i (a (P.time i))/2

def logIntegral :=
  Real.log (∫ x, Real.exp (-localAction P.G.w P.F (P.k a) (P.b a) x) ∂P.G.μ)

def vacuumSum := localVacuumSum P.G.w P.F (P.k a)

def total := P.G.localPressure (collect P.F) (P.k a) (P.b a)

theorem split : P.total a = P.logIntegral a + P.vacuumSum a := by
  simp only [total, logIntegral, vacuumSum, Grid.localPressure, Grid.localAction, collect,
    Scale.single,Scale.wick,vacuum,localAction,localInteractionDensity,wick2,wick4,
    localVacuumSum,localVacuumDensity,Bool.false_eq_true,ite_false,ite_true]

def Data (U : Mask R w) (x d c : ℝ) := P.G.Inputs (collect P.F)
    (P.k (fun _ => x)) (P.b (fun _ => x)) (P.k (U.patch x)) (P.b (U.patch x)) (area R) d c

/-- A change of metric with a free quadratic adjustment. The measure
identity only tests the noninteracting Gaussian change of variables. -/
structure Conformal where
  G : Grid (Fin P.n)
  probability : IsProbabilityMeasure G.μ
  f : Fin P.n → ℝ
  V : Fin P.n → ℝ
  norm : ℝ
  positive : ∀ i, 0 < f i
  volume : ∀ i, G.w i = P.G.w i * (f i)^3
  free : ∀ g : (Fin P.n → ℝ) → ℝ, Measurable g →
    (∫ y, g y ∂P.G.μ) = ∫ x, Real.exp (norm -
      ∑ i, P.G.w i * (((V i-1)/2) * f i^2 *
        wick2 (P.F i).γ (Real.sqrt (f i) * x i))) *
        g (fun i => Real.sqrt (f i) * x i) ∂G.μ

namespace Conformal

variable {P} (Q : P.Conformal)

def rows (i : Fin P.n) := physicalRows (P.F i) (Q.f i)
def coeff (a : ℝ → ℝ) (i : Fin P.n) := P.k a i / Q.f i
def quad (a : ℝ → ℝ) (i : Fin P.n) :=
  (Q.V i - 1 + P.d i (a (P.time i)) / (Q.f i)^2)/2

def physical {a : ℝ → ℝ} (ha : Valid R a) : Law where
  n := P.n
  G := Q.G
  probability := Q.probability
  rows := Q.rows
  k := Q.coeff a
  b := Q.quad a
  pos i := div_pos (mul_pos P.coupling (zero_lt_one.trans_le (ha _ (P.ht i)).1)) (Q.positive i)

theorem action (x : Fin P.n → ℝ) :
    localAction Q.G.w Q.rows (Q.coeff a) (Q.quad a) x =
      localAction P.G.w P.F (P.k a) (P.b a) (fun i => Real.sqrt (Q.f i) * x i) +
      ∑ i, P.G.w i * (((Q.V i-1)/2) * Q.f i^2 *
        wick2 (P.F i).γ (Real.sqrt (Q.f i)*x i)) := by
  unfold localAction
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Q.volume, mul_assoc, mul_comm (Q.f i ^ 3)]
  unfold rows coeff k quad b
  rw [localInteractionDensity_conformal_scaling _ _ _ _ _ _ _ (Q.positive i), mul_add]

theorem vacuum_eq : localVacuumSum Q.G.w Q.rows (Q.coeff a) = P.vacuumSum a := by
  unfold vacuumSum localVacuumSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Q.volume, mul_assoc, mul_comm (Q.f i ^ 3)]
  unfold rows coeff k
  rw [localVacuumDensity_measure_scaling _ _ _ _ (Q.positive i).ne']

end Conformal
end Ring

theorem Law.local_positive (D : Law) :
    0 < ∫ x, Real.exp (-localAction D.G.w D.rows D.k D.b x) ∂D.G.μ := by
  have he : (∫ x, Real.exp (-localAction D.G.w D.rows D.k D.b x) ∂D.G.μ) =
      Real.exp (-Scale.single D.G.w (D.G.offset (collect D.rows) D.k D.b)) * D.G.Z D.k D.res := by
    unfold Grid.Z Grid.weightFn
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have ha : localAction D.G.w D.rows D.k D.b x =
        D.G.localAction (collect D.rows) D.k D.b x := by
      simp only [localAction,localInteractionDensity,wick2,wick4,Grid.localAction,collect,
        Scale.single,Scale.wick,Bool.false_eq_true,ite_false,ite_true]
    dsimp only
    rw [ha, Grid.action_change, ← Real.exp_add]
    unfold res
    congr 1
    ring
  rw [he]
  exact mul_pos (Real.exp_pos _) D.positive

namespace Ring.Conformal

variable {P : Ring R lam} (Q : P.Conformal)

theorem total_eq {a : ℝ → ℝ} (ha : Valid R a) :
    P.total a = Q.norm + (Q.physical ha).localLog := by
  let f := fun x => Real.exp (-localAction P.G.w P.F (P.k a) (P.b a) x)
  let g := fun x => Real.exp (-localAction Q.G.w Q.rows (Q.coeff a) (Q.quad a) x)
  have hm : Measurable f := by
    unfold f localAction localInteractionDensity wick2 wick4
    fun_prop
  have he : (∫ x, f x ∂P.G.μ) = Real.exp Q.norm * ∫ x, g x ∂Q.G.μ := by
    rw [Q.free f hm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [g,f,← Real.exp_add]
    rw [Q.action]
    congr 1
    ring
  have hpos : 0 < ∫ x, g x ∂Q.G.μ := (Q.physical ha).local_positive
  rw [P.split, Law.local_eq]
  change Real.log (∫ x, f x ∂P.G.μ) + P.vacuumSum a =
    Q.norm + (Real.log (∫ x, g x ∂Q.G.μ) + localVacuumSum Q.G.w Q.rows (Q.coeff a))
  rw [he, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, Q.vacuum_eq,add_assoc]

end Ring.Conformal
/-- The analytic and geometric bounds in Comparison use a single
coefficient. Increasing it leaves every function in the scale path
unchanged. -/
def raisePath {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c C : ℝ} (P : ScalePath E c) (hle : c ≤ C) : ScalePath E C where
  X := P.X
  Y := P.Y
  p := P.p
  r := P.r
  e := P.e
  dp := P.dp
  dr := P.dr
  H := P.H
  J := P.J
  residual := P.residual
  nonneg := P.nonneg.trans hle
  row t ht := (P.row t ht).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (zero_le_one.trans ht) _))
  first t ht := (P.first t ht).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (zero_le_one.trans ht) _))
  firstDot t ht := (P.firstDot t ht).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (zero_le_one.trans ht) _))
  second t ht := (P.second t ht).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (zero_le_one.trans ht) _))
  secondDot t ht := (P.secondDot t ht).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (zero_le_one.trans ht) _))
  continuous := P.continuous
  integrable := P.integrable
  conditional := P.conditional
  hessians t ht := (P.hessians t ht).trans (add_le_add
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (zero_le_one.trans ht) _))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (zero_le_one.trans ht) _))
      (norm_nonneg _)))
  sameNoise := P.sameNoise
  mixed := P.mixed
  segment := P.segment
  gradient t ht u hu := by
    obtain ⟨v,hv,he⟩ := P.gradient t ht u hu
    exact ⟨v,hv,he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (zero_le_one.trans ht) _))
      (norm_nonneg _))⟩

theorem raise_path {ι : Type} [Fintype ι] {G : Grid ι} {k l b : ι → ℝ}
    {A c C : ℝ} (P : G.Path k l b A c) (ha : 0 ≤ A) (hle : c ≤ C) :
    G.Path k l b A C := by
  obtain ⟨ht,M,hm,hs,hf⟩ := P
  refine ⟨ht,M,hm,hs.trans (mul_le_mul_of_nonneg_right hle ha),fun u hu => ?_⟩
  obtain ⟨E,e₁,e₂,B,h⟩ := hf u hu
  exact ⟨E,e₁,e₂,raisePath B hle,h.drift_int,h.gaussian_int,h.formulas⟩

namespace Ring

variable {P : Ring R lam} {U : Mask R w} {x d c C : ℝ}

/-- A ring count can have its own heat and scale bounds, as long as
the latter are majorized by the common coefficient C. -/
def sample (I : P.Data U x d c) (hle : 32*c ≤ C) : Sample R C := by
  let := I.probability
  exact ⟨P.n,P.G,collect P.F,P.k (fun _ => x),P.b (fun _ => x),P.k (U.patch x),P.b (U.patch x),
    P.k (profile R),P.b (profile R),I.windows.heat I.images (I.dominates.trans hle),
    P.G.spins_of_pair _ _ I.positive_k I.second_moment (fun i => (I.spin_k i).trans hle),
    P.G.spins_of_pair _ _ I.positive_k I.second_moment (fun i => (I.spin_l i).trans hle),
    P.G.partition_pos _ _ I.positive_l, raise_path I.scale (area_nonneg R) hle⟩

theorem sample_frozen (I : P.Data U x d c) (hle : 32*c ≤ C) :
    (sample I hle).frozen = P.total (fun _ => x) := rfl

theorem sample_masked (I : P.Data U x d c) (hle : 32*c ≤ C) :
    (sample I hle).masked = P.total (U.patch x) := rfl

theorem sample_physical (I : P.Data U x d c) (hle : 32*c ≤ C) :
    (sample I hle).physical = P.total (profile R) := rfl

end Ring

end Ordered.Profile
