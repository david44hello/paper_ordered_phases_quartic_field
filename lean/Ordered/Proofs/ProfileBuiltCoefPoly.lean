-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltCoefPath
public import Ordered.Proofs.ScaleHermiteSecond
public import Ordered.Proofs.ScaleWickThree

/-! The first three exponential coefficients in the test algebra, their derivatives in the coupling, the terminal values and the initial values. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Ordered.Profile.Built.Coef
open ScaleEvolution Collars

variable {k : ℕ} (G : Collars.Grid (Fin k)) (K l β : Fin k → ℝ)

/-- The quartic action as a polynomial of the coupling parameter and the field. -/
def actU (z : Joint k) : ℝ :=
  (G.graph (Collars.Grid.interpolate K l z.1) β).U (fun i (y : Fin k → ℝ) => y i) z.2

def actW (z : Joint k) : ℝ :=
  (G.graph (Collars.Grid.interpolate K l z.1) β).W (fun i (y : Fin k → ℝ) => y i) z.2

theorem coupling_test (i : Fin k) :
    Test (fun z : Joint k => Collars.Grid.interpolate K l z.1 i) := by
  have h := Test.linear (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ))
  have he : (fun z : Joint k => Collars.Grid.interpolate K l z.1 i) =
      fun z => l i + (K i - l i) * z.1 := by
    funext z
    unfold Collars.Grid.interpolate
    ring
  rw [he]
  exact (Test.const _).add ((Test.const _).mul h)

theorem site_test (i : Fin k) : Test (fun z : Joint k => z.2 i) :=
  Test.linear ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).comp
    (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)))

theorem wick_test (c : ℝ) (i : Fin k) (d : Bool) :
    Test (fun z : Joint k => Scale.wick c (z.2 i) d) := by
  have h := site_test i
  cases d
  · simp only [Scale.wick,Bool.false_eq_true,ite_false]
    exact (h.pow 2).sub (Test.const _)
  · simp only [Scale.wick,ite_true]
    exact ((h.pow 4).sub ((Test.const _).mul (h.pow 2))).add (Test.const _)

theorem actU_test : Test (actU G K l β) := by
  unfold actU Scale.Graph.U Scale.single Scale.Graph.site
  exact Test.sum fun i => (Test.const _).mul
    (((coupling_test K l i).mul (wick_test _ i true)).add
      ((Test.const _).mul (wick_test _ i false)))

theorem actW_test : Test (actW G K l β) := by
  change Test (fun z : Joint k => ∑ i, ∑ j, (G.w i * G.w j) *
    (48 * Collars.Grid.interpolate K l z.1 i * Collars.Grid.interpolate K l z.1 j * G.C i j^3 *
      Scale.wick (G.C i i) (z.2 i) false))
  exact Test.sum fun i => Test.sum fun j => (Test.const _).mul
    (((((Test.const _).mul (coupling_test K l i)).mul (coupling_test K l j)).mul
      (Test.const _)).mul (wick_test _ i false))

def exp₁ (z : Joint k) : ℝ := (-1:ℝ) * actU G K l β z
def exp₂ (z : Joint k) : ℝ :=
  (1/2:ℝ) * (actU G K l β z * actU G K l β z) + (-1:ℝ) * actW G K l β z
def exp₃ (z : Joint k) : ℝ := actU G K l β z * actW G K l β z +
  (-1/6:ℝ) * (actU G K l β z * (actU G K l β z * actU G K l β z))

theorem exp₁_test : Test (exp₁ G K l β) := (Test.const _).mul (actU_test G K l β)
theorem exp₂_test : Test (exp₂ G K l β) :=
  ((Test.const _).mul ((actU_test G K l β).mul (actU_test G K l β))).add
    ((Test.const _).mul (actW_test G K l β))
theorem exp₃_test : Test (exp₃ G K l β) :=
  ((actU_test G K l β).mul (actW_test G K l β)).add ((Test.const _).mul
    ((actU_test G K l β).mul ((actU_test G K l β).mul (actU_test G K l β))))

variable (M : Modes (Fin k → ℝ) (Fin k))

/-- The Gaussian average with the remaining covariance. -/
def smooth (F : Joint k → ℝ) (hF : Test F) : Alg (Joint k) (Fin k) :=
  average (lifted M) (white_standard (Fin k)) F hF

/-- Differentiation in the coupling parameter. -/
def dot : Alg (Joint k) (Fin k) →ₗ[ℝ] Alg (Joint k) (Fin k) :=
  along (((1:ℝ),(0 : Fin k → ℝ)),(0 : Fin k → ℝ))

def ca := smooth M (exp₁ G K l β) (exp₁_test G K l β)
def cb := smooth M (exp₂ G K l β) (exp₂_test G K l β)
def cc := smooth M (exp₃ G K l β) (exp₃_test G K l β)

theorem smooth_drive (F : Joint k → ℝ) (hF : Test F) : drive (lifted M) (smooth M F hF) = 0 :=
  average_drive _ _ F hF

theorem smooth_dot (F : Joint k → ℝ) (hF : Test F) :
    dot (smooth M F hF) = smooth M (D ((1:ℝ),(0 : Fin k → ℝ)) F) (hF.dir _) :=
  average_along _ _ F hF _

theorem smooth_dot_drive (F : Joint k → ℝ) (hF : Test F) :
    drive (lifted M) (dot (smooth M F hF)) = 0 := by
  rw [smooth_dot,smooth_drive]

theorem smooth_terminal (F : Joint k → ℝ) (hF : Test F) :
    terminal (smooth M F hF) = lift F hF := average_terminal _ _ F hF

theorem smooth_dot_terminal (F : Joint k → ℝ) (hF : Test F) :
    terminal (dot (smooth M F hF)) = lift (D ((1:ℝ),(0 : Fin k → ℝ)) F) (hF.dir _) := by
  rw [smooth_dot,smooth_terminal]

def tU : Alg (Joint k) (Fin k) := lift (actU G K l β) (actU_test G K l β)
def tW : Alg (Joint k) (Fin k) := lift (actW G K l β) (actW_test G K l β)
def tdU : Alg (Joint k) (Fin k) :=
  lift (D ((1:ℝ),(0 : Fin k → ℝ)) (actU G K l β)) ((actU_test G K l β).dir _)
def tdW : Alg (Joint k) (Fin k) :=
  lift (D ((1:ℝ),(0 : Fin k → ℝ)) (actW G K l β)) ((actW_test G K l β).dir _)

theorem end_a : terminal (ca G K l β M) = -tU G K l β := by
  unfold ca
  rw [smooth_terminal]
  exact Subtype.ext (funext fun z => neg_one_mul _)

theorem end_b : terminal (cb G K l β M) =
    ((1:ℝ)/2) • (tU G K l β * tU G K l β) - tW G K l β := by
  unfold cb
  rw [smooth_terminal]
  refine Subtype.ext (funext fun z => ?_)
  change (1/2:ℝ) * (actU G K l β z.1 * actU G K l β z.1) + (-1:ℝ) * actW G K l β z.1 =
    (1/2:ℝ) * (actU G K l β z.1 * actU G K l β z.1) - actW G K l β z.1
  ring

theorem end_da : terminal (dot (ca G K l β M)) = -tdU G K l β := by
  unfold ca
  rw [smooth_dot_terminal]
  refine Subtype.ext (funext fun z => ?_)
  change D _ (fun z => (-1:ℝ) * actU G K l β z) z.1 = -D _ (actU G K l β) z.1
  rw [D_smul (actU_test G K l β)]
  ring

theorem end_db : terminal (dot (cb G K l β M)) =
    tU G K l β * tdU G K l β - tdW G K l β := by
  unfold cb
  rw [smooth_dot_terminal]
  have hu := actU_test G K l β
  have hw := actW_test G K l β
  refine Subtype.ext (funext fun z => ?_)
  change D _ (fun z => (1/2:ℝ) * (actU G K l β z * actU G K l β z) +
      (-1:ℝ) * actW G K l β z) z.1 =
    actU G K l β z.1 * D _ (actU G K l β) z.1 - D _ (actW G K l β) z.1
  rw [((Test.const _).mul (hu.mul hu)).D_add ((Test.const _).mul hw)]
  dsimp only
  rw [D_smul (hu.mul hu),D_smul hw,hu.D_mul hu]
  ring

theorem end_dc : terminal (dot (cc G K l β M)) =
    tdU G K l β * tW G K l β + tU G K l β * tdW G K l β -
      ((1:ℝ)/2) • (tdU G K l β * (tU G K l β * tU G K l β)) := by
  unfold cc
  rw [smooth_dot_terminal]
  have hu := actU_test G K l β
  have hw := actW_test G K l β
  refine Subtype.ext (funext fun z => ?_)
  change D _ (fun z => actU G K l β z * actW G K l β z +
      (-1/6:ℝ) * (actU G K l β z * (actU G K l β z * actU G K l β z))) z.1 =
    D _ (actU G K l β) z.1 * actW G K l β z.1 + actU G K l β z.1 * D _ (actW G K l β) z.1 -
      (1/2:ℝ) * (D _ (actU G K l β) z.1 * (actU G K l β z.1 * actU G K l β z.1))
  rw [(hu.mul hw).D_add ((Test.const _).mul (hu.mul (hu.mul hu)))]
  dsimp only
  rw [D_smul (hu.mul (hu.mul hu)),hu.D_mul hw,hu.D_mul (hu.mul hu),hu.D_mul hu]
  ring

/-- Partial derivative of a test in the coupling parameter. -/
theorem dot_deriv (f : Alg (Joint k) (Fin k)) (x σ : Fin k → ℝ) (u : ℝ) :
    HasDerivAt (fun v => f.1 ((v,x),σ)) ((dot f).1 ((u,x),σ)) u :=
  ((Test.diff f.2 ((u,x),σ)).hasFDerivAt.comp_hasDerivAt u
    (((hasDerivAt_id' u).prodMk (hasDerivAt_const u x)).prodMk (hasDerivAt_const u σ)))

/-- Derivative of a test along a line of fields. -/
theorem line_deriv (f : Alg (Joint k) (Fin k)) (x h σ : Fin k → ℝ) (u : ℝ) :
    HasDerivAt (fun s => f.1 ((u,Collars.Polynomial.line x h s),σ))
      (D (((0:ℝ),h),(0 : Fin k → ℝ)) f.1 ((u,x),σ)) 0 := by
  have hl : HasDerivAt (fun s => Collars.Polynomial.line x h s) h 0 :=
    hasDerivAt_pi.mpr fun i => Collars.Polynomial.line_deriv x h 0 i
  have h₀ : Collars.Polynomial.line x h 0 = x := by
    funext i
    simp [Collars.Polynomial.line]
  have hd := ((hasDerivAt_const (0:ℝ) u).prodMk hl).prodMk (hasDerivAt_const (0:ℝ) σ)
  have hf := (Test.diff f.2 ((u,Collars.Polynomial.line x h 0),σ)).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [h₀] at hf
  exact hf

theorem avg_fix (F : Joint k → ℝ) (μ : Measure (Fin k → ℝ)) (u : ℝ) (x σ : Fin k → ℝ) :
    avg (lifted M).b μ F ((u,x),σ) = avg M.b μ (fun x => F (u,x)) (x,σ) := by
  unfold avg Split.mean
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have he : ScaleEvolution.shift (lifted M).b ((u,x),σ) y = (u,ScaleEvolution.shift M.b (x,σ) y) := by
    ext
    · simp [ScaleEvolution.shift,lifted,Prod.fst_sum]
    · simp [ScaleEvolution.shift,lifted,Prod.snd_sum]
  dsimp only
  rw [he]

variable {G K l β M}

section Start
variable (hw : Scale.WickRule G.μ G.C (fun i x => x i)) (hC : M.kernel 0 = G.C)
include hw hC

theorem start_eq [IsProbabilityMeasure G.μ] (u : ℝ) :
    (ca G K l β M).1 ((u,0),M.amp 0) = G.coeff₁ K l β u ∧
    (cb G K l β M).1 ((u,0),M.amp 0) = G.coeff₂ K l β u ∧
    (cc G K l β M).1 ((u,0),M.amp 0) = G.coeff₃ K l β u := by
  let g := G.graph (Collars.Grid.interpolate K l u) β
  have hn : Scale.WickRule (white (Fin k)) g.K (Site.noise M 0) := by
    have h := Site.wick_three M (white_standard (Fin k)) le_rfl
    rw [hC] at h
    exact h
  have hs (F : Joint k → ℝ) : avg (lifted M).b (white (Fin k)) F ((u,0),M.amp 0) =
      ∫ y, F (u,fun i => Site.noise M 0 i y) ∂white (Fin k) := by
    rw [avg_fix]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have he : ScaleEvolution.shift M.b ((0 : Fin k → ℝ),M.amp 0) y = fun i => Site.noise M 0 i y := by
      funext i
      exact Site.shift_read M 0 y i
    dsimp only
    rw [he]
  refine ⟨(hs _).trans ?_,(hs _).trans ?_,(hs _).trans ?_⟩
  · unfold Collars.Grid.coeff₁
    rw [integral_neg,(Scale.Graph.mean_U hw).2,← (Scale.Graph.mean_U hn).2,← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun y => neg_one_mul _)
  · unfold Collars.Grid.coeff₂
    rw [(Scale.Graph.exp_second hw).2,← (Scale.Graph.exp_second hn).2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (1/2:ℝ) * (g.U (Site.noise M 0) y * g.U (Site.noise M 0) y) +
      (-1:ℝ) * g.W (Site.noise M 0) y = g.U (Site.noise M 0) y^2/2 - g.W (Site.noise M 0) y
    ring
  · unfold Collars.Grid.coeff₃
    rw [(Scale.Graph.exp_third hw).2,← (Scale.Graph.exp_third hn).2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change g.U (Site.noise M 0) y * g.W (Site.noise M 0) y + (-1/6:ℝ) *
      (g.U (Site.noise M 0) y * (g.U (Site.noise M 0) y * g.U (Site.noise M 0) y)) =
      g.U (Site.noise M 0) y * g.W (Site.noise M 0) y - g.U (Site.noise M 0) y^3/6
    ring

theorem start_deriv [IsProbabilityMeasure G.μ] (u : ℝ) :
    HasDerivAt (G.coeff₁ K l β) ((dot (ca G K l β M)).1 ((u,0),M.amp 0)) u ∧
    HasDerivAt (G.coeff₂ K l β) ((dot (cb G K l β M)).1 ((u,0),M.amp 0)) u ∧
    HasDerivAt (G.coeff₃ K l β) ((dot (cc G K l β M)).1 ((u,0),M.amp 0)) u := by
  have h₁ : G.coeff₁ K l β = fun v => (ca G K l β M).1 ((v,0),M.amp 0) :=
    funext fun v => (start_eq hw hC v).1.symm
  have h₂ : G.coeff₂ K l β = fun v => (cb G K l β M).1 ((v,0),M.amp 0) :=
    funext fun v => (start_eq hw hC v).2.1.symm
  have h₃ : G.coeff₃ K l β = fun v => (cc G K l β M).1 ((v,0),M.amp 0) :=
    funext fun v => (start_eq hw hC v).2.2.symm
  rw [h₁,h₂,h₃]
  exact ⟨dot_deriv _ _ _ _,dot_deriv _ _ _ _,dot_deriv _ _ _ _⟩

end Start
end Ordered.Profile.Built.Coef
end
