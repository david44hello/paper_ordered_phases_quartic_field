-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolution
public import Ordered.Proofs.ScaleEvolutionGenerator

/-! The test algebra: polynomials in the field and in the amplitudes of the modes. The time derivative of an amplitude is a polynomial of the amplitude, so that the generator maps the algebra to itself. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Ordered.Profile.Built.Coef
open ScaleEvolution

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] {I : Type} [Fintype I]

theorem test_comp {f : E → ℝ} (hf : Test f) (A : E' →L[ℝ] E) : Test (fun x => f (A x)) := by
  induction hf with
  | const c => exact Test.const c
  | linear l => exact Test.linear (l.comp A)
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

theorem D_comp {f : E → ℝ} (hf : Test f) (A : E' →L[ℝ] E) (v : E') (x : E') :
    D v (fun y => f (A y)) x = D (A v) f (A x) := by
  have h := ((hf.diff (A x)).hasFDerivAt.comp x A.hasFDerivAt).fderiv
  exact congrArg (fun l : E' →L[ℝ] ℝ => l v) h

theorem D_comm {f : E → ℝ} (hf : Test f) (v w : E) : D v (D w f) = D w (D v f) := by
  induction hf with
  | const c => simp [Test.D_const]
  | linear l =>
    have h (v : E) : D v (fun x => l x) = fun _ => l v := by funext x; simp [D]
    simp only [h,Test.D_const]
  | add h k ih ik =>
    simp only [h.D_add k,(h.dir _).D_add (k.dir _),ih,ik]
  | mul h k ih ik =>
    simp only [h.D_mul k,(h.mul (k.dir _)).D_add (k.mul (h.dir _)),h.D_mul (k.dir _),
      k.D_mul (h.dir _),ih,ik]
    funext x
    ring

theorem D_smul {f : E → ℝ} (hf : Test f) (c : ℝ) (v : E) (x : E) :
    D v (fun y => c * f y) x = c * D v f x := by
  rw [(Test.const c).D_mul hf,Test.D_const]
  simp

/-- Polynomials in the field and the amplitudes. -/
def tests (E I : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] :
    Subalgebra ℝ (Params E I → ℝ) where
  carrier := {f | Test f}
  mul_mem' h k := h.mul k
  add_mem' h k := h.add k
  algebraMap_mem' c := Test.const c

abbrev Alg (E I : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] := tests E I

/-- Differentiation in a fixed direction. -/
def along (v : Params E I) : Alg E I →ₗ[ℝ] Alg E I where
  toFun f := ⟨D v f.1,Test.dir f.2 v⟩
  map_add' f g := Subtype.ext (Test.D_add f.2 g.2 v)
  map_smul' c f := Subtype.ext (funext fun x => D_smul f.2 c v x)

theorem along_mul (v : Params E I) (f g : Alg E I) :
    along v (f*g) = f * along v g + g * along v f := Subtype.ext (Test.D_mul f.2 g.2 v)

theorem along_comm (v w : Params E I) (f : Alg E I) :
    along v (along w f) = along w (along v f) := Subtype.ext (D_comm f.2 v w)

theorem amp_test (i : I) (n : ℕ) : Test (fun a : Params E I => a.2 i ^ n) :=
  (Test.linear ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).comp
    (ContinuousLinearMap.snd ℝ E (I → ℝ)))).pow n

variable (M : Modes E I)

def driveTerm (f : Params E I → ℝ) (a : Params E I) (i : I) : ℝ :=
  (-1/2 : ℝ) * (a.2 i^3 * D (0,e i) f a) + (1/2 : ℝ) * (a.2 i^4 * D (M.v i) (D (M.v i) f) a)

def pairTerm (f g : Params E I → ℝ) (a : Params E I) (i : I) : ℝ :=
  a.2 i^4 * (D (M.v i) f a * D (M.v i) g a)

theorem driveTerm_test {f : Params E I → ℝ} (hf : Test f) (i : I) :
    Test (fun a => driveTerm M f a i) :=
  ((Test.const _).mul ((amp_test i 3).mul (hf.dir _))).add
    ((Test.const _).mul ((amp_test i 4).mul ((hf.dir _).dir _)))

theorem pairTerm_test {f g : Params E I → ℝ} (hf : Test f) (hg : Test g) (i : I) :
    Test (fun a => pairTerm M f g a i) := (amp_test i 4).mul ((hf.dir _).mul (hg.dir _))

theorem driveTerm_add {f g : Params E I → ℝ} (hf : Test f) (hg : Test g) (a : Params E I) (i : I) :
    driveTerm M (fun x => f x + g x) a i = driveTerm M f a i + driveTerm M g a i := by
  unfold driveTerm
  rw [hf.D_add hg,hf.D_add hg,(hf.dir _).D_add (hg.dir _)]
  ring

theorem driveTerm_smul {f : Params E I → ℝ} (hf : Test f) (c : ℝ) (a : Params E I) (i : I) :
    driveTerm M (fun x => c * f x) a i = c * driveTerm M f a i := by
  have h (v : Params E I) {f : Params E I → ℝ} (hf : Test f) :
      D v (fun x => c * f x) = fun x => c * D v f x := funext fun x => D_smul hf c v x
  unfold driveTerm
  rw [h _ hf,h _ hf,h _ (hf.dir _)]
  ring

theorem driveTerm_mul {f g : Params E I → ℝ} (hf : Test f) (hg : Test g) (a : Params E I) (i : I) :
    driveTerm M (fun x => f x * g x) a i =
      f a * driveTerm M g a i + g a * driveTerm M f a i + pairTerm M f g a i := by
  unfold driveTerm pairTerm
  rw [hf.D_mul hg,hf.D_mul hg,(hf.mul (hg.dir _)).D_add (hg.mul (hf.dir _)),
    hf.D_mul (hg.dir _),hg.D_mul (hf.dir _)]
  ring

/-- Time derivative and half the trace of the second derivative, in the amplitudes. -/
def drive : Alg E I →ₗ[ℝ] Alg E I where
  toFun f := ⟨fun a => ∑ i, driveTerm M f.1 a i,Test.sum fun i => driveTerm_test M f.2 i⟩
  map_add' f g := by
    refine Subtype.ext (funext fun a => ?_)
    change (∑ i, driveTerm M (fun x => f.1 x + g.1 x) a i) =
      (∑ i, driveTerm M f.1 a i) + ∑ i, driveTerm M g.1 a i
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => driveTerm_add M f.2 g.2 a i
  map_smul' c f := by
    refine Subtype.ext (funext fun a => ?_)
    change (∑ i, driveTerm M (fun x => c * f.1 x) a i) = c * ∑ i, driveTerm M f.1 a i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => driveTerm_smul M f.2 c a i

/-- The product of two gradients. -/
def pairing : Alg E I →ₗ[ℝ] Alg E I →ₗ[ℝ] Alg E I :=
  LinearMap.mk₂ ℝ (fun f g => ⟨fun a => ∑ i, pairTerm M f.1 g.1 a i,
      Test.sum fun i => pairTerm_test M f.2 g.2 i⟩)
    (fun f f' g => by
      refine Subtype.ext (funext fun a => ?_)
      change (∑ i, pairTerm M (fun x => f.1 x + f'.1 x) g.1 a i) =
        (∑ i, pairTerm M f.1 g.1 a i) + ∑ i, pairTerm M f'.1 g.1 a i
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold pairTerm
      rw [Test.D_add f.2 f'.2]
      ring)
    (fun c f g => by
      refine Subtype.ext (funext fun a => ?_)
      change (∑ i, pairTerm M (fun x => c * f.1 x) g.1 a i) = c * ∑ i, pairTerm M f.1 g.1 a i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold pairTerm
      rw [D_smul f.2]
      ring)
    (fun f g g' => by
      refine Subtype.ext (funext fun a => ?_)
      change (∑ i, pairTerm M f.1 (fun x => g.1 x + g'.1 x) a i) =
        (∑ i, pairTerm M f.1 g.1 a i) + ∑ i, pairTerm M f.1 g'.1 a i
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold pairTerm
      rw [Test.D_add g.2 g'.2]
      ring)
    (fun c f g => by
      refine Subtype.ext (funext fun a => ?_)
      change (∑ i, pairTerm M f.1 (fun x => c * g.1 x) a i) = c * ∑ i, pairTerm M f.1 g.1 a i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold pairTerm
      rw [D_smul g.2]
      ring)

theorem drive_val (f : Alg E I) (a : Params E I) :
    (drive M f).1 a = ∑ i, driveTerm M f.1 a i := rfl

theorem pairing_val (f g : Alg E I) (a : Params E I) :
    (pairing M f g).1 a = ∑ i, pairTerm M f.1 g.1 a i := rfl

def diffusion : Scale.Diffusion (Alg E I) where
  L := drive M
  energy := pairing M
  product f g := by
    refine Subtype.ext (funext fun a => ?_)
    change (∑ i, driveTerm M (fun x => f.1 x * g.1 x) a i) =
      f.1 a * (∑ i, driveTerm M g.1 a i) + g.1 a * (∑ i, driveTerm M f.1 a i) +
        ∑ i, pairTerm M f.1 g.1 a i
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => driveTerm_mul M f.2 g.2 a i
  leibniz f g h := by
    refine Subtype.ext (funext fun a => ?_)
    change (∑ i, pairTerm M f.1 (fun x => g.1 x * h.1 x) a i) =
      g.1 a * (∑ i, pairTerm M f.1 h.1 a i) + h.1 a * ∑ i, pairTerm M f.1 g.1 a i
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold pairTerm
    rw [Test.D_mul g.2 h.2]
    ring
  symm f g := by
    refine Subtype.ext (funext fun a => ?_)
    change (∑ i, pairTerm M f.1 g.1 a i) = ∑ i, pairTerm M g.1 f.1 a i
    exact Finset.sum_congr rfl fun i _ => by unfold pairTerm; ring

/-- Setting the amplitudes to zero. -/
def terminal : Alg E I →ₐ[ℝ] Alg E I where
  toFun f := ⟨fun a => f.1 (a.1,0),test_comp f.2
    ((ContinuousLinearMap.fst ℝ E (I → ℝ)).prod 0)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def evalAt (a : Params E I) : Alg E I →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : Params E I => ℝ) a).comp (tests E I).val

theorem evalAt_val (a : Params E I) (f : Alg E I) : evalAt a f = f.1 a := rfl

/-- A field polynomial as an element of the algebra. -/
def lift (F : E → ℝ) (hF : Test F) : Alg E I :=
  ⟨fun a => F a.1,test_comp hF (ContinuousLinearMap.fst ℝ E (I → ℝ))⟩

variable [FiniteDimensional ℝ E] {μ : Measure (I → ℝ)} (h : Standard μ)

/-- The Gaussian average of a field polynomial. -/
def average (F : E → ℝ) (hF : Test F) : Alg E I := ⟨avg M.b μ F,hF.avg M.b h⟩

theorem average_drive (F : E → ℝ) (hF : Test F) : drive M (average M h F hF) = 0 := by
  refine Subtype.ext (funext fun a => ?_)
  change (∑ i, driveTerm M (avg M.b μ F) a i) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  change (-1/2 : ℝ) * (a.2 i^3 * D (0,e i) (avg M.b μ F) a) +
    (1/2 : ℝ) * (a.2 i^4 * D (M.b i,0) (D (M.b i,0) (avg M.b μ F)) a) = 0
  rw [avg_amplitude M.b h hF,avg_spatial M.b h hF,avg_spatial M.b h (hF.dir _),
    Finset.sum_eq_single i]
  · simp only [e,Pi.single_eq_same]
    ring
  · intro j _ hj
    simp [e,Pi.single_eq_of_ne hj]
  · simp

theorem average_along (F : E → ℝ) (hF : Test F) (v : E) :
    along (v,0) (average M h F hF) = average M h (D v F) (hF.dir v) :=
  Subtype.ext (avg_spatial M.b h hF v)

theorem average_terminal [IsProbabilityMeasure μ] (F : E → ℝ) (hF : Test F) :
    terminal (average M h F hF) = lift F hF := by
  refine Subtype.ext (funext fun a => ?_)
  change avg M.b μ F (a.1,0) = F a.1
  simp [avg,Split.mean,ScaleEvolution.shift]

end Ordered.Profile.Built.Coef
end
