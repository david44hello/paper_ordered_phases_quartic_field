-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxMarkov
public import Ordered.Proofs.MeridianApproxContinuation

/-! Section 22. Sewing the forward and reversed lists with the untwisted collars. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer MeridianDensity.Rings
variable {Ω E ι Λ : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι} {b : ℝ}

def Link.bare (A : Op μ) : Link μ where
  jump := A
  w _ := 1
  meas := measurable_const
  moments _ _ _ := memLp_const _
  op := A
  acts v := ae_of_all _ fun x => by simp

namespace Slice
variable (S : Slice P μ ι)

theorem poly_all (f : S.Half) : AllLp μ (fun x => (f.val x : ℂ)) :=
  fun p _ hp => ((f.property.good S.gaussian).mem p hp).ofReal

theorem half_all (f : S.Half × S.Half) : AllLp μ (S.halfComplex f) :=
  fun p _ hp => S.half_mem _ p hp

theorem boundary_all (f : S.Half × S.Half) : AllLp μ (S.boundary f) :=
  fun p _ hp => (S.half_all f p hp).ae_eq (S.boundary_ae f).symm

theorem companion_all (f : S.Half × S.Half) : AllLp μ (S.companion f) := by
  have h := (S.half_all f).mul (((S.half_all f).pull S.reflect).conj)
  exact fun p _ hp => (h p hp).ae_eq (S.companion_ae f).symm

def start (f : S.Half × S.Half) (i j : Fin 2) : H μ :=
  if i = j then
    if i = 0 then one (μ := μ) else S.companion f
  else S.boundary f

theorem start_all (f : S.Half × S.Half) (i j : Fin 2) : AllLp μ (S.start f i j) := by
  unfold start
  split_ifs
  · intro p _ _
    have he : ⇑(one (μ := μ)) =ᵐ[μ] (fun _ => (1:ℂ)) := MemLp.coeFn_toLp _
    exact (memLp_const _).ae_eq he.symm
  · exact S.companion_all _
  · exact S.boundary_all _

theorem free_vacuum (P : Rings E) (hb : 0 < b) :
    (P.free hb.le).second (vacuum _) = vacuum _ := by
  apply MeridianDensity.Symbol.ext
  intro m w
  rw [MeridianDensity.Symbol.second_apply]
  cases m with
  | zero => simp [MeridianDensity.Symbol.multiplier]
  | succ m =>
    rw [vacuum,lp.single_apply_ne _ _ _ (Nat.succ_ne_zero _)]
    exact mul_zero _

theorem propagate_start {e : OrthonormalBasis (Index E) ℂ E}
    (hr : S.Realizes e) (hb : 0 < b) (f : S.Half × S.Half) (i j : Fin 2) :
    untwisted P S.J hb (S.start f i j) = S.testVector hb f i j := by
  unfold start testVector
  split_ifs
  · rw [← hr.vacuum_eq,untwisted,transport_apply,S.J.symm_apply_apply,free_vacuum P hb]
  · rfl
  · rfl

def stepLinks (W : Window) (a : S.Step) (Y : S.Half) (s : ℝ) : List (Link μ) :=
  let L := rotateOp S.J (s*(a.left*W.r)/P.radius)
  let R := rotateOp S.J (s*(a.right*W.r)/P.radius)
  let ins : Link μ :=
    { jump := (untwisted P S.J a.rpos).comp R
      w := doubled S.θ Y.val
      meas := (Y.property.measurable S.gaussian.meas).mul
        ((Y.property.measurable S.gaussian.meas).comp S.reflect.measurable)
      moments := by
        intro p h hp
        have ht := ((S.poly_all Y).mul ((S.poly_all Y).pull S.reflect)) p hp
        simpa only [doubled,Complex.ofReal_mul,Function.comp_def] using ht
      op := (S.insAt a.rpos zero_shift Y).comp R
      acts v := S.insAt_acts a.rpos zero_shift Y (R v) }
  [Link.bare ((untwisted P S.J a.lpos).comp L),ins]

theorem stepLinks_eq (W : Window) (a : S.Step) (Y : S.Half) (s : ℝ) :
    Link.operator (S.stepLinks W a Y s) = a.rotated W Y s := by
  simp only [Link.operator,stepLinks,Link.bare,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one]
  rfl

end Slice

namespace Link

omit [IsProbabilityMeasure μ] in
theorem operator_flat {I : Type} (l : List I) (f : I → List (Link μ))
    (g : I → Op μ) (h : ∀ i, operator (f i) = g i) :
    operator (l.flatMap f) = (l.map g).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,operator_append,h,ih,List.map_cons,List.prod_cons]

omit [IsProbabilityMeasure μ] in
theorem operator_repeat (l : List (Link μ)) (k : ℕ) :
    operator ((List.replicate k l).flatten) = operator l ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,operator_append,ih,pow_succ']

end Link

namespace Mesh
variable (L : Mesh S) (W : Window) (hb : 0 < b) (Y : Fin L.n → S.Half)
  (k : ℕ) (s : ℝ)

def ordinaryLinks : List (Link μ) :=
  ((List.finRange L.n).reverse.flatMap fun i => S.stepLinks W (L.atStep i).flip (Y i) s) ++
    ((List.finRange L.n).flatMap fun i => S.stepLinks W (L.atStep i) (Y i) s)

theorem ordinaryLinks_eq :
    Link.operator (L.ordinaryLinks W Y s) = L.ordinaryCycle W Y s := by
  rw [ordinaryLinks,Link.operator_append,ordinaryCycle]
  exact congrArg₂ (· * ·)
    (Link.operator_flat _ _ _ (fun i => S.stepLinks_eq W (L.atStep i).flip (Y i) s))
    (Link.operator_flat _ _ _ (fun i => S.stepLinks_eq W (L.atStep i) (Y i) s))

/-- The time-ordered path used at repetition k. There is an extra free
interval at each exterior endpoint. -/
def path (L : Mesh S) (W : Window) (hb : 0 < b) (Y : Fin L.n → S.Half)
    (k : ℕ) (s : ℝ) : List (Link μ) :=
  let endGap := Link.bare (untwisted P S.J hb)
  [endGap] ++ ((List.replicate k (L.ordinaryLinks W Y s)).flatten ++ [endGap])

theorem path_eq :
    Link.operator (L.path W hb Y k s) = untwisted P S.J hb *
      (L.ordinaryCycle W Y s ^ k * untwisted P S.J hb) := by
  rw [path, Link.operator_append,Link.operator_append,Link.operator_repeat,L.ordinaryLinks_eq]
  simp only [Link.operator,Link.bare,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one]

variable [MeasurableSpace Λ] {η : Measure Λ} [IsProbabilityMeasure η]
  {x : ℕ → Λ → Ω}

theorem expectation {e : OrthonormalBasis (Index E) ℂ E} (hr : S.Realizes e)
    (hm : Link.Markov η x (L.path W hb Y k s))
    (f : S.Half × S.Half) (i j : Fin 2) :
    ⟪S.testVector hb f i j,(L.ordinaryCycle W Y s ^ k) (S.testVector hb f i j)⟫_ℂ =
      ∫ ω, conj (S.start f i j (x 0 ω)) * Link.read x (L.path W hb Y k s) ω *
        S.start f i j (x (L.path W hb Y k s).length ω) ∂η := by
  rw [← hm.sew (S.start f i j) (S.start f i j) (S.start_all f i j), L.path_eq]
  let U := untwisted P S.J hb
  have hU : U.adjoint = U := gap_adj P S.J hb zero_shift
  let v := S.start f i j
  rw [← S.propagate_start hr hb f i j]
  change ⟪U v,(L.ordinaryCycle W Y s ^ k) (U v)⟫_ℂ =
    ⟪v,U ((L.ordinaryCycle W Y s ^ k) (U v))⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right,hU]

end Mesh

end Ordered.MeridianApprox
end
