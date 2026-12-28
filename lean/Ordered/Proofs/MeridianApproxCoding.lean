-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxSupport

/-! Section 22. Encoding polynomial observations by finitely many time-smear pairs. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer MeridianDensity.Rings
variable {Ω E ι Λ : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}

namespace Slice

def coordinates (S : Slice P μ ι) {n : ℕ} (time : Fin n → ℕ) (label : Fin n → ι)
    (x : ℕ → Ω) (i : Fin n) := S.X (label i) (x (time i))

/-- One finite coordinate list that reads all half factors and both
endpoints, simultaneously for all trajectories. -/
structure Coding (a : List S.Half) (f : S.Half × S.Half) where
  n : ℕ
  time : Fin n → ℕ
  label : Fin n → ι
  valid : ∀ i, time i ≤ a.length
  R : Readout (Fin n)
  product : ∀ x, R.inside.val (S.coordinates time label x) =
    ∏ j : Fin a.length, (a.get j).val (x j)
  first : ∀ x, value R.first (S.coordinates time label x) = S.halfComplex f (x 0)
  last : ∀ x, value R.last (S.coordinates time label x) = S.halfComplex f (x a.length)

omit [IsProbabilityMeasure μ] in
theorem coding (a : List S.Half) (f : S.Half × S.Half) : Nonempty (Coding a f) := by
  classical
  choose t ht using fun g : S.Half => g.property.finite
  let all := f.1 :: f.2 :: a
  let T := all.toFinset.biUnion t
  let J := Fin (a.length+1) × ↥T
  let n := Fintype.card J
  let e := Fintype.equivFin J
  let time (i : Fin n) := (e.symm i).1.val
  let label (i : Fin n) := (e.symm i).2.val
  let var (j : Fin (a.length+1)) (i : ι) : RealPoly (Fin n) :=
    if h : i ∈ T then RealPoly.coord (e (j,⟨i,h⟩)) else RealPoly.one _
  choose p hp using fun (j : Fin (a.length+1)) (g : S.Half) => ht g (Fin n) (var j)
  have eval (j : Fin (a.length+1)) (g : S.Half) (hg : g ∈ all) (x : ℕ → Ω) :
      (p j g).val (S.coordinates time label x) = g.val (x j) := by
    apply hp j g
    intro i hi
    have hi' : i ∈ T := Finset.mem_biUnion.mpr ⟨g,List.mem_toFinset.mpr hg,hi⟩
    simp only [var,dite_eq_left hi',RealPoly.coord,coordinates,label,time,Equiv.symm_apply_apply]
  let r (j) := (p j f.1,p j f.2)
  have er (j) (x : ℕ → Ω) :
      value (r j) (S.coordinates time label x) = S.halfComplex f (x j) := by
    rw [value,show (r j).1 = p j f.1 from rfl,show (r j).2 = p j f.2 from rfl,
      eval j _ (by simp [all]),eval j _ (by simp [all])]
    rfl
  let G (j : Fin a.length) := p j.castSucc (a.get j)
  let R : Readout (Fin n) :=
    ⟨⟨_,RealPoly.prod G⟩,r 0,r (Fin.last a.length)⟩
  refine ⟨⟨n,time,label,fun i => Nat.le_of_lt_succ (e.symm i).1.isLt,
    R,?_,er 0,er (Fin.last _)⟩⟩
  intro x
  change (∏ j : Fin a.length, (G j).val (S.coordinates time label x)) = _
  refine Finset.prod_congr rfl fun j _ => ?_
  exact
    eval j.castSucc (a.get j) (by simp [all]) x

end Slice

def onPath (l : List (Ω → ℝ)) (x : ℕ → Ω) := ∏ i : Fin l.length, l.get i (x i)

omit [MeasurableSpace Ω] in
theorem onPath_map {A : Type} (l : List A) (w : A → Ω → ℝ) (x : ℕ → Ω) :
    onPath (l.map w) x = ∏ i : Fin l.length, w (l.get i) (x i) := by
  let e := finCongr (List.length_map (f := w) (as := l)).symm
  rw [onPath,← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [e,List.get_eq_getElem]

namespace Slice.Coding
variable {a : List S.Half} {f : S.Half × S.Half} (d : Coding a f)
  {l : List (Link μ)}

def obs (x : ℕ → Λ → Ω) (i : Fin d.n) (ω : Λ) := S.X (d.label i) (x (d.time i) ω)

def mirror (x : ℕ → Λ → Ω) (i : Fin d.n) (ω : Λ) :=
  S.X (d.label i) (S.θ (x (d.time i) ω))

omit [IsProbabilityMeasure μ] in
theorem reads [MeasurableSpace Λ] (η : Measure Λ) (x : ℕ → Λ → Ω)
    (he : l.map Link.w = a.map (fun g => doubled S.θ g.val)) :
    d.R.Reads η x l (d.mirror x) (d.obs x) f := by
  have hl : l.length = a.length := by simpa only [List.length_map] using congrArg List.length he
  constructor
  · refine ae_of_all _ fun ω => ?_
    let u := fun i => x i ω
    change _ = (↑(d.R.inside.val (S.coordinates d.time d.label (S.θ ∘ u))) : ℂ) *
        ↑(d.R.inside.val (S.coordinates d.time d.label u))
    rw [d.product,d.product,← Complex.ofReal_mul,Link.read,← Complex.ofReal_prod]
    congr 1
    rw [← onPath_map l Link.w u,he,onPath_map,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_comm _ _
  · exact ae_of_all _ fun ω => (d.first (fun i => x i ω)).symm
  · rw [hl]
    exact ae_of_all _ fun ω => (d.last (fun i => x i ω)).symm
  · exact ae_of_all _ fun ω => (d.first (fun i => S.θ (x i ω))).symm
  · rw [hl]
    exact ae_of_all _ fun ω => (d.last (fun i => S.θ (x i ω))).symm

end Slice.Coding

namespace Mesh

variable (L : Mesh S) (W : Window) {b : ℝ} (hb : 0 < b)

/-- Ordinary physical input. At any finite selection of times and smears,
the rotated free path is stationary Markov with the prescribed one-step
regression. Its two lists of observed smears are jointly centered Gaussian
with the stated same-side and reflected covariances. The rotation parameter
r can vary while the finite smear descriptions stay fixed. -/
def Observations (L : Mesh S) (W : Window) (hb : 0 < b) : Prop :=
  ∀ (Y : Fin L.n → S.Half) (k : ℕ), 0 < k →
    ∀ (n : ℕ) (time : Fin n → ℕ) (label : Fin n → ι),
    (∀ i, time i ≤ (L.path W hb Y k 0).length) →
    ∃ (D : Type) (_ : MetricSpace D) (_ : MeasurableSpace D) (_ : BorelSpace D)
      (_ : CompactSpace D) (_ : Nonempty D) (ν : Measure D) (_ : IsFiniteMeasure ν)
      (s : Smears P (Fin n) D) (v : s.Speeds) (B : Matrix (Fin n) (Fin n) ℂ),
      ∀ r : ℝ,
      ∃ (Λ : Type) (_ : MeasurableSpace Λ) (η : Measure Λ) (_ : IsProbabilityMeasure η)
        (x : ℕ → Λ → Ω),
        Link.Markov η x (L.path W hb Y k r) ∧
        Expansion.Ordinary η
          (fun i ω => S.X (label i) (S.θ (x (time i) ω)))
          (fun i ω => S.X (label i) (x (time i) ω))
          (v.same ν B (-r)) (v.same ν B r) (Matrix.of fun i j => v.reflected.ordinary ν i j r)

theorem readings (h : L.Observations W hb) : L.Readings W hb := by
  intro Y f k hk
  obtain ⟨a,ha⟩ := L.splits W hb Y k
  obtain ⟨d⟩ := Slice.coding a f
  have hl : (L.path W hb Y k 0).length = a.length := by
    simpa only [List.length_map] using congrArg List.length (ha 0)
  obtain ⟨D,md,sd,bd,cd,nd,ν,fν,s,v,B,hh⟩ := h Y k hk d.n d.time d.label (by
    rw [hl]; exact d.valid)
  refine ⟨D,md,sd,bd,cd,nd,ν,fν,d.n,s,v,B,d.R,?_⟩
  intro r
  obtain ⟨Λ,mΛ,η,pη,x,hm,hg⟩ := hh r
  exact ⟨Λ,mΛ,η,pη,x,d.mirror x,d.obs x,hm,hg,d.reads η x (ha r)⟩

/-- The Section 22 finite product including the endpoint reflection tests,
from ordinary real Gaussian observations of the slice process. -/
theorem blockModel_of_observations {e : OrthonormalBasis (Index E) ℂ E}
    (hr : S.Realizes e) (h : ∀ W : Window, L.Observations W hb) :
    BlockModel (subspace S.J) L.duration P.radius (L.transfer zero_shift) :=
  L.blockModel_of_path hb hr fun W => L.pathData W hb (L.readings W hb (h W))

end Mesh

end Ordered.MeridianApprox
end
