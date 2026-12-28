-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxCoding

/-! Section 22. The ordinary free-process interface for Section 22. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer MeridianDensity.Rings

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Measure Λ}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι} {b : ℝ}

/-- A stationary process on the free skeleton. Only the first n+1 coordinates
are used for n gaps. Later coordinates can be kept equal to the final one. -/
structure FreeChain (η : Measure Λ) (x : ℕ → Λ → Ω) (A : List (Op μ)) : Prop where
  stationary : ∀ i, MeasurePreserving (x i) η μ
  step : ∀ i (hi : i < A.length) (g : H μ),
    η[(⇑g ∘ x (i+1)) | Link.past x i] =ᵐ[η] A[i] g ∘ x i

omit [IsProbabilityMeasure μ] in
theorem FreeChain.markov {x : ℕ → Λ → Ω} {l : List (Link μ)}
    (h : FreeChain η x (l.map Link.jump)) : Link.Markov η x l := by
  refine ⟨h.stationary,?_⟩
  intro a b c he g
  subst l
  have hi : a.length < ((a ++ b :: c).map Link.jump).length := by simp
  simpa only [List.getElem_map, List.getElem_append_right (le_refl _),Nat.sub_self,
    List.getElem_cons_zero] using h.step a.length hi g

namespace Mesh
variable (L : Mesh S) (W : Window) (hb : 0 < b)

/-- The jumps of the alternating list with end gaps. These contain
neither interacting weights nor polynomial approximations. -/
def jumps (k : ℕ) (r : ℝ) : List (Op μ) :=
  (L.path W hb (fun _ => S.unit) k r).map Link.jump

theorem path_jumps (Y : Fin L.n → S.Half) (k : ℕ) (r : ℝ) :
    (L.path W hb Y k r).map Link.jump = L.jumps W hb k r := by
  have step (a : S.Step) (g : S.Half) :
      (S.stepLinks W a g r).map Link.jump = (S.stepLinks W a S.unit r).map Link.jump := rfl
  have he : (L.ordinaryLinks W Y r).map Link.jump =
      (L.ordinaryLinks W (fun _ => S.unit) r).map Link.jump := by
    simp only [ordinaryLinks,List.map_append,List.map_flatMap,step]
  simp only [jumps,path,List.map_append,List.map_flatten,List.map_replicate,he]

/-- Input on the ordinary Gaussian line, with no insertion functions. -/
def FreeProcess (L : Mesh S) (W : Window) (hb : 0 < b) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ (n : ℕ) (time : Fin n → ℕ) (label : Fin n → ι),
    (∀ i, time i ≤ (L.jumps W hb k 0).length) →
    ∃ (D : Type) (_ : MetricSpace D) (_ : MeasurableSpace D) (_ : BorelSpace D)
      (_ : CompactSpace D) (_ : Nonempty D) (ν : Measure D) (_ : IsFiniteMeasure ν)
      (s : Smears P (Fin n) D) (v : s.Speeds) (B : Matrix (Fin n) (Fin n) ℂ),
      ∀ r : ℝ,
      ∃ (Λ : Type) (_ : MeasurableSpace Λ) (η : Measure Λ) (_ : IsProbabilityMeasure η)
        (x : ℕ → Λ → Ω),
        FreeChain η x (L.jumps W hb k r) ∧
        Expansion.Ordinary η
          (fun i ω => S.X (label i) (S.θ (x (time i) ω)))
          (fun i ω => S.X (label i) (x (time i) ω))
          (v.same ν B (-r)) (v.same ν B r) (Matrix.of fun i j => v.reflected.ordinary ν i j r)

theorem observations (h : L.FreeProcess W hb) : L.Observations W hb := by
  intro Y k hk n t a ht
  have hl : ∀ i, t i ≤ (L.jumps W hb k 0).length := by
    rw [← L.path_jumps W hb Y k 0,List.length_map]
    exact ht
  obtain ⟨D,md,sd,bd,cd,nd,ν,fν,s,v,B,hh⟩ := h k hk n t a hl
  refine ⟨D,md,sd,bd,cd,nd,ν,fν,s,v,B,?_⟩
  intro r
  obtain ⟨Λ,mΛ,η,pη,x,hm,hg⟩ := hh r
  rw [← L.path_jumps W hb Y] at hm
  exact ⟨Λ,mΛ,η,pη,x,hm.markov,hg⟩

/-- Main interface for an actual finite mesh. -/
theorem blockModel_of_free_process {e : OrthonormalBasis (Index E) ℂ E}
    (hr : S.Realizes e) (h : ∀ W : Window, L.FreeProcess W hb) :
    BlockModel (subspace S.J) L.duration P.radius (L.transfer zero_shift) :=
  L.blockModel_of_observations hb hr fun W => L.observations W hb (h W)

end Mesh

variable {κ : ℝ}
namespace Slice.Step
variable (a : Step S)

def integrand (hk : |κ| < 1) (u v : H μ) (x : Ω) :=
  conj (gap P S.J a.lpos hk u x) *
    ((doubled S.θ a.half x : ℂ) * gap P S.J a.rpos hk v x)

theorem integrand_ae (hk : |κ| < 1) (u v : H μ) :
    (fun x => ⟪gap P S.J a.lpos hk u x,a.ins hk v x⟫_ℂ) =ᵐ[μ] a.integrand hk u v := by
  filter_upwards [a.ins_acts hk v] with x hx
  rw [RCLike.inner_apply',hx]
  rfl

/-- Matrix formula for the unbounded multiplier with no cutoff on its
values. The expression is integrable for arbitrary L² endpoint vectors. -/
theorem matrix (hk : |κ| < 1) (u v : H μ) :
    Integrable (a.integrand hk u v) μ ∧
    ⟪u,a.op hk v⟫_ℂ = ∫ x, a.integrand hk u v x ∂μ := by
  have e := a.integrand_ae hk u v
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) _ _).congr e,?_⟩
  rw [op,ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_inner_left,
    gap_adj,L2.inner_def]
  exact integral_congr_ae e

/-- An independently constructed single-step transfer has the same
operator whenever its ordinary matrix elements have the path formula. -/
theorem eq_of_matrix (K : Op μ) (w : Ω → ℝ) (hw : w =ᵐ[μ] doubled S.θ a.half)
    (h : ∀ u v : H μ, ⟪u,K v⟫_ℂ = ∫ x, conj (untwisted P S.J a.lpos u x) *
      ((w x : ℂ) * untwisted P S.J a.rpos v x) ∂μ) : K = a.op zero_shift := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [h,(a.matrix zero_shift u v).2]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw [hx]
  rfl

end Slice.Step

namespace Mesh
variable (L : Mesh S) (hb : 0 < b)

/-- Adapter for an externally named ordered product. It suffices to
identify the actual one-step matrix elements with their ordinary free
sandwiches. No twisted operator identity is required. -/
theorem physical {e : OrthonormalBasis (Index E) ℂ E} (hr : S.Realizes e)
    (h : ∀ W : Window, L.FreeProcess W hb)
    (K : Fin L.n → Op μ) (w : Fin L.n → Ω → ℝ)
    (hw : ∀ i, w i =ᵐ[μ] doubled S.θ (L.atStep i).half)
    (hK : ∀ i (u v : H μ), ⟪u,K i v⟫_ℂ = ∫ x,
      conj (untwisted P S.J (L.atStep i).lpos u x) *
        ((w i x : ℂ) * untwisted P S.J (L.atStep i).rpos v x) ∂μ) :
    BlockModel (subspace S.J) L.duration P.radius ((List.finRange L.n).map K).prod := by
  have he : K = fun i => (L.atStep i).op zero_shift :=
    funext fun i => (L.atStep i).eq_of_matrix _ _ (hw i) (hK i)
  rw [he]
  exact L.blockModel_of_free_process hb hr h

end Mesh

end Ordered.MeridianApprox
end
