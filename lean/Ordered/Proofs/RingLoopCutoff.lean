-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopCutoffCorners

/-! Section 22. The half interactions of one slice at fixed rings, as limits
of polynomials in smooth half smears, and the full interaction as the limit
of the sharp longitude cutoffs. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate Real
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude Pressure

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

/-- The constructed energy has the sharp cutoffs as its limit in L². -/
def Sharp {T : Transform P} {C : Couplings R}
    (Y : letI := rank_ne P.rings; C.Data T.S) : Prop :=
  letI := rank_ne P.rings
  ∀ t, Tendsto (fun l => eLpNorm (fun s => potential (Y.V t) s -
    C.interaction (Couplings.dilation R t) (quarticFull P l s) (cubeFull P l s) (squareFull P l s))
      2 OU.μ) atTop (𝓝 0)

section Vertices
variable (C : Couplings R)

def vertexF : Fin 4 → ℝ := ![C.lam,13*C.lam,C.lam,C.lam]
def vertexC : Fin 4 → ℝ := ![0,0,3600*C.lam^2,0]
def vertexS (M : ℝ) : Fin 4 → ℝ := ![-M,-M,-M,5*M]

theorem vertexF_pos (i : Fin 4) : 0 < vertexF C i := by
  have h := C.positive
  fin_cases i <;> simp [vertexF,h]

theorem vertex_linear (M x y z : ℝ) (i : Fin 4) :
    C.vertex M x y z i = vertexF C i * x + vertexC C i * y + vertexS M i * z := by
  fin_cases i <;> simp [Couplings.vertex,vertexF,vertexC,vertexS] <;> ring

variable {C}
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {Q : MeridianDensity.Rings E} {S : MeridianApprox.Slice Q OU.μ ι}

/-- The finite half sums at every time, with the dilation continued. -/
theorem half_sum_ae (D : C.Data S) (t : ℝ) (l : ℕ) : ⇑(D.halfSum t l) =ᵐ[OU.μ] fun x =>
    C.interaction (Couplings.dilation R t) (D.quartic l x) (D.cube l x) (D.second l x) := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (i : Fin 4) : ⇑(C.coefficients D.M t i • halfLp ((D.corners i).half l)) =ᵐ[OU.μ]
      C.coefficients D.M t i • ((D.corners i).half l).val :=
    (Lp.coeFn_smul _ _).trans ((halfLp_ae _).const_smul _)
  refine (eventuallyEq_sum (s := Finset.univ) fun i _ => h i).trans
    (ae_of_all _ fun x => ?_)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,D.finite,C.interpolate D.pos]
end Vertices

/-- The half interactions of one slice exist, and the resulting energy is
the limit of the sharp longitude cutoffs. Hypercontractivity through
degree four is the only external input. -/
theorem exists_data (hc : Longitude.GaussianSites.DegreeFour) {T : Transform P}
    (hT : Physical P T) (C : Couplings R) :
    letI := rank_ne P.rings
    ∃ Y : C.Data T.S, Sharp P Y := by
  let _ := rank_ne P.rings
  have : NeZero n := ⟨by have := P.rings; omega⟩
  obtain ⟨Y⟩ := exists_thirds P (physical_dense P hT)
  obtain ⟨M,hM,hb⟩ := C.bounded
  choose D hD using fun i => Y.corner (vertexC C i) (vertexS M i) hc rfl (fun _ => rfl)
    (vertexF_pos C i)
  let W : C.Data T.S := ⟨M,hM,hb,fun l => (Y.polyF l).val,fun l => (Y.polyC l).val,
    fun l => (Y.polyS l).val,D,fun l i s => by rw [hD,Thirds.mix_val,vertex_linear]⟩
  refine ⟨W,fun t => ?_⟩
  let a := Couplings.dilation R t
  let α := C.lam*a
  let β := 48*(C.lam*a)^2
  let γ := C.quadratic a
  have hs (l : ℕ) : W.halfSum t l = halfLp (Y.mix α β γ l) :=
    Lp.ext ((half_sum_ae W t l).trans (halfLp_ae (Y.mix α β γ l)).symm)
  have hl : Tendsto (W.halfSum t) atTop (𝓝 (Y.top α β γ)) :=
    (Y.mix_tendsto α β γ).congr fun l => (hs l).symm
  have he : W.halfLimit t = Y.top α β γ := tendsto_nhds_unique (W.half_tendsto t) hl
  have hV : ⇑(Y.top α β γ) =ᵐ[OU.μ] (W.V t).V := he ▸ W.limit_ae t
  have hm : Measurable (W.V t).V :=
    (W.V t).measurable.mono (generated_le T.S.gaussian) le_rfl
  have h := reflected_limit T.S.reflect
    (D := fun l s => (W.V t).V s - halfMix P α β γ l s)
    (fun l => (hm.sub (halfMix_measurable P α β γ l)).aestronglyMeasurable) (Y.limit_close α β γ hV)
  refine h.congr fun l => ?_
  congr 1
  funext s
  have hf := full_split P α β γ l s
  change (W.V t).V s - halfMix P α β γ l s +
    ((W.V t).V (T.S.θ s) - halfMix P α β γ l (OU.reflect (Ring n) s)) =
      ((W.V t).V s + (W.V t).V (T.S.θ s)) - fullMix P α β γ l s
  rw [hf]
  ring

end Ordered.RingLoop
end
