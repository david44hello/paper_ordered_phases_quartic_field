-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderPaths
public import Ordered.Proofs.RingLoopPartitions
public import Ordered.Proofs.RingLoopPathsPieces
public import Ordered.Proofs.RingLoopPathsReadings

/-! Section 23. The retained paths and gaps of the interacting loop in
the paired time coordinate, with their positive weights and readings. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set QuarticField
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate Real
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity.Rings
open RingModes Longitude Pressure

variable {R b lam mu : ℝ} {v : E} {B : Profile.Budget} {L : Collars.Lattices lam mu}
    {D : ℕ → Traces} {hl : 0 < lam} {cylinder : Profile.Cylinder R}
    (A : Profile.Annular.Data B L hl R b D cylinder) (a : Motion.Axes v) (c : E)
    (cells : ∀ i, Latitude.Regular (A.count i)) (hc : Longitude.GaussianSites.DegreeFour) (i : ℕ)


open Profile.Annular Paths SlabTransfer SlabTimes


/-- The interaction of the constructed loop before normalization. -/
def loopLaw : Longitude.Interaction :=
  let P := A.fixed i
  (P.changing (variableMass A.kernel hl mu) false (fine_full P.pos) (steps_full P.pos)).law

theorem follows : Follows (A.fixed i) (couplings A) (clipped R)
    ((A.fixed i).varyingLimit (variableMass A.kernel hl mu) false (fine_full (A.fixed i).pos)) where
  leading _ := rfl
  cubic _ := rfl
  mass x := by
    rw [couplings_quadratic,mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    rfl

/-- One weight of a half serves for every pair of tests. -/
theorem loop_weight {T : Transform (A.fixed i)}
    (Y : letI := rank_ne (A.fixed i).rings; (couplings A).Data T.S) (hY : Sharp (A.fixed i) Y) :
    letI := rank_ne (A.fixed i).rings
    ∃ w : Skeleton → ℝ≥0∞, (∀ D : FreeIntervals.Profile Ordered.RingModes.Noise.law
        (T.F.density Y.V), (w ∘ lineRead (A.fixed i) 0 (Collars.period R / 2))
          =ᵐ[Ordered.RingModes.Noise.law] fun ω =>
            ENNReal.ofReal (D.weight 0 (Collars.period R / 2) ω)) ∧
      Halved (loopZ A i) (loopLaw A i).V w
        (Longitude.freeProduct (A.fixed i).M.band (Collars.period R)) := by
  let P := A.fixed i
  let V := variableMass A.kernel hl mu
  have hm (m : ℕ) : Measurable (fun x : Labels (A.count i) (Collars.period R) =>
      P.M.contVariance m (P.data.x x.1)) :=
    (measurable_of_countable fun j => P.M.contVariance m (P.data.x j)).comp measurable_fst
  obtain ⟨w,_,h₁,h₂⟩ := weighted Y hY (loopZ A i) (mul_pos P.volume_pos V.positive)
    (P.limit_budget V false (fine_full P.pos)) (follows A i) (half_pos P.period)
    continuous_id (fun t ht => clipped_half ht) hm
  exact ⟨w,h₁,h₂⟩

theorem mass_eq : (D i).mass R = (D i).weight R 0 (halfTime R) ^ 2 *
    (Longitude.freeProduct (A.fixed i).M.band (Collars.period R) * (loopLaw A i).weight) := by
  rw [Traces.mass,(A.traces i).varying]
  rfl

/-- Existence of the inserted path data for the constructed transfer. -/
theorem paths {T : Transform (A.fixed i)}
    (Y : letI := rank_ne (A.fixed i).rings; (couplings A).Data T.S)
    (hY : Sharp (A.fixed i) Y) (svd : RealSVD OU.μ)
    (hp : letI := rank_ne (A.fixed i).rings; T.Partitions Y (D i) (A.fixed i).pos)
    (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    letI := rank_ne (A.fixed i).rings
    let M := T.processLoop Y rfl svd hp
    CylinderData.PathsAt A a c cells hc i (M.input.annulus hR) M.rotation n := by
  let _ := rank_ne (A.fixed i).rings
  intro M
  let P := A.fixed i
  let G := (Y.mixture.regular T.F).profile
  let Q := M.input.annulus hR
  have hU : Q.U = T.F.U G := rfl
  let basis := (exists_hilbertBasis ℂ (H OU.μ)).choose_spec.choose
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : Countable _ := basis_countable basis
  obtain ⟨X₁,X₂,h₁,h₂⟩ : ∃ (X₁ : System (T.F.U G 0 (leftCut R)) (T.F.U G 0 (leftCut R)))
      (X₂ : System (T.F.U G (rightCut R) (halfTime R)) (T.F.U G (rightCut R) (halfTime R)).adjoint),
      Q.left = X₁.vector ∧ Q.right = X₂.vector :=
    sewn_systems (Y.mixture.regular T.F) svd
      ((Y.mixture.regular T.F).of_partitions (A.fixed i).pos hp.rising hp.constant) basis
  obtain ⟨w,hw,hH⟩ := loop_weight A i Y hY
  let W := lineWeights G (D i) R
  have ht := times (n := n) hR hn
  have hA := before_function G (D i) Q hU hR hn X₁ h₁
  have hB := after_function G (D i) Q hU hR hn X₂ h₂
  have hv : 0 < (loopLaw A i).weight :=
    (P.varying_loop (variableMass A.kernel hl mu) false (fine_full P.pos)
      (steps_full P.pos) hc).positive.2
  have hx := halves_meas (loopZ A i) (start R (n := n)) (stop R)
  let q : Measure (loopZ A i).Ω := (A.law a c cells hc i).law.toMeasure
  have hq : IsProbabilityMeasure q := (A.law a c cells hc i).law.property
  have hw' : (D i).weight R 0 (Collars.period R / 2) = (D i).weight R 0 (halfTime R) := by
    rw [period_half]
  have hj := joint_law W (loopZ A i) (Q := q)
    (c := (D i).weight R 0 (halfTime R)) ht ((cuts hR).1.trans (SlabTimes.inside hR hn 0).1)
    (by rw [period_half]; exact (SlabTimes.inside hR hn (Fin.last n)).2.2.trans (cuts hR).2)
    (fun l => by
      have h := retained hR hn l
      rw [period_half]
      exact ⟨h.1,h.2.2⟩) ((D i).weight_pos _ _ _)
    (Longitude.freeProduct_pos P.M.band P.period) hv (by
      filter_upwards [hw G] with ω hω
      change ENNReal.ofReal ((D i).weight R 0 (Collars.period R / 2) *
        G.weight 0 (Collars.period R / 2) ω) = ENNReal.ofReal _ *
          (w ∘ lineRead P 0 (Collars.period R / 2)) ω
      rw [hω,ENNReal.ofReal_mul ((D i).weight_pos _ _ _).le,hw']
      rfl)
    (loopLaw A i).measurable hH rfl hA.2 (by rw [period_half]; exact hB.2)
  rw [← mass_eq A i] at hj
  let p := pieces G (D i) Q hU hR hn
  have inserted : CylinderData.Insertions A a c cells hc i p := {
    x := halves (loopZ A i) (start R) (stop R)
    measurable := hx
    posA := hA.1
    posB := hB.1
    prob := by
      have hf (l : Fin (n+1)) : IsFiniteMeasure (p.paths l).σ :=
        (p.paths l).endpoints.finite (p.paths l).matrix
      exact rectangle_law (Y := fun _ => Paths.Two) (SewnPath.inserted_intervals
        (fun l => (p.paths l).endpoints) (fun l => (p.paths l).matrix))
        (fun l => (p.gaps l).matrix) hA.1 hB.1 ((D i).mass_pos R) hx hj
    reads := fun j => reading A a c cells hc i hR hn j W rate_mate }
  exact ⟨OU.State × OU.State,Paths.Two,inferInstance,inferInstance,
    ⟨OU.μ.prod OU.μ,inferInstance⟩,spin (Ring (A.count i)) (rate P),pairSlice T (rate P),p,
    ⟨inserted⟩⟩

end Ordered.RingLoop
end
