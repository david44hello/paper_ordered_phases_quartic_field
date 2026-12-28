-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeProfile
public import Ordered.Proofs.LongitudeModes

/-! Section 11. Uniform estimates on cutoffs for interactions with
bounded converging coefficients. There is no convergence assumption
on the random potentials. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace Ordered.Longitude.Rings.Realizes

variable {T ι E : Type} [MeasurableSpace T] [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Rings T ι E} {M : Meridian E}
    {b R P : ℝ} {ν : Measure T} [IsProbabilityMeasure ν] {U : ℕ → Interaction}
    {Y : Interaction} {g : ℕ → Grid b R} (W : G.Realizes M ν g P U Y)

structure Change where
  A : ℕ → Coefficients T
  B : Coefficients T
  lower : ℝ
  cap : ℝ
  pos : 0 < lower
  grid_bound : ∀ i, (A i).Bounded lower cap
  limit_bound : B.Bounded lower cap
  grid_mv : ∀ i n, Measurable (W.grid n i).v
  limit_mv : ∀ n, Measurable (W.limit n).v
  leading : ∀ t, Tendsto (fun i => (A i).L t) atTop (𝓝 (B.L t))
  cubic : ∀ t, Tendsto (fun i => (A i).J t) atTop (𝓝 (B.J t))
  mass : ∀ t, Tendsto (fun i => (A i).d t) atTop (𝓝 (B.d t))

namespace Change
variable {W} (Q : Change W)

def gridLaw (i : ℕ) :=
  (Q.A i).law ν (fun n => W.grid n i) (Q.grid_mv i)

def law := Q.B.law ν W.limit Q.limit_mv

def grid (n i : ℕ) : GaussianSites T (Q.gridLaw i) :=
  (Q.A i).sites ν (fun n => W.grid n i) (Q.grid_mv i) n

def limit (n : ℕ) : GaussianSites T Q.law :=
  Q.B.sites ν W.limit Q.limit_mv n

variable (hm : Tendsto (fun i => (g i).m) atTop atTop) (hp : 0 < P)

def fixed (hm : Tendsto (fun i => (g i).m) atTop atTop) (hp : 0 < P) (n : ℕ) : GaussianSites.Fixed ν Q.gridLaw Q.law n where
  grid := Q.grid n
  limit := Q.limit n
  conv := ⟨Q.leading,(W.fixed hm hp n).conv.v,Q.cubic,Q.mass,(W.fixed hm hp n).conv.K⟩
  bounded := by
    obtain ⟨C,hA,hB⟩ := (W.fixed hm hp n).bounded
    exact ⟨max Q.cap C,fun i => (Q.A i).bounded ν (fun l => W.grid l i)
      (Q.grid_mv i) (Q.grid_bound i) Q.pos (hA i),
      Q.B.bounded ν W.limit Q.limit_mv Q.limit_bound Q.pos hB⟩
  grid_action i := ae_of_all _ fun _ => rfl
  limit_action := ae_of_all _ fun _ => rfl

include hm in
theorem lowerData :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (∀ i, (Q.grid n i).LowerData n C) ∧ (Q.limit n).LowerData n C := by
  obtain ⟨K,hK⟩ := Set.finite_range (fun r => M.varianceSlope R (G.x r)) |>.bddAbove
  let c := Coefficients.cap Q.cap
  refine ⟨10*Q.cap*K^2 + c^2/(2*Q.lower),fun n hn => ?_⟩
  have hv (i : ℕ) (r : ι) : |M.gridVariance (g i) n (G.x r)| ≤ K*n :=
    (M.gridVariance_bound (g i) hn _).trans
      (mul_le_mul_of_nonneg_right (hK (Set.mem_range_self r)) (Nat.cast_nonneg _))
  constructor
  · intro i
    refine ⟨Q.lower,Q.cap,c,K,Q.pos,le_rfl,fun t => ⟨(Q.grid_bound i t).1,?_,
      (Q.A i).quad (Q.grid_bound i) Q.pos t⟩⟩
    change |(W.grid n i).v t| ≤ _
    rw [(W.grid_data n i).v]
    exact hv i _
  · refine ⟨Q.lower,Q.cap,c,K,Q.pos,le_rfl,fun t => ⟨(Q.limit_bound t).1,?_,
      Q.B.quad Q.limit_bound Q.pos t⟩⟩
    change |(W.limit n).v t| ≤ _
    rw [(W.limit_data n).v]
    exact le_of_tendsto (M.tendsto_variance hm n _).abs (Eventually.of_forall fun i => hv i _)

end Change
end Ordered.Longitude.Rings.Realizes
end
