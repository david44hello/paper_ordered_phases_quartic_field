-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeImages

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! # Fixed-ring longitude and time limit (rl:limit)

The finite partition function is given in free Gaussian coordinates,
with the full sine determinant and a bare interaction measured relative
to mass one. The continuum partition function uses the infinite product
and the exponential of the limiting interaction. Both periods share one
slice of bare coefficients.

Use `rl_limit_of_rows` for the fixed-ring theorem. Its external inputs are
the Gaussian realizations in `Realization` and `Rings.Realizes`, and
`Rings.Realizes.Inputs` for the two periods. These specify the joint
Gaussian laws of the nested cutoffs, covariance row estimates, the
identification of the full interaction with its cutoff definition, and
Gaussian hypercontractivity. The estimates may depend on the rings and
radius. Use `GaussianSites.Rows.of_L2_L6` for the row condition.

`rl_limit` is the shorter interface when cutoff estimates and weak
convergence have already been supplied. `rl_thermal` passes a finite
thermal bound to the continuum. Starting from a Lebesgue integral also
requires its identification with `latticeZ` in free Gaussian coordinates.
-/

open MeasureTheory

variable {ι : Type*} [Fintype ι] {b R : ℝ}

/-- A grid realization of the Wick interaction under a free probability
law. The degree-four interaction itself must agree almost everywhere. -/
structure Realization {σ : Type*} [Fintype σ] (S : Slice σ) (e : ℝ) (N : ℕ)
    (X : Interaction) where
  field : X.Ω → Fin N → σ → ℝ
  wick : ∀ᵐ z ∂X.μ, X.V z = S.wickAction e (field z)

def latticeZ {σ : Type*} [Fintype σ] (F : ι → Band) (g : Grid b R)
    {S : Slice σ} {N : ℕ} {X : Interaction} (a : ℝ) (U : Realization S g.e N X) : ℝ :=
  (a ^ N * freeGrid F g N) * ∫ z, exp (-S.bareAction g.e (U.field z)) ∂X.μ

def circleZ (F : ι → Band) (P : ℝ) (Y : Interaction) := freeProduct F P * Y.weight

theorem latticeZ_eq {σ : Type*} [Fintype σ] (F : ι → Band) (g : Grid b R)
    {S : Slice σ} {N : ℕ} {X : Interaction} (a : ℝ) (U : Realization S g.e N X) :
    latticeZ F g a U = ((a * exp (S.shift g.e)) ^ N * freeGrid F g N) * X.weight := by
  have he : X.weight = ∫ z, exp (-S.wickAction g.e (U.field z)) ∂X.μ := by
    refine integral_congr_ae ?_
    filter_upwards [U.wick] with z hz
    rw [hz]
  rw [latticeZ, S.bare_expectation, he, mul_pow]
  ring

/-- Exactly the hypotheses on the interaction integrals used for one period. -/
structure LoopLimit (U : ℕ → Interaction) (Y : Interaction) : Prop where
  bounds : ∃ C, (∀ i, (U i).Control C) ∧ Y.Control C
  law : Interaction.CutoffLimit U Y

variable {X X' : ℕ → Interaction} {Y Y' : Interaction}

theorem LoopLimit.of_gaussian {T : Type} [MeasurableSpace T] {ν : Measure T}
    [IsProbabilityMeasure ν] {C : ℝ} (hc : 0 < C)
    (W : ∀ n : ℕ, 1 ≤ n → GaussianSites.Fixed ν X Y n)
    (low : ∀ n hn, (∀ i, ((W n hn).grid i).LowerData n C) ∧ (W n hn).limit.LowerData n C)
    (tail : ∀ i, (X i).ChaosTail C) (tail' : Y.ChaosTail C) : LoopLimit X Y := by
  refine ⟨⟨C,fun i => (tail i).control hc ?_,tail'.control hc ?_⟩,
    GaussianSites.cutoffLimit (ν := ν) (fun n hn => ⟨W n hn⟩)⟩
  · intro n hn
    obtain ⟨_,hgrid,_⟩ := (W n hn).bounded
    exact ((W n hn).grid i).lower hn ((low n hn).1 i) (hgrid i) ((W n hn).grid_action i)
  · intro n hn
    obtain ⟨_,_,hlimit⟩ := (W n hn).bounded
    exact (W n hn).limit.lower hn (low n hn).2 hlimit (W n hn).limit_action

theorem LoopLimit.tendsto_log (h : LoopLimit X Y) :
    Tendsto (fun i => log (X i).weight) atTop (𝓝 (log Y.weight)) := by
  obtain ⟨_,hX,hY⟩ := h.bounds
  exact h.law.tendsto_log_weight hX hY

theorem LoopLimit.positive (h : LoopLimit X Y) :
    (∀ i, 0 < (X i).weight) ∧ 0 < Y.weight := by
  obtain ⟨_,hX,hY⟩ := h.bounds
  exact ⟨fun i => (hX i).weight_pos, hY.weight_pos⟩

variable (F : ι → Band) {g : ℕ → Grid b R}
  {σ : ℕ → Type*} [∀ i, Fintype (σ i)] {S : (i : ℕ) → Slice (σ i)} {a : ℕ → ℝ}

/-- The convergence assertion. The grid size, slice, measure, fields
and normalization per time step can all depend on the mesh index. -/
theorem rl_limit (hm : Tendsto (fun i => (g i).m) atTop atTop) (ha : ∀ i, 0 < a i)
    (U : ∀ i, Realization (S i) (g i).e (g i).N (X i))
    (U' : ∀ i, Realization (S i) (g i).e (2*(g i).N) (X' i))
    (h : LoopLimit X Y) (h' : LoopLimit X' Y') :
    Tendsto (fun i => 2 * log (latticeZ F (g i) (a i) (U i)) -
      log (latticeZ F (g i) (a i) (U' i))) atTop
      (𝓝 (2 * log (circleZ F b Y) - log (circleZ F (2*b) Y'))) := by
  have hb := (g 0).b_pos
  let d (i : ℕ) := a i * exp ((S i).shift (g i).e)
  have hd (i : ℕ) : 0 < d i := mul_pos (ha i) (exp_pos _)
  have hf := tendsto_free_ratio F hm hd
  have hlim := hf.add ((h.tendsto_log.const_mul 2).sub h'.tendsto_log)
  rw [circleZ, circleZ, log_mul (freeProduct_pos F hb).ne' h.positive.2.ne',
    log_mul (freeProduct_pos F (mul_pos two_pos hb)).ne' h'.positive.2.ne',
    show 2 * (log (freeProduct F b) + log Y.weight) -
      (log (freeProduct F (2*b)) + log Y'.weight) =
      (2 * log (freeProduct F b) - log (freeProduct F (2*b))) +
        (2 * log Y.weight - log Y'.weight) by ring]
  refine hlim.congr' (Eventually.of_forall fun i => ?_)
  have h₁ := (g i).hN
  have h₂ := Nat.mul_pos (show 0 < 2 by decide) h₁
  dsimp only
  rw [latticeZ_eq, latticeZ_eq,
    log_mul (mul_pos (pow_pos (hd i) _) (freeGrid_pos F (g i) h₁)).ne' (h.positive.1 i).ne',
    log_mul (mul_pos (pow_pos (hd i) _) (freeGrid_pos F (g i) h₂)).ne' (h'.positive.1 i).ne']
  ring

/-- Only the thermal bound is uniform. The closed interval passes
unchanged through the limit. -/
theorem rl_thermal (hm : Tendsto (fun i => (g i).m) atTop atTop) (ha : ∀ i, 0 < a i)
    (U : ∀ i, Realization (S i) (g i).e (g i).N (X i))
    (U' : ∀ i, Realization (S i) (g i).e (2*(g i).N) (X' i))
    (h : LoopLimit X Y) (h' : LoopLimit X' Y') {C : ℝ}
    (finite : ∀ᶠ i in atTop, 2 * log (latticeZ F (g i) (a i) (U i)) -
      log (latticeZ F (g i) (a i) (U' i)) ∈ Set.Icc 0 (C * 4 * π * R ^ 2)) :
    2 * log (circleZ F b Y) - log (circleZ F (2*b) Y') ∈ Set.Icc 0 (C * 4 * π * R ^ 2) :=
  isClosed_Icc.mem_of_tendsto (rl_limit F hm ha U U' h h') finite

/-! ## Specialization to the fixed meridian and the physical ring weights -/

section FixedRings

variable {T E ρ : Type} [Fintype ρ] [MeasurableSpace T] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Rings T ρ E} {M : Meridian E} {ν : Measure T} [IsProbabilityMeasure ν] {P : ℝ}

/-- One period, starting directly with the Gaussian mode data.
The two remaining inequalities concern the error in the full interaction. -/
theorem LoopLimit.of_rings (hm : Tendsto (fun i => (g i).m) atTop atTop) (hP : 0 < P)
    (W : G.Realizes M ν g P X Y)
    (ht : ∃ C, 0 < C ∧ (∀ i, (X i).ChaosTail C) ∧ Y.ChaosTail C) :
    LoopLimit X Y := by
  obtain ⟨C,hC,hX,hY⟩ := ht
  obtain ⟨D,hD⟩ := G.lowerData M hm
  refine LoopLimit.of_gaussian (C := max C D) (hC.trans_le (le_max_left _ _))
    (fun n _ => W.fixed hm hP n) ?_
    (fun i => (hX i).mono hC (le_max_left _ _)) (hY.mono hC (le_max_left _ _))
  intro n hn
  have h := hD P n hn (W.grid n) (W.limit n) (W.grid_data n) (W.limit_data n)
  exact ⟨fun i => (h.1 i).mono (le_max_right _ _), h.2.mono (le_max_right _ _)⟩

/-- On a common normalized parameter space, double the volume and time
coordinates for the second period. The spatial slice and mass are shared. -/
def Rings.double (G : Rings T ρ E) : Rings T ρ E where
  x := G.x
  w := G.w
  L := G.L
  d := G.d
  ring := G.ring
  time t := 2 * G.time t
  angle := G.angle
  vol := 2 * G.vol
  a := 2 * G.a
  A := 2 * G.A
  ha := mul_pos two_pos G.ha
  coeff i := by
    rw [mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (G.coeff i).1 two_pos.le,
      mul_le_mul_of_nonneg_left (G.coeff i).2 two_pos.le⟩

/-- Fixed-ring limit with the sine determinants, actual line counterterm
and bare action. The coefficient inputs here are identities of Gaussian
representations, plus two degree-four chaos estimates at each period. -/
theorem rl_limit_of_modes (hm : Tendsto (fun i => (g i).m) atTop atTop) (ha : ∀ i, 0 < a i)
    (U : ∀ i, Realization (G.slice M (g i)) (g i).e (g i).N (X i))
    (U' : ∀ i, Realization (G.slice M (g i)) (g i).e (2*(g i).N) (X' i))
    (W : G.Realizes M ν g b X Y) (W' : G.double.Realizes M ν g (2*b) X' Y')
    (ht : ∃ C, 0 < C ∧ (∀ i, (X i).ChaosTail C) ∧ Y.ChaosTail C)
    (ht' : ∃ C, 0 < C ∧ (∀ i, (X' i).ChaosTail C) ∧ Y'.ChaosTail C) :
    Tendsto (fun i => 2 * log (latticeZ M.band (g i) (a i) (U i)) -
      log (latticeZ M.band (g i) (a i) (U' i))) atTop
      (𝓝 (2 * log (circleZ M.band b Y) - log (circleZ M.band (2*b) Y'))) :=
  rl_limit M.band hm ha U U' (.of_rings hm (g 0).b_pos W ht)
    (.of_rings hm (mul_pos two_pos (g 0).b_pos) W' ht')

/-- Entry point with Gaussian representations, covariance row estimates,
cutoff identification and hypercontractivity. The proof passes through
convergence of the exponential expectations on both periods. -/
theorem rl_limit_of_rows (hm : Tendsto (fun i => (g i).m) atTop atTop) (ha : ∀ i, 0 < a i)
    (U : ∀ i, Realization (G.slice M (g i)) (g i).e (g i).N (X i))
    (U' : ∀ i, Realization (G.slice M (g i)) (g i).e (2*(g i).N) (X' i))
    (W : G.Realizes M ν g b X Y) (W' : G.double.Realizes M ν g (2*b) X' Y')
    (h : W.Inputs) (h' : W'.Inputs) :
    Tendsto (fun i => 2 * log (latticeZ M.band (g i) (a i) (U i)) -
      log (latticeZ M.band (g i) (a i) (U' i))) atTop
      (𝓝 (2 * log (circleZ M.band b Y) - log (circleZ M.band (2*b) Y'))) :=
  rl_limit_of_modes hm ha U U' W W'
    ((h.estimates hm (g 0).b_pos).tails hm (g 0).b_pos)
    ((h'.estimates hm (mul_pos two_pos (g 0).b_pos)).tails hm (mul_pos two_pos (g 0).b_pos))

/-- The uniform finite inequality is needed only after taking the
fixed-ring limit. -/
theorem rl_thermal_of_rows (hm : Tendsto (fun i => (g i).m) atTop atTop) (ha : ∀ i, 0 < a i)
    (U : ∀ i, Realization (G.slice M (g i)) (g i).e (g i).N (X i))
    (U' : ∀ i, Realization (G.slice M (g i)) (g i).e (2*(g i).N) (X' i))
    (W : G.Realizes M ν g b X Y) (W' : G.double.Realizes M ν g (2*b) X' Y')
    (h : W.Inputs) (h' : W'.Inputs) {C : ℝ}
    (finite : ∀ᶠ i in atTop, 2 * log (latticeZ M.band (g i) (a i) (U i)) -
      log (latticeZ M.band (g i) (a i) (U' i)) ∈ Set.Icc 0 (C * 4 * π * R ^ 2)) :
    2 * log (circleZ M.band b Y) - log (circleZ M.band (2*b) Y') ∈ Set.Icc 0 (C * 4 * π * R ^ 2) :=
  isClosed_Icc.mem_of_tendsto (rl_limit_of_rows hm ha U U' W W' h h') finite

end FixedRings

end Ordered.Longitude
