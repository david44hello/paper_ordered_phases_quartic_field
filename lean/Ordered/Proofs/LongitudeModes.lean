-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeFourier
public import Ordered.Proofs.LongitudeCutoff
public import Ordered.Proofs.LongitudeCube

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Matching the Gaussian data to the fixed-ring modes

The longitude cutoff is `|k| ≤ 16^n`, intersected with the basic set
on the grid. A cutoff beyond the highest grid frequency is allowed.
-/

open MeasureTheory Module

def low (n : ℕ) := basic (2 * 16^n + 1)

theorem mem_low {k : ℤ} {n : ℕ} : k ∈ low n ↔ |k| ≤ ((16:ℕ)^n : ℕ) := by
  rw [low, mem_basic, abs_le]
  omega

private theorem harmonic_step (n : ℕ) :
    (∑ k ∈ low (n+1) \ low n, 1 / Cube.width k) ≤ 33 := by
  have h (k : ℤ) (hk : k ∈ low (n+1) \ low n) : 1 / Cube.width k ≤ 1 / (16:ℝ)^n := by
    have hk' := (mem_sdiff.mp hk).2
    rw [mem_low, not_le] at hk'
    have h₁ : (16:ℝ)^n < |(k:ℝ)| := by exact_mod_cast hk'
    exact one_div_le_one_div_of_le (by positivity) (by unfold Cube.width; linarith)
  apply (sum_le_sum h).trans
  rw [sum_const, nsmul_eq_mul]
  have hc := card_le_card (sdiff_subset (s := low (n+1)) (t := low n))
  rw [low, card_basic] at hc
  have hc' : (#(low (n+1) \ low n) : ℝ) ≤ 2 * (16:ℝ) ^ (n+1) + 1 := by
    exact_mod_cast hc
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  rw [pow_succ] at hc'
  linarith [one_le_pow₀ (show (1:ℝ) ≤ 16 by norm_num) (n := n)]

theorem harmonic_low (n : ℕ) :
    (∑ k ∈ low n, 1 / Cube.width k) ≤ 3 + 33 * n := by
  induction n with
  | zero =>
    refine (sum_le_sum (s := low 0) (fun k _ =>
      div_le_one_of_le₀ (by unfold Cube.width; simp : 1 ≤ Cube.width k)
        (Cube.width_pos k).le)).trans ?_
    rw [sum_const, low, card_basic]
    norm_num
  | succ n ih =>
    have hs : low n ⊆ low (n+1) := by
      intro k hk
      rw [mem_low] at hk ⊢
      refine hk.trans ?_
      exact_mod_cast Nat.pow_le_pow_right (show 0 < 16 by decide) (Nat.le_succ n)
    rw [← sum_sdiff hs]
    push_cast
    linarith [harmonic_step n]

namespace Meridian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Meridian E) {b R : ℝ}

def gridLoop (g : Grid b R) (P : ℝ) (k : ℤ) (t : ℝ) (x y : E) :=
  M.entry (wave g.m k) (fun i => loop ((M.band i).rate g k)
    (amplitude g.e ((M.band i).freq (wave g.m k))) P t) x y

def contLoop (P : ℝ) (k : ℤ) (t : ℝ) (x y : E) :=
  M.entry |(k : ℝ)| (fun i => loop ((M.band i).freq |(k:ℝ)|)
    (2 * (M.band i).freq |(k:ℝ)|) P t) x y

theorem tendsto_loop {g : ℕ → Grid b R} (hm : Tendsto (fun i => (g i).m) atTop atTop)
    {P : ℝ} (hP : 0 < P) (k : ℤ) {t : ℕ → ℝ} {u : ℝ}
    (ht : Tendsto t atTop (𝓝 u)) (x y : E) :
    Tendsto (fun i => M.gridLoop (g i) P k (t i) x y) atTop (𝓝 (M.contLoop P k u x y)) := by
  unfold gridLoop contLoop
  refine M.tendsto_entry (tendsto_wave hm k) (fun i => (M.band i).tendsto_loop hm k ht hP)
    ?_ x y
  intro i j h
  simp only [band, h]

def gridVariance (g : Grid b R) (n : ℕ) (x : E) :=
  ∑ k ∈ low n, if k ∈ basic g.m then M.gridLine g k 0 x x else 0

def contVariance (n : ℕ) (x : E) := ∑ k ∈ low n, M.contLine k 0 x x

def gridCov (g : Grid b R) (P : ℝ) (n : ℕ) (t θ : ℝ) (x y : E) :=
  ∑ k ∈ low n, if k ∈ basic g.m then cos (k * θ) * M.gridLoop g P k |t| x y else 0

def contCov (P : ℝ) (n : ℕ) (t θ : ℝ) (x y : E) :=
  ∑ k ∈ low n, cos (k * θ) * M.contLoop P k |t| x y

theorem tendsto_variance {g : ℕ → Grid b R} (hm : Tendsto (fun i => (g i).m) atTop atTop)
    (n : ℕ) (x : E) :
    Tendsto (fun i => M.gridVariance (g i) n x) atTop (𝓝 (M.contVariance n x)) := by
  refine tendsto_finsetSum _ fun k _ => ?_
  exact (M.tendsto_line hm k tendsto_const_nhds x x).congr'
    ((eventually_basic hm k).mono fun i hi => (ite_eq_left hi).symm)

theorem tendsto_cov {g : ℕ → Grid b R} (hm : Tendsto (fun i => (g i).m) atTop atTop)
    {P : ℝ} (hP : 0 < P) (n : ℕ) {t θ : ℕ → ℝ} {u v : ℝ}
    (ht : Tendsto t atTop (𝓝 u)) (hθ : Tendsto θ atTop (𝓝 v)) (x y : E) :
    Tendsto (fun i => M.gridCov (g i) P n (t i) (θ i) x y) atTop
      (𝓝 (M.contCov P n u v x y)) := by
  refine tendsto_finsetSum _ fun k _ => ?_
  exact ((continuous_cos.continuousAt.tendsto.comp (hθ.const_mul (k:ℝ))).mul
    (M.tendsto_loop hm hP k ht.abs x y)).congr'
    ((eventually_basic hm k).mono fun i hi => (ite_eq_left hi).symm)

def varianceSlope (R : ℝ) (x : E) :=
  ((finrank ℝ E : ℝ) * ‖x‖ * ‖x‖ / (2 * M.decay R)) * 36

theorem gridVariance_bound (g : Grid b R) {n : ℕ} (hn : 1 ≤ n) (x : E) :
    |M.gridVariance g n x| ≤ M.varianceSlope R x * (n:ℝ) := by
  let H := (finrank ℝ E : ℝ) * ‖x‖ * ‖x‖ / (2 * M.decay R)
  have hs := M.decay_pos g.R_pos
  have hH : 0 ≤ H := by unfold H; positivity
  rw [gridVariance, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g := fun k => H * (1 / Cube.width k))
    (fun k _ => ?_)) ?_)
  · split
    next hk =>
      simpa [H, div_eq_mul_inv] using M.sharp_line_bound g hk 0 x x
    · rw [norm_zero]
      exact mul_nonneg hH (one_div_nonneg.mpr (Cube.width_pos _).le)
  · rw [← mul_sum]
    change H * _ ≤ H * 36 * n
    rw [mul_assoc H 36]
    exact mul_le_mul_of_nonneg_left (by
      linarith [harmonic_low n, show (1:ℝ) ≤ n by exact_mod_cast hn]) hH

end Meridian

/-! ## Deterministic data for a ring realization -/

/-- The coordinates `x` contain inverse square roots of `2π w_i`.
`vol` converts normalized spacetime measure to physical volume. -/
structure Rings (T ι E : Type) where
  x : ι → E
  w : ι → ℝ
  L : ι → ℝ
  d : ι → ℝ
  ring : T → ι
  time : T → ℝ
  angle : T → ℝ
  vol : ℝ
  a : ℝ
  A : ℝ
  ha : 0 < a
  coeff : ∀ i, vol * L i ∈ Set.Icc a A

namespace Rings

variable {T ι E : Type} [MeasurableSpace T] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b R : ℝ} (G : Rings T ι E) (M : Meridian E)

/-- The free covariance is sampled on the same cells as the interaction.
Time lags are representative differences on the interval of length `P`. -/
structure OnGrid (g : Grid b R) (P : ℝ) (n : ℕ) {X : Interaction}
    (F : GaussianSites T X) : Prop where
  L : ∀ t, F.L t = G.vol * G.L (G.ring t)
  d : ∀ t, F.d t = G.vol * G.d (G.ring t)
  v : ∀ t, F.v t = M.gridVariance g n (G.x (G.ring t))
  J : ∀ t, F.J t = M.gridJ g G.x G.w G.L (G.ring t)
  K : ∀ t s, F.K t s = M.gridCov g P n
    (Cube.cell g.e (G.time t) - Cube.cell g.e (G.time s))
    (Cube.cell (2*π/g.m) (G.angle t) - Cube.cell (2*π/g.m) (G.angle s))
    (G.x (G.ring t)) (G.x (G.ring s))

structure OnCircle (P : ℝ) (n : ℕ) {X : Interaction} (F : GaussianSites T X) : Prop where
  L : ∀ t, F.L t = G.vol * G.L (G.ring t)
  d : ∀ t, F.d t = G.vol * G.d (G.ring t)
  v : ∀ t, F.v t = M.contVariance n (G.x (G.ring t))
  J : ∀ t, F.J t = M.contJ G.x G.w G.L (G.ring t)
  K : ∀ t s, F.K t s = M.contCov P n (G.time t - G.time s) (G.angle t - G.angle s)
    (G.x (G.ring t)) (G.x (G.ring s))

variable {G M} {U : ℕ → Interaction} {Y : Interaction} {g : ℕ → Grid b R}
  {P : ℝ} {n : ℕ} {F : ∀ i, GaussianSites T (U i)} {D : GaussianSites T Y}

theorem converges (hm : Tendsto (fun i => (g i).m) atTop atTop) (hP : 0 < P)
    (hf : ∀ i, G.OnGrid M (g i) P n (F i)) (hd : G.OnCircle M P n D) :
    GaussianSites.Converges F D := by
  have ht (t : ℝ) := Cube.tendsto_cell (fun i => (g i).he) (Grid.tendsto_e hm) t
  have hδ : Tendsto (fun i => 2 * π / ((g i).m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  have hθ (θ : ℝ) := Cube.tendsto_cell (fun i => div_pos (mul_pos two_pos pi_pos)
    (Nat.cast_pos.mpr (g i).hm)) hδ θ
  constructor
  · intro t
    simp_rw [(hf _).L, hd.L]
    exact tendsto_const_nhds
  · intro t
    simp_rw [(hf _).v, hd.v]
    exact M.tendsto_variance hm n _
  · intro t
    simp_rw [(hf _).J, hd.J]
    exact M.tendsto_J hm _ _ _ _
  · intro t
    simp_rw [(hf _).d, hd.d]
    exact tendsto_const_nhds
  · intro t s
    simp_rw [(hf _).K, hd.K]
    exact M.tendsto_cov hm hP n ((ht _).sub (ht _)) ((hθ _).sub (hθ _)) _ _

private theorem finite_bound {f : ℕ → ι → ℝ} {z : ι → ℝ}
    (h : ∀ r, Tendsto (fun i => f i r) atTop (𝓝 (z r))) :
    ∃ C : ℝ, (∀ i r, |f i r| ≤ C) ∧ ∀ r, |z r| ≤ C := by
  have ht := tendsto_finsetSum univ fun r _ => (h r).abs
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  have hh (i : ℕ) (r : ι) : |f i r| ≤ C :=
    (single_le_sum (f := fun j => |f i j|) (fun j _ => abs_nonneg _) (mem_univ r)).trans
      (hC (Set.mem_range_self i))
  exact ⟨C,hh,fun r => le_of_tendsto (h r).abs (Eventually.of_forall fun i => hh i r)⟩

theorem bounded (hm : Tendsto (fun i => (g i).m) atTop atTop) (hP : 0 < P)
    (hf : ∀ i, G.OnGrid M (g i) P n (F i)) (hd : G.OnCircle M P n D) :
    ∃ C, (∀ i, (F i).dataBound C) ∧ D.dataBound C := by
  obtain ⟨V,hv,hv'⟩ := finite_bound (f := fun i r => M.gridVariance (g i) n (G.x r))
    (fun r => M.tendsto_variance hm n (G.x r))
  obtain ⟨J,hj,hj'⟩ := finite_bound (f := fun i => M.gridJ (g i) G.x G.w G.L)
    (fun r => M.tendsto_J hm G.x G.w G.L r)
  obtain ⟨K,hk,hk'⟩ := finite_bound
    (f := fun i r => M.gridCov (g i) P n 0 0 (G.x r) (G.x r))
    (fun r => M.tendsto_cov hm hP n tendsto_const_nhds tendsto_const_nhds (G.x r) (G.x r))
  obtain ⟨L,hL⟩ := Set.finite_range (fun r => |G.vol * G.L r|) |>.bddAbove
  obtain ⟨d,hD⟩ := Set.finite_range (fun r => |G.vol * G.d r|) |>.bddAbove
  refine ⟨max L (max V (max J (max d K))), fun i t => ?_, fun t => ?_⟩
  · rw [(hf i).L, (hf i).v, (hf i).J, (hf i).d, (hf i).K, sub_self, sub_self]
    exact ⟨le_max_of_le_left (hL (Set.mem_range_self _)),
      le_max_of_le_right (le_max_of_le_left (hv i _)),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (hj i _))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_left (hD (Set.mem_range_self _))))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (hk i _))))⟩
  · rw [hd.L, hd.v, hd.J, hd.d, hd.K, sub_self, sub_self]
    exact ⟨le_max_of_le_left (hL (Set.mem_range_self _)),
      le_max_of_le_right (le_max_of_le_left (hv' _)),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (hj' _))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_left (hD (Set.mem_range_self _))))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (hk' _))))⟩

/-- One lower bound for every positive cutoff and all grids. -/
theorem lowerData (G : Rings T ι E) (M : Meridian E)
    (hm : Tendsto (fun i => (g i).m) atTop atTop) :
    ∃ C : ℝ, ∀ (P : ℝ) (n : ℕ), 1 ≤ n →
      ∀ {U : ℕ → Interaction} {Y : Interaction} (F : ∀ i, GaussianSites T (U i))
        (D : GaussianSites T Y), (∀ i, G.OnGrid M (g i) P n (F i)) → G.OnCircle M P n D →
      (∀ i, (F i).LowerData n C) ∧ D.LowerData n C := by
  obtain ⟨K,hK⟩ := Set.finite_range (fun r => M.varianceSlope R (G.x r)) |>.bddAbove
  have hq (r : ι) : Tendsto (fun i =>
      quadratic (G.vol * G.L r) (M.gridJ (g i) G.x G.w G.L r) (G.vol * G.d r))
      atTop (𝓝 (quadratic (G.vol * G.L r) (M.contJ G.x G.w G.L r) (G.vol * G.d r))) :=
    ((M.tendsto_J hm G.x G.w G.L r).const_mul _).add tendsto_const_nhds
  obtain ⟨B,hB,hB'⟩ := finite_bound hq
  refine ⟨10 * G.A * K ^ 2 + B ^ 2 / (2 * G.a), fun P n hn U Y F D hf hd => ?_⟩
  have hv (i : ℕ) (r : ι) : |M.gridVariance (g i) n (G.x r)| ≤ K * n :=
    (M.gridVariance_bound (g i) hn (G.x r)).trans
      (mul_le_mul_of_nonneg_right (hK (Set.mem_range_self r)) (Nat.cast_nonneg _))
  constructor
  · intro i
    refine ⟨G.a,G.A,B,K,G.ha,le_rfl,fun t => ?_⟩
    rw [(hf i).L, (hf i).v, (hf i).J, (hf i).d]
    exact ⟨G.coeff _,hv i _,hB i _⟩
  · refine ⟨G.a,G.A,B,K,G.ha,le_rfl,fun t => ?_⟩
    rw [hd.L, hd.v, hd.J, hd.d]
    exact ⟨G.coeff _,le_of_tendsto (M.tendsto_variance hm n _).abs
      (Eventually.of_forall fun i => hv i _), hB' _⟩

end Rings

namespace Rings

variable {T ι E : Type} [MeasurableSpace T] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b R P : ℝ} (G : Rings T ι E) (M : Meridian E)

/-- Coordinates for a single spatial slice of the full grid. -/
def slice (g : Grid b R) : Slice (ι × Fin g.m) where
  weight r := G.w r.1 * (2 * π / g.m)
  L r := G.L r.1
  d r := G.d r.1
  v r := ∑ k ∈ basic g.m, M.gridLine g k 0 (G.x r.1) (G.x r.1)
  J r := M.gridJ g G.x G.w G.L r.1

/-- Gaussian representation of the approximations. There are no limits
or estimates in these fields. The `grid_action` and `limit_action` fields
use the normalized parameter measure `ν`. -/
structure Realizes (ν : Measure T) (g : ℕ → Grid b R) (P : ℝ)
    (U : ℕ → Interaction) (Y : Interaction) where
  grid : ℕ → ∀ i, GaussianSites T (U i)
  limit : ℕ → GaussianSites T Y
  grid_data : ∀ n i, G.OnGrid M (g i) P n (grid n i)
  limit_data : ∀ n, G.OnCircle M P n (limit n)
  grid_action : ∀ n i, (U i).cut n =ᵐ[(U i).μ] (grid n i).action ν
  limit_action : ∀ n, Y.cut n =ᵐ[Y.μ] (limit n).action ν

variable {G M} {ν : Measure T} {U : ℕ → Interaction} {Y : Interaction} {g : ℕ → Grid b R}

def Realizes.fixed (W : G.Realizes M ν g P U Y)
    (hm : Tendsto (fun i => (g i).m) atTop atTop) (hP : 0 < P) (n : ℕ) :
    GaussianSites.Fixed ν U Y n where
  grid := W.grid n
  limit := W.limit n
  conv := converges hm hP (W.grid_data n) (W.limit_data n)
  bounded := bounded hm hP (W.grid_data n) (W.limit_data n)
  grid_action := W.grid_action n
  limit_action := W.limit_action n

end Rings

theorem Interaction.ChaosTail.mono {X : Interaction} {C D : ℝ}
    (h : X.ChaosTail C) (hC : 0 < C) (hD : C ≤ D) : X.ChaosTail D := by
  refine ⟨fun n hn => (h.variance n hn).trans ?_, h.hypercontractive⟩
  gcongr

theorem GaussianSites.LowerData.mono {T : Type} [MeasurableSpace T] {X : Interaction}
    {F : GaussianSites T X} {n : ℕ} {C D : ℝ}
    (h : F.LowerData n C) (hD : C ≤ D) : F.LowerData n D := by
  obtain ⟨a,A,B,K,ha,hC,hF⟩ := h
  exact ⟨a,A,B,K,ha,hC.trans hD,hF⟩

end Ordered.Longitude
