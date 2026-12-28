-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Thermal.ProductGraph
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section

namespace Ordered.TimeWalk

open Filter Topology Finset Real

/-! ## Heat flow on the time cycle

The generator counts both edges even if the two neighbors agree.
The transition density is taken relative to mass ε at each site.
-/

open Thermal

variable {N : ℕ} [NeZero N] {ε : ℝ}

/-- The generator of the two independent directions, each of rate ε⁻². -/
def generator (N : ℕ) [NeZero N] (ε : ℝ) : (ZMod N → ℝ) →L[ℝ] (ZMod N → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f x => (f (x+1) + f (x-1) - 2*f x) / ε^2
    map_add' := by intros; ext x; simp only [Pi.add_apply]; ring
    map_smul' := by intros; ext x; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring
  }

theorem generator_apply (ε : ℝ) (f : ZMod N → ℝ) (x : ZMod N) :
    generator N ε f x = (f (x+1) + f (x-1) - 2*f x) / ε^2 := rfl

theorem generator_eq (ε : ℝ) (f : ZMod N → ℝ) (x : ZMod N) :
    generator N ε f x = -matAct (timeLapMat N ε) f x := by
  rw [generator_apply]
  unfold matAct timeLapMat
  simp only [div_mul_eq_mul_div, sub_mul, ite_mul, zero_mul, one_mul,
    ← sum_div, sum_sub_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

def flow (ε s : ℝ) := NormedSpace.exp (s • generator N ε)

def spike (ε : ℝ) (y x : ZMod N) := if x = y then ε⁻¹ else 0

def heat (ε s : ℝ) (x y : ZMod N) := flow ε s (spike ε y) x

def Evolves (ε : ℝ) (u : ℝ → ZMod N → ℝ) : Prop :=
  ∀ s x, HasDerivAt (fun r => u r x) (generator N ε (u s) x) s

theorem flow_zero (ε : ℝ) (f : ZMod N → ℝ) : flow ε 0 f = f := by simp [flow]

theorem flow_evolves (ε : ℝ) (f : ZMod N → ℝ) : Evolves ε (fun s => flow ε s f) := by
  intro s x
  have hd := (hasDerivAt_exp_smul_const' (generator N ε) s).clm_apply (hasDerivAt_const s f)
  rw [map_zero, add_zero] at hd
  exact hasDerivAt_pi.mp hd x

theorem heat_zero (ε : ℝ) (x y : ZMod N) :
    heat ε 0 x y = if x = y then ε⁻¹ else 0 := by rw [heat, flow_zero, spike]

theorem heat_evolves (ε : ℝ) (y : ZMod N) :
    Evolves ε (fun s x => heat ε s x y) := flow_evolves ε _

theorem heat_deriv (ε : ℝ) (x y : ZMod N) (s : ℝ) :
    HasDerivAt (fun r => heat ε r x y)
      (-matAct (timeLapMat N ε) (fun u => heat ε s u y) x) s := by
  rw [← generator_eq]
  exact heat_evolves ε y s x

/-- Left derivative at a maximum over a closed time interval. -/
theorem slope_at_max {u t : ℝ} {f : ℝ → ℝ} {d : ℝ}
    (hu : 0 < u) (hut : u ≤ t) (h : ∀ s ∈ Set.Icc (0:ℝ) t, f s ≤ f u)
    (hd : HasDerivAt f d u) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu)] with s hs h₀
  change s < u at hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h s ⟨le_of_lt h₀, hs.le.trans hut⟩))
    (sub_nonpos.mpr hs.le)

/-- Comparison for possibly inhomogeneous supersolutions. -/
theorem supersolution {u : ℝ → ZMod N → ℝ}
    (h₀ : ∀ i, 0 ≤ u 0 i)
    (hd : ∀ s i, ∃ d, HasDerivAt (fun r => u r i) d s ∧ generator N ε (u s) i ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (x : ZMod N) : 0 ≤ u t x := by
  obtain rfl|ht := ht.eq_or_lt
  · exact h₀ x
  by_contra! hn
  let a := -u t x / (2*t)
  have ha : 0 < a := div_pos (by linarith) (by positivity)
  let f (i : ZMod N) (s : ℝ) := -u s i - a*s
  choose d hder hle using hd
  have df (i : ZMod N) (s : ℝ) : HasDerivAt (f i) (-d s i - a) s := by
    simpa [f] using! (hder s i).neg.sub ((hasDerivAt_id' s).const_mul a)
  have hmax (i : ZMod N) : ∃ b ∈ Set.Icc 0 t, IsMaxOn (f i) (Set.Icc 0 t) b :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht.le)
      (continuous_iff_continuousAt.mpr fun s => (df i s).continuousAt).continuousOn
  choose b hb hmb using hmax
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => f j (b j)) ⟨x,mem_univ x⟩
  have hh (j : ZMod N) (s : ℝ) (hs : s ∈ Set.Icc 0 t) : f j s ≤ f i (b i) :=
    (hmb j hs).trans (hi j (mem_univ j))
  have hf : 0 < f x t := by
    have he : a*t = -u t x/2 := by unfold a; field_simp
    unfold f
    linarith
  have hp := hf.trans_le (hh x t (Set.right_mem_Icc.mpr ht.le))
  have hu : 0 < b i := by
    rcases (hb i).1.eq_or_lt with hz|hz
    · rw [← hz] at hp
      simp [f] at hp
      linarith [h₀ i]
    · exact hz
  have hmin (j : ZMod N) : u (b i) i ≤ u (b i) j := by
    have hm := hh j _ (hb i)
    unfold f at hm
    linarith
  have hg : 0 ≤ generator N ε (u (b i)) i := by
    rw [generator_apply]
    exact div_nonneg (by linarith [hmin (i+1),hmin (i-1)]) (sq_nonneg _)
  have hs := slope_at_max (f := f i) hu (hb i).2 (hh i) (df i _)
  linarith [hle (b i) i]

theorem flow_nonneg (ε : ℝ) {f : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x)
    {s : ℝ} (hs : 0 ≤ s) (x : ZMod N) : 0 ≤ flow ε s f x :=
  supersolution (ε := ε) (u := fun t => flow ε t f)
    (fun i => by rw [flow_zero]; exact hf i)
    (fun t i => ⟨_,flow_evolves ε f t i, le_rfl⟩) hs x

theorem heat_nonneg (he : 0 < ε) {s : ℝ} (hs : 0 ≤ s) (x y : ZMod N) :
    0 ≤ heat ε s x y :=
  flow_nonneg ε (f := spike ε y) (fun i => by unfold spike; split <;> positivity) hs x

section Duality

variable {u v : ℝ → ZMod N → ℝ}

/-- Discrete integration by parts for the generator. -/
theorem generator_symmetric (hN : 2 ≤ N) (ε : ℝ) (f g : ZMod N → ℝ) :
    (∑ i, ε * generator N ε f i * g i) = ∑ i, ε * f i * generator N ε g i := by
  have h := (timeLapMat_is_GraphLaplacian (ε := ε) hN).self_adjoint f g
  unfold wInner at h
  simp only [generator_eq, mul_neg, neg_mul, sum_neg_distrib]
  exact congrArg Neg.neg h.symm

theorem Evolves.pair (hu : Evolves ε u) (hv : Evolves ε v) (hN : 2 ≤ N)
    (t s : ℝ) : (∑ i, ε * u s i * v (t-s) i) = ∑ i, ε * u 0 i * v t i := by
  let F (r : ℝ) := ∑ i, ε * u r i * v (t-r) i
  have hd (r : ℝ) : HasDerivAt F 0 r := by
    have hh (i : ZMod N) : HasDerivAt (fun a => v (t-a) i)
        (-generator N ε (v (t-r)) i) r := by
      simpa [Function.comp_def] using!
        (hv (t-r) i).comp r ((hasDerivAt_id' r).const_sub t)
    have he : (∑ i, (ε * generator N ε (u r) i * v (t-r) i +
        ε * u r i * -generator N ε (v (t-r)) i)) = 0 := by
      simp only [mul_neg, ← sub_eq_add_neg, sum_sub_distrib, generator_symmetric hN, sub_self]
    rw [← he]
    exact HasDerivAt.fun_sum fun i _ => ((hu r i).const_mul ε).mul (hh i)
  have hc := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) s 0
  simpa only [F, sub_zero] using hc

theorem spike_left (he : 0 < ε) (x : ZMod N) (f : ZMod N → ℝ) :
    (∑ i, ε * spike ε x i * f i) = f x := by
  simp [spike, mul_ite, ite_mul, he.ne']

theorem spike_right (he : 0 < ε) (x : ZMod N) (f : ZMod N → ℝ) :
    (∑ i, ε * f i * spike ε x i) = f x := by
  simp only [spike, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  field_simp

theorem heat_symm (hN : 2 ≤ N) (he : 0 < ε) (s : ℝ) (x y : ZMod N) :
    heat ε s x y = heat ε s y x := by
  have h := (heat_evolves ε y).pair (heat_evolves ε x) hN s s
  simp only [sub_self, heat, flow_zero] at h
  rw [spike_right he, spike_left he] at h
  exact h

theorem Evolves.repr (hu : Evolves ε u) (hN : 2 ≤ N) (he : 0 < ε)
    (t : ℝ) (x : ZMod N) : u t x = ∑ i, ε * heat ε t x i * u 0 i := by
  have h := hu.pair (heat_evolves ε x) hN t t
  simp only [sub_self, heat, flow_zero] at h
  rw [spike_right he] at h
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  change ε * u 0 i * heat ε t i x = _
  rw [heat_symm hN he t i x]
  ring

theorem Evolves.unique (hu : Evolves ε u) (hv : Evolves ε v) (hN : 2 ≤ N)
    (he : 0 < ε) (h : ∀ i, u 0 i = v 0 i) (s : ℝ) (x : ZMod N) :
    u s x = v s x := by
  rw [hu.repr hN he, hv.repr hN he, funext h]

theorem flow_repr (hN : 2 ≤ N) (he : 0 < ε) (s : ℝ) (f : ZMod N → ℝ) (x : ZMod N) :
    flow ε s f x = ∑ i, ε * heat ε s x i * f i := by
  simpa only [flow_zero] using (flow_evolves ε f).repr hN he s x

theorem markov (hN : 2 ≤ N) (he : 0 < ε) (s : ℝ) (x : ZMod N) :
    ∑ y, ε * heat ε s x y = 1 := by
  have h : Evolves (N := N) ε (fun _ _ => (1:ℝ)) := by
    intro r i
    rw [generator_apply, show (1:ℝ) + 1 - 2*1 = 0 by norm_num, zero_div]
    exact hasDerivAt_const _ _
  simpa using (h.repr hN he s x).symm

theorem semigroup (hN : 2 ≤ N) (he : 0 < ε) (s t : ℝ) (x y : ZMod N) :
    ∑ z, ε * heat ε s x z * heat ε t z y = heat ε (s+t) x y := by
  have hu : Evolves ε (fun r i => heat ε (r+t) i y) := by
    intro r i
    simpa [Function.comp_def] using!
      (heat_evolves ε y (r+t) i).comp r ((hasDerivAt_id' r).add_const t)
  simpa only [zero_add] using (hu.repr hN he s x).symm

theorem trans_inv (hN : 2 ≤ N) (he : 0 < ε) (s : ℝ) (x y : ZMod N) :
    heat ε s x y = heat ε s 0 (y-x) := by
  have hu : Evolves ε (fun r i => heat ε r (x+i) y) := by
    intro r i
    simpa only [generator_apply, ← add_assoc x i, ← add_sub_assoc x i]
      using! heat_evolves ε y r (x+i)
  have h₀ (i : ZMod N) : heat ε 0 (x+i) y = heat ε 0 i (y-x) := by
    simp only [heat_zero, eq_sub_iff_add_eq, add_comm x i]
  simpa using hu.unique (heat_evolves ε (y-x)) hN he h₀ s 0

end Duality

/-- A zero at positive time would propagate to both neighboring sites
by the differential equation, contradicting conservation. -/
theorem heat_pos (hN : 2 ≤ N) (he : 0 < ε) {s : ℝ} (hs : 0 < s) (x y : ZMod N) :
    0 < heat ε s x y := by
  have hz (z : ZMod N) (h : heat ε s z y = 0) : heat ε s (z+1) y = 0 := by
    have hm : IsLocalMin (fun r => heat ε r z y) s := by
      filter_upwards [lt_mem_nhds hs] with r hr
      exact h.trans_le (heat_nonneg he hr.le z y)
    have hd := hm.hasDerivAt_eq_zero (heat_evolves ε y s z)
    simp only [generator_apply, h, mul_zero, sub_zero, div_eq_zero_iff,
      ne_of_gt (sq_pos_of_pos he), or_false] at hd
    linarith [heat_nonneg he hs.le (z+1) y, heat_nonneg he hs.le (z-1) y]
  by_contra! hn
  have hi : ∀ k : ℕ, heat ε s (x+(k:ZMod N)) y = 0 := by
    intro k
    induction k with
    | zero => simpa using (le_antisymm hn (heat_nonneg he hs.le x y))
    | succ k ih => simpa only [Nat.cast_succ, ← add_assoc] using hz _ ih
  have ha (z : ZMod N) : heat ε s y z = 0 := by
    rw [heat_symm hN he]
    simpa using hi (z-x).val
  have hm := markov hN he s y
  simp [ha] at hm

end Ordered.TimeWalk
