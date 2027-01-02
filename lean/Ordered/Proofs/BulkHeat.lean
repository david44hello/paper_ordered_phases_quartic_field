-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkMoment
public import Ordered.Proofs.ScaleHeat

/-! Recover the local diagonal estimate from the heat blocks already used in
Sections 14–15. At radii below h the total row estimate and the volume h³
of the observed site give a summable bound, without Fourier inversion. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk

variable {n : ℕ} {a d e : ℝ} {f : ℕ → ℝ}

theorem mesh_radius (n : ℕ) : Scale.radius (n+1) = mesh n := by
  simp only [Scale.radius,mesh,one_div]

/-- Only the on-diagonal consequences of the heat estimates are needed. -/
theorem dyadic_diagonal (hd : 0 ≤ d) (hs : HasSum f a)
    (hsup : ∀ k, f k ≤ d / Scale.radius k)
    (hrow : ∀ k, mesh n ^ 3 * f k ≤ d * Scale.radius k ^ 2) :
    a ≤ (7/3*d) / mesh n := by
  have hp := mesh_pos n
  have hpre := Scale.prefix_bound hd hsup (n+1)
  rw [Scale.prefixSum,mesh_radius] at hpre
  have htail := (hasSum_nat_add_iff' (n+1)).mpr hs
  have hgeom := (hasSum_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num)).mul_left
    (d / mesh n)
  have hle (k : ℕ) : f (k+(n+1)) ≤ (d / mesh n) * (1/4:ℝ)^k := by
    have he : Scale.radius (k+(n+1)) = Scale.radius k * mesh n := by
      rw [← mesh_radius,Scale.radius,Scale.radius,Scale.radius,pow_add]
    have hh := hrow (k+(n+1))
    rw [he, mul_pow,Scale.radius,← pow_mul, Nat.mul_comm k 2,pow_mul,
      show (1/2:ℝ)^2 = 1/4 by norm_num] at hh
    apply le_of_mul_le_mul_left _ (pow_pos hp 3)
    exact hh.trans_eq (by field_simp)
  have h := hasSum_le hle htail hgeom
  norm_num at h
  rw [mul_div_assoc]
  linarith only [h,hpre]

theorem free_diagonal {ι : Type} [Fintype ι] {g : Scale.Graph ι}
    (heat : g.HeatBlocks d) {i : ι} (hw : g.w i = mesh n ^ 3) :
    g.C i i ≤ (7/3*d) / mesh n := by
  refine dyadic_diagonal heat.sizes.nonneg (heat.sumC i i) (fun k => heat.sup k i i) ?_
  intro k
  rw [← hw]
  exact (Finset.single_le_sum (f := fun j => g.w j * heat.C₁ k i j)
    (fun j _ => mul_nonneg (heat.sizes.weight j) (heat.nonneg k i j))
    (Finset.mem_univ i)).trans (heat.row k i)

variable {p : Parameters} {R : ℝ} {D : Finset Site}

/-- The local diagonal part of (sc:pair), for the same graph as the
probability law. No off-diagonal estimates on the interacting pair enter. -/
def Graph.PairBound (g : Graph p n D) (C : g.I → g.I → ℝ) (e : ℝ) : Prop :=
  ∀ i, g.localSite i → |(∫ φ, φ i * φ i ∂g.law.toMeasure) - C i i| ≤ e

theorem Graph.diagonal_of_heat (g : Graph p n D) {ref : Scale.Graph g.I}
    (heat : ref.HeatBlocks d) (weight : ∀ i, g.localSite i → ref.w i = mesh n ^ 3)
    (pair : g.PairBound ref.C e) :
    g.Diagonal (7/3*d + |e|) := by
  intro i hi
  have hp := mesh_pos n
  have hh : mesh n ≤ 1 := by rw [← mesh_radius]; exact Scale.radius_le_one _
  have hfree := free_diagonal heat (weight i hi)
  have he : e ≤ |e| / mesh n :=
    (le_abs_self e).trans ((le_div_iff₀ hp).mpr (mul_le_of_le_one_right (abs_nonneg _) hh))
  simp_rw [sq]
  rw [add_div]
  linarith only [hfree,he,(abs_le.mp (pair i hi)).2]

/-- A sufficient form of the graph input with the free and interacting
estimates separated. Both constants may depend on the fixed R. -/
theorem Sequence.diagonal_of_heat (a : Sequence p R)
    (h : ∀ᶠ j in atTop,
      let g := a.graph j
      g.Ferromagnetic ∧ ∃ ref : Scale.Graph g.I, Nonempty (ref.HeatBlocks d) ∧
        (∀ i, g.localSite i → ref.w i = mesh (a.index j) ^ 3) ∧ g.PairBound ref.C e) :
    a.Diagonal := by
  refine ⟨7/3*d + |e|,?_⟩
  filter_upwards [h] with j hj
  obtain ⟨hf,ref,⟨heat⟩,hw,hp⟩ := hj
  exact ⟨hf,(a.graph j).diagonal_of_heat heat hw hp⟩

end Ordered.Bulk
end
