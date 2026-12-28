-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderBudget
public import Ordered.Proofs.ProfileBuiltSpinsPair
public import Ordered.Proofs.ProfileBuiltSpinsBare
public import Ordered.Proofs.ProfileBuiltSpinsWave

/-! The interacting two-point function on the ring graph differs from the
free one by a constant, for all couplings on the segment between the constant and
the patched profile. The constant depends on λ, μ and the width of the ramp only. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Ordered.Profile.Built
open Collars Pressure Annular Thermal RingModes Charts.Latitude

variable {R lam b : ℝ} {B : Budget} {n : ℕ}

/-- A periodic test function with values in the interval, as coefficients in time. -/
def spinsTemporal (K : Kernel R B) (hl : 0 < lam) (mu : ℝ) (α : ℝ → ℝ) (hc : Continuous α)
    (hm : ∀ t, α t ∈ Icc (1:ℝ) 5) : Temporal where
  a := ⟨fun t => lam*α t,continuous_const.mul hc,
    fun t => mul_nonneg hl.le (zero_le_one.trans (hm t).1),lam*5,
    fun t => mul_le_mul_of_nonneg_left (hm t).2 hl.le⟩
  lo := lam
  positive := hl
  lower t := le_mul_of_one_le_right hl.le (hm t).1
  d t := d K lam mu (α t)
  cont := continuous_d K mu hc (fun t => zero_lt_one.trans_le (hm t).1)
  D := residualBound lam mu B.fp
  residual t := Thermal.residual K (hm t)

theorem spins_period_long (hR : 1 ≤ R) : 1 ≤ Collars.period R := by
  unfold Collars.period
  linarith [half_long hR]

/-- The residual of the local prescription at any test which agrees on the closed
period with a periodic Lipschitz function. -/
theorem spins_beta (K : Kernel R B) (hn : 2 ≤ n) (hl : 0 < lam) (mu : ℝ) (j : ℕ)
    {a α : ℝ → ℝ} {J : ℝ} (hJ : 0 ≤ J) (hm : ∀ t, α t ∈ Icc (1:ℝ) 5)
    (hp : Function.Periodic α (Collars.period R)) (hα : ∀ s t, |α s - α t| ≤ J*|s-t|)
    (he : ∀ t ∈ Icc 0 (Collars.period R), α t = a t) :
    let Q := graph K hn hl mu j
    ∀ i, |Q.G.residual (collect Q.F) (Q.k a) (Q.b a) i| ≤
      Model.spinsBare (lam*5) (lam*J) (residualBound lam mu B.fp) := by
  intro Q i
  have hc : Continuous α := (LipschitzWith.of_dist_le_mul (K := ⟨J,hJ⟩) fun s t => by
    simpa only [Real.dist_eq] using! hα s t).continuous
  let V := spinsTemporal K hl mu α hc hm
  let P := model K hn hl mu
  let g := full P.pos j
  have hk : Q.k a = fun i => V.a.k (Model.timeAt g ((Model.index n g).symm i)) :=
    funext fun i => congrArg (lam * ·) (he _ (Q.ht i)).symm
  have hb : Q.b a = fun i => V.d (Model.timeAt g ((Model.index n g).symm i))/2 :=
    funext fun i => congrArg (fun t => d K lam mu t/2) (he _ (Q.ht i)).symm
  have h := P.spins_residual_bound g (V := V) (steps_full P.pos j) (spins_period_long K.K.hR)
    (mul_nonneg hl.le hJ) (fun t => congrArg (lam * ·) (hp t)) (fun s t => by
      change |lam*α s - lam*α t| ≤ _
      rw [← mul_sub,abs_mul,abs_of_pos hl,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hα s t) hl.le) i
  rw [hk,hb]
  exact h

/-- The full statement for the pair, of which the diagonal is a part. -/
theorem spins_ring (hl : 0 < lam) (mu : ℝ) (hb : 0 < b) : ∃ c : ℝ,
    ∀ (B : Budget), withConstants B = B → ∀ (R : ℝ) (K : Kernel R B), 8 ≤ R →
      ∀ (n : ℕ) (hn : 2 ≤ n), ∀ j, ∀ x ∈ Icc (1:ℝ) 5, let Q := graph K hn hl mu j
        let e := Q.k fun _ => x
        let l := Q.k ((ramp R hb).patch x)
        let β := Q.G.residual (collect Q.F) l (Q.b ((ramp R hb).patch x))
        (∀ i, |Q.G.spin e (Q.G.residual (collect Q.F) e (Q.b fun _ => x)) i - Q.G.C i i| ≤ c) ∧
        (∀ i, |β i| ≤ c) ∧
        ∀ u ∈ Icc (0:ℝ) 1, ∀ i i',
          |(∫ y, Q.G.weightFn (Collars.Grid.interpolate e l u) β y * (y i * y i') ∂Q.G.μ) /
            Q.G.Z (Collars.Grid.interpolate e l u) β - Q.G.C i i'| ≤ c := by
  let F := (withConstants ⟨0,0,0,0,0,0,le_rfl⟩).fp
  let J := 5+4/b
  have hJ : 0 ≤ J := by unfold J; positivity
  let D := Model.spinsBare (lam*5) (lam*J) (residualBound lam mu F)
  let C := PhysicalSpin.VaryingFamily.pairCost (4*16*spatialConstant) (lam*5) lam
    (Skeleton.cost (lam*5)) (2*D)
  refine ⟨max D C,fun B hB R K hR n hn j x hx => ?_⟩
  intro Q e l β
  have hf : B.fp = F := (congrArg Budget.fp hB).symm
  have hR' : 1 ≤ R := K.K.hR
  have hR₀ := zero_lt_one.trans_le hR'
  have h₁ : ∀ i, |Q.G.residual (collect Q.F) e (Q.b fun _ => x) i| ≤ D := by
    have h := spins_beta K hn hl mu j (a := fun _ => x) (α := fun _ => x) hJ (fun _ => hx)
      (fun _ => rfl) (fun s t => by rw [sub_self,abs_zero]; positivity) (fun _ _ => rfl)
    rw [hf] at h
    exact h
  have h₂ : ∀ i, |β i| ≤ D := by
    have h := spins_beta K hn hl mu j hJ (spins_wave_mem (b := b) hR₀ hx)
      (spins_wave_periodic R b x) (spins_wave_lip hR' hb hx) (fun t ht => spins_wave_eq hR₀ hb ht)
    rw [hf] at h
    exact h
  have he (i) : e i ∈ Icc lam (lam*5) :=
    ⟨le_mul_of_one_le_right hl.le hx.1,mul_le_mul_of_nonneg_left hx.2 hl.le⟩
  have hl' (i) : l i ∈ Icc lam (lam*5) := by
    have h := (ramp R hb).patch_mem hR₀ hx (Q.ht i)
    exact ⟨le_mul_of_one_le_right hl.le h.1,mul_le_mul_of_nonneg_left h.2 hl.le⟩
  let P := model K hn hl mu
  obtain ⟨L,T,h⟩ := P.spins_free (full P.pos j) (steps_full P.pos j) (spins_period_long hR')
  refine ⟨fun i => ?_,fun i => (h₂ i).trans (le_max_left _ _),fun u hu i i' => ?_⟩
  · exact (h.spin_close hl (fun i => (he i).1) (fun i => (he i).2) h₁ i).trans (le_max_right _ _)
  · have hi (i) : Collars.Grid.interpolate e l u i ∈ Icc lam (lam*5) := by
      have h' := convex_Icc lam (lam*5) (hl' i) (he i) (sub_nonneg.mpr hu.2) hu.1 (by ring)
      simpa only [smul_eq_mul] using! h'
    exact (h.close hl (fun i => (hi i).1) (fun i => (hi i).2) h₂ i i').trans (le_max_right _ _)

end Ordered.Profile.Built
end
