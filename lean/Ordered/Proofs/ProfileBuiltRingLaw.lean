-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingGauss

/-! The free law of the ring graph is the Gaussian of the conductances of the time circle times the sphere mesh. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Charts.Latitude

variable {R : ℝ} {n : ℕ} (P : Model n R (Collars.period R)) (g : Grid (Collars.period R) R)
    [NeZero g.N]

/-- The conductances of the ring graph in its enumeration. -/
def ringConductance (i j : Fin (Count n g)) : ℝ :=
  if i = j then 0 else -(P.volumeCell g ((index n g).symm i) *
    P.variableLap g ((index n g).symm i) ((index n g).symm j))

theorem ring_encode (X : Field g n g.N) (i : Fin (Count n g)) :
    encode n g X i = samples n g X ((index n g).symm i) := (samples_apply g X _).symm

theorem ring_energy (hn : 2 ≤ g.N) (X : Field g n g.N) :
    freeEnergy (prodWeight g.N g.e (P.S g).weight) (prodLapMat g.N g.e (P.spatialLap g)) X =
      Profile.Built.quadratic (P.graph g).w (P.ringConductance g) (encode n g X) := by
  let ω := prodWeight g.N g.e (P.S g).weight
  let L := prodLapMat g.N g.e (P.spatialLap g)
  let Y := samples n g X
  have hl : GraphLaplacian ω L := prodLapMat_is_GraphLaplacian (ε := g.e) hn
    (P.space g (le_refl spatialConstant)).heat.hLx
  have h1 : freeEnergy ω L X = (∑ i : IndexAt n g, P.volumeCell g i * Y i^2)/2 +
      Kinetic.energy (P.volumeCell g) (P.variableLap g) Y := by
    rw [P.kinetic_eq,freeEnergy]
    change _ = _ + Kinetic.energy ω L X
    rw [Kinetic.quadratic hl,← add_div]
    congr 1
    rw [← (reindex n g).sum_comp (fun i => ω i * X i * (X i + matAct L X i)),
      ← (reindex n g).sum_comp (fun i => ω i * X i * matAct L X i),← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : location g g.N i = reindex n g i := by
      refine Prod.ext ?_ rfl
      change ZMod.finEquiv g.N i.1 = (i.1.val : ZMod g.N)
      rw [← fin_val i.1,ZMod.natCast_zmod_val]
    change _ = P.volumeCell g i * (samples n g X i)^2 + _
    rw [samples_apply,he,mul_add,mul_assoc _ (X _),sq]
    rfl
  have h2 : ∑ i, (P.graph g).w i * (encode n g X i)^2 =
      ∑ i : IndexAt n g, P.volumeCell g i * Y i^2 := by
    rw [← (index n g).sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ring_encode]
    change P.volumeCell g ((index n g).symm (index n g i)) * _ = _
    rw [Equiv.symm_apply_apply]
  have h3 : ∑ i, ∑ j, P.ringConductance g i j * (encode n g X i - encode n g X j)^2 =
      4 * Kinetic.energy (P.volumeCell g) (P.variableLap g) Y := by
    rw [← (index n g).sum_comp,Kinetic.energy,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (index n g).sum_comp,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ring_encode,ring_encode,ringConductance,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    by_cases h : i = j
    · subst h
      simp
    · rw [ite_eq_right ((index n g).injective.ne h)]
      change _ = 4 * (-(P.volumeCell g i * P.variableLap g i j) * (Y i - Y j)^2 / 4)
      ring
  change freeEnergy ω L X = _
  rw [h1,Profile.Built.quadratic,h2,h3]
  ring

theorem ring_encode_volume :
    MeasurePreserving (encode n g) (volume : Measure (Field g n g.N)) volume := by
  let T := MeasurableEquiv.piCongrLeft (fun _ : Fin (Count n g) => ℝ) (index n g)
  have h1 : MeasurePreserving (samples n g) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) (reindex n g).symm
  have h2 : MeasurePreserving T volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) (index n g)
  have he : encode n g = T ∘ samples n g := by
    funext X i
    rw [ring_encode]
    have ha := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (Count n g) => ℝ)
      (index n g) (samples n g X) ((index n g).symm i)
    rw [Equiv.apply_symm_apply] at ha
    exact ha.symm
  rw [he]
  exact h2.comp h1

theorem ring_density (hn : 2 ≤ g.N) :
    (P.graph g).μ = ENNReal.ofReal (normalizer (prodWeight g.N g.e (P.S g).weight)
        (prodLapMat g.N g.e (P.spatialLap g)))⁻¹ •
      volume.withDensity (fun x => ENNReal.ofReal
        (Real.exp (-Profile.Built.quadratic (P.graph g).w (P.ringConductance g) x))) := by
  let ω := prodWeight g.N g.e (P.S g).weight
  let L := prodLapMat g.N g.e (P.spatialLap g)
  have hz : 0 < normalizer ω L := P.normalizer_pos g (le_refl spatialConstant) g.N
  have hm : Measurable (fun x => ENNReal.ofReal
      (Real.exp (-Profile.Built.quadratic (P.graph g).w (P.ringConductance g) x))) :=
    (Real.continuous_exp.comp (Profile.Built.ring_quadratic_continuous _ _).neg).measurable.ennreal_ofReal
  ext s hs
  change ((freeLaw ω L).map (encode n g)) s = _
  rw [Measure.map_apply (encode_meas n g) hs,freeLaw,withDensity_apply _ (encode_meas n g hs),
    smul_apply,withDensity_apply _ hs,smul_eq_mul,← lintegral_const_mul _ hm,
    ← (ring_encode_volume g).setLIntegral_comp_preimage hs (hm.const_mul _)]
  refine lintegral_congr fun X => ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hz.le),← P.ring_energy g hn X,freeDensity,div_eq_inv_mul]

theorem ring_truncated (c : IndexAt n g) (X : Field g n g.N) :
    P.truncated g g.m (location g g.N c) X = X (location g g.N c) := by
  have hs : Longitude.basic g.m ⊆ Longitude.low g.m := by
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_basic.mp hk
    have hh : g.m < 16^g.m := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by norm_num : 2 ≤ 16) g.m)
    rw [mem_low, abs_le]
    omega
  exact congrFun (congrFun (P.cut_full g hs X) c.1) c.2

theorem ring_cov (c d : IndexAt n g) :
    (∫ X, X (location g g.N c) * X (location g g.N d) ∂P.law g g.N) = P.compactCov g c d := by
  have hl (a : Fin 2 → ℝ) : Longitude.Mean (P.law g g.N)
      (fun X => (a 0 * X (location g g.N c) + a 1 * X (location g g.N d))^2)
      (a 0 * a 0 * P.compactCov g c c + a 0 * a 1 * P.compactCov g c d +
        (a 1 * a 0 * P.compactCov g d c + a 1 * a 1 * P.compactCov g d d)) := by
    obtain ⟨v,hv,h⟩ := P.projections g g.m ![location g g.N c,location g g.N d] a
    refine (Longitude.gaussian_moment h 2).congr (fun X => ?_) ?_
    · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,ring_truncated]
    · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hv
      norm_num [Longitude.gaussMoment]
      exact hv
  have h := (((hl ![1,1]).add ((hl ![1,0]).scale (-1))).add ((hl ![0,1]).scale (-1))).scale (1/2)
  refine (h.congr (Y := fun X => X (location g g.N c) * X (location g g.N d))
    (b := P.compactCov g c d) (fun X => ?_) ?_).value
  · simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  · simp only [Matrix.cons_val_zero,Matrix.cons_val_one,P.compactSym g c d]
    ring

/-- The free law of the ring graph. -/
theorem ring_free (hn : 2 ≤ g.N) (hb : 1 ≤ Collars.period R) :
    Profile.Built.Free (P.graph g) (P.ringConductance g) where
  prob := P.graph_prob g
  positive i := P.volume_positive g _
  symm i j := by
    have h := (P.heat g hn hb).hL.symm ((index n g).symm i) ((index n g).symm j)
    unfold ringConductance
    by_cases he : i = j
    · rw [ite_eq_left he,ite_eq_left he.symm]
    · rw [ite_eq_right he,ite_eq_right (Ne.symm he),h]
  nonneg i j := by
    unfold ringConductance
    by_cases he : i = j
    · rw [ite_eq_left he]
    · rw [ite_eq_right he]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (P.volume_positive g _).le
        ((P.heat g hn hb).hL.off_diag_nonpos _ _ ((index n g).symm.injective.ne he)))
  density := ⟨_,P.ring_density g hn⟩
  cov i j := by
    change _ = ∫ x, x i * x j ∂(P.law g g.N).map (encode n g)
    have hm : Measurable (fun x : Fin (Count n g) → ℝ => x i * x j) :=
      (measurable_pi_apply i).mul (measurable_pi_apply j)
    rw [integral_map (encode_meas n g).aemeasurable hm.aestronglyMeasurable]
    exact (P.ring_cov g _ _).symm

end Ordered.RingModes.Model
end
