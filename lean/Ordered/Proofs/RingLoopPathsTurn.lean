-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopGlueLaw
public import Ordered.Proofs.RingLoopPathsPairing
public import Ordered.Proofs.SlabTransferContinuity

/-! Sections 22–23. The circle acts on one slice and coordinatewise on a
path of slices. It preserves the free line. On two slices only the first
one is rotated, and this is the rotation of the pair space. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal InnerProductSpace TensorProduct
namespace Ordered.RingLoop.Paths
open MeridianApprox.FreeIntervals MeridianApprox RingModes RingModes.Noise SlabTransfer Angular
open MeridianDensity MeridianDensity.Rings
open OU (Rate State History)

section
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NeZero (Module.finrank ℂ E)]

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Rotation of a slice by an angle, not by a real representative. -/
def turn (θ : Angle) (x : State) (i : ℕ) : ℝ :=
  (AddCircle.fourier (OU.channels E i).1 θ).re * x i -
    (AddCircle.fourier (OU.channels E i).1 θ).im * x (OU.mate E i)

theorem turn_coe (r : ℝ) : turn E (r : Angle) = OU.rotate E r := by
  funext x i
  rw [turn,fourier_radians,Angular.wave,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    mul_comm r]
  rfl

theorem turn_zero : turn E 0 = id := by
  rw [← AddCircle.coe_zero,turn_coe]
  funext x i
  simp [OU.rotate,OU.rotateCoord,OU.angle,OU.eval]

theorem turn_add (θ φ : Angle) : turn E (θ+φ) = turn E φ ∘ turn E θ := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective φ
  change turn E ((r:Angle)+(s:Angle)) = turn E (s:Angle) ∘ turn E (r:Angle)
  rw [← AddCircle.coe_add,turn_coe,turn_coe,turn_coe]
  funext x i
  have h : OU.angle E (r+s) i = OU.angle E r i + OU.angle E s i := by unfold OU.angle; ring
  simp only [Function.comp_apply,OU.rotate,OU.rotateCoord,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    OU.eval,OU.angle_mate,OU.mate_mate,Real.cos_neg,Real.sin_neg,h,Real.cos_add,Real.sin_add]
  ring

theorem turn_meas : Measurable (Function.uncurry (turn E)) := by
  refine Measurable.of_eval fun i => ?_
  have h : Measurable (fun θ : Angle => AddCircle.fourier (OU.channels E i).1 θ) :=
    (AddCircle.fourier (OU.channels E i).1).continuous.measurable
  exact ((Complex.measurable_re.comp (h.comp measurable_fst)).mul
    ((measurable_pi_apply i).comp measurable_snd)).sub
    ((Complex.measurable_im.comp (h.comp measurable_fst)).mul
      ((measurable_pi_apply (OU.mate E i)).comp measurable_snd))

theorem turn_at (θ : Angle) : Measurable (turn E θ) :=
  (turn_meas E).comp (measurable_const.prodMk measurable_id)

include E in
theorem turn_preserves (R : Rate) (θ : Angle) : MeasurePreserving (turn E θ) OU.μ OU.μ := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective θ
  change MeasurePreserving (turn E (r:Angle)) OU.μ OU.μ
  rw [turn_coe]
  exact OU.rotate_preserves R E r

/-- Rotation of the first of two slices. -/
def spin (R : Rate) : SlabRotation (OU.μ.prod OU.μ) :=
  rotationOfMeasurable (fun θ p => (turn E θ p.1,p.2))
    (fun θ => (turn_preserves E R θ).prod (.id OU.μ))
    (((turn_meas E).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
    (by funext p; simp [turn_zero])
    (fun θ φ => by funext p; simp [turn_add])

/-- The same rotation at every time of a path. -/
def turnAll {I : Type} (θ : Angle) (h : I × ℕ → ℝ) : I × ℕ → ℝ :=
  fun p => turn E θ (fun i => h (p.1,i)) p.2

theorem turnAll_meas {I : Type} : Measurable (Function.uncurry (turnAll E (I := I))) := by
  refine Measurable.of_eval fun p => ?_
  exact (measurable_pi_apply p.2).comp ((turn_meas E).comp (measurable_fst.prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply (p.1,i)).comp measurable_snd)))

theorem turnAll_at {I : Type} (θ : Angle) : Measurable (turnAll E (I := I) θ) :=
  (turnAll_meas E).comp (measurable_const.prodMk measurable_id)

theorem turnAll_zero {I : Type} : turnAll E (I := I) 0 = id := by
  funext h p
  simp [turnAll,turn_zero]

theorem turnAll_add {I : Type} (θ φ : Angle) :
    turnAll E (I := I) (θ+φ) = turnAll E φ ∘ turnAll E θ := by
  funext h p
  simp only [turnAll,turn_add,Function.comp_apply]

variable (R : Rate) (hR : ∀ i, R.ω (OU.mate E i) = R.ω i)

include hR in
theorem line_cov (r : ℝ) (p q : ℝ × ℕ) :
    covariance (fun ω => OU.rotate E r (OU.x R p.1 ω) p.2)
      (fun ω => OU.rotate E r (OU.x R q.1 ω) q.2) law =
        covariance (OU.coord R p.1 p.2) (OU.coord R q.1 q.2) law := by
  obtain ⟨t,i⟩ := p
  obtain ⟨s,j⟩ := q
  have hm (t : ℝ) (i : ℕ) (c : ℝ) : MemLp (c • OU.coord R t i) 2 law := (OU.coord_mem R _ _).const_smul _
  change covariance (Real.cos (OU.angle E r i) • OU.coord R t i -
      Real.sin (OU.angle E r i) • OU.coord R t (OU.mate E i))
    (Real.cos (OU.angle E r j) • OU.coord R s j -
      Real.sin (OU.angle E r j) • OU.coord R s (OU.mate E j)) law = _
  rw [covariance_sub_sub (hm _ _ _) (hm _ _ _) (hm _ _ _) (hm _ _ _)]
  simp only [covariance_smul_left,covariance_smul_right,OU.cov,hR,
    (show Function.Injective (OU.mate E) from
      Function.LeftInverse.injective (OU.mate_mate E)).eq_iff]
  by_cases h : i = j
  · subst j
    by_cases hi : OU.mate E i = i
    · have hz : OU.angle E r i = 0 := by
        have hh := OU.angle_mate E r i
        rw [hi] at hh
        linarith
      simp [hz]
    simp only [ite_true,ite_eq_right hi,ite_eq_right (Ne.symm hi)]
    linear_combination (Real.exp (-|s-t| * R.ω i)) * Real.sin_sq_add_cos_sq (OU.angle E r i)
  by_cases k : OU.mate E i = j
  · subst j
    simp only [OU.angle_mate,OU.mate_mate,Real.cos_neg,Real.sin_neg,ite_true,ite_eq_right h]
    ring
  simp [k,h,show i ≠ OU.mate E j from mt (OU.mate_eq E i j).mpr k]

include hR in
/-- The free line on all of ℝ is invariant. -/
theorem line_turn (θ : Angle) :
    MeasurePreserving (turnAll E θ) (law.map (whole R)) (law.map (whole R)) := by
  refine ⟨turnAll_at E θ,?_⟩
  rw [Measure.map_map (turnAll_at E θ) (whole_meas R)]
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective θ
  have he : turnAll E ((r:ℝ) : Angle) ∘ whole R =
      fun ω p => OU.rotate E r (OU.x R p.1 ω) p.2 := by
    funext ω p
    change turn E (r:Angle) (OU.x R p.1 ω) p.2 = _
    rw [turn_coe]
  change law.map (turnAll E ((r:ℝ) : Angle) ∘ whole R) = _
  rw [he]
  have hm (p : ℝ × ℕ) : Measurable (fun ω => OU.rotate E r (OU.x R p.1 ω) p.2) := by
    have h := (turn_at E (r:Angle)).comp (OU.x_meas R p.1)
    rw [turn_coe] at h
    exact (measurable_pi_apply p.2).comp h
  refine Cut.same_law (Y := fun p => OU.coord R p.1 p.2) hm (fun p => OU.meas R _ _)
    (Cut.combine (OU.gaussian R) fun p => ⟨(p.1,p.2),(p.1,OU.mate E p.2),p,
      Real.cos (OU.angle E r p.2),-Real.sin (OU.angle E r p.2),0,fun ω => ?_⟩) (OU.gaussian R)
    (fun p => ?_) (fun p => OU.mean R _ _) (line_cov E R hR r)
  · change Real.cos _ * OU.coord R p.1 p.2 ω - Real.sin _ * OU.coord R p.1 (OU.mate E p.2) ω = _
    ring
  · change (∫ ω, (Real.cos (OU.angle E r p.2) * OU.coord R p.1 p.2 ω -
      Real.sin (OU.angle E r p.2) * OU.coord R p.1 (OU.mate E p.2) ω) ∂law) = 0
    have h (i : ℕ) (c : ℝ) : Integrable (fun ω => c * OU.coord R p.1 i ω) law :=
      ((OU.coord_mem R _ _).integrable (by norm_num)).const_mul c
    rw [integral_sub (h _ _) (h _ _),integral_const_mul,integral_const_mul,OU.mean,OU.mean]
    ring

end

section Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NeZero (Module.finrank ℂ E)] {P : Rings E} {e : OrthonormalBasis (Index E) ℂ E}
  (T : OU.Transform P e) (R : Rate)

/-- The pair space of a slice with rotation on the first member. -/
def pairSlice : SlabTransfer.Slice (spin E R) (rotateOp T.J) where
  J := (twist (μ := OU.μ)).toLinearIsometry
  act θ v := by
    let A := (twist (μ := OU.μ)).toContinuousLinearEquiv.toContinuousLinearMap
    let B := ((spin E R).rotation.act (θ : Angle)).toContinuousLinearMap
    have h : A.comp B = (Pressure.first (rotateOp T.J θ)).comp A := by
      apply ext_simple
      intro u v
      change twist ((spin E R).rotation.act (θ : Angle) (simple u v)) =
        Pressure.first (rotateOp T.J θ) (twist (simple u v))
      have he : (spin E R).rotation.act (θ : Angle) (simple u v) =
          simple (rotateOp T.J θ u) v := by
        apply Lp.ext
        refine (Lp.coeFn_compMeasurePreserving _ ((spin E R).preserves (θ : Angle))).trans ?_
        filter_upwards [((spin E R).preserves (θ : Angle)).quasiMeasurePreserving.ae_eq_comp
          (simple_ae u v),simple_ae (rotateOp T.J θ u) v,
          Measure.quasiMeasurePreserving_fst.ae_eq_comp (T.rotation θ u)] with p h₁ h₂ h₃
        simp only [Function.comp_apply] at h₁ h₃ ⊢
        rw [h₁,h₂,h₃]
        change u (turn E (θ:Angle) p.1) * v p.2 = _
        rw [turn_coe]
      rw [he,twist_simple,twist_simple,Pressure.first,tensor_tmul]
      rfl
    exact DFunLike.congr_fun h v

end Pair

end Ordered.RingLoop.Paths
end
