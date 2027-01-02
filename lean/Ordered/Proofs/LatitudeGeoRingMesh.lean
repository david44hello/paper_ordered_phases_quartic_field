-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingLine
public import Ordered.Proofs.LatitudeGeoRingPeriod
public import Ordered.Proofs.LatitudeGeoRingSpectral
public import Ordered.Proofs.RingModesUnique
public import Ordered.Proofs.LineSource

/-! The latitude graph on the sphere box: exact cells, its orthonormal eigenvectors and the harmonics as a complete family. The time images and the time average of the product resolvent are functions of the spherical graph operator. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.Charts.Physical
open FiniteParts FiniteParts.Flux Curvature Singular RingModes AxisCells

variable (P : Physical) {v : E} (a : Motion.Axes v) (K : Resolution P.R)

def cell (n m : ℕ) [NeZero n] (y : Angles) : Latitude.Sites n m :=
  (band P.latLength n y.1,tick (2*π) m y.2)

/-- The spherical cells have exactly the graph volume. -/
def sphereCells (n m : ℕ) [NeZero n] [NeZero m] :
    Cells P.angleMeasure (Latitude.sphere P.R n m) where
  site := P.cell n m
  density _ := 1
  measurable i := by
    have he : {y | P.cell n m y = i} = {s | band P.latLength n s = i.1} ×ˢ {θ | tick (2*π) m θ = i.2} := by
      ext y
      exact Prod.ext_iff
    rw [he]
    exact (band_measurable ..).prod (tick_measurable ..)
  mass i := by
    have he : {y | P.cell n m y = i} = {s | band P.latLength n s = i.1} ×ˢ {θ | tick (2*π) m θ = i.2} := by
      ext y
      exact Prod.ext_iff
    rw [he,angleMeasure,measureReal_prod_prod,P.lat_mass,lon_mass,one_mul,mul_comm]
    rfl

variable {n : ℕ} (hn : 2 ≤ n) (m : ℕ) [NeZero n] [NeZero m]

def ringSystem : Spectral.System P.angleMeasure (Index n m) where
  v α y := vector P.radius_pos hn α (P.cell n m y)
  meas α := (P.sphereCells n m).step _
  lp α := by
    obtain ⟨M,hM⟩ := (Set.finite_range fun i => ‖vector P.radius_pos hn α i‖).bddAbove
    exact MemLp.of_bound ((P.sphereCells n m).step _).aestronglyMeasurable M
      (ae_of_all _ fun y => hM (mem_range_self _))
  ortho α β := by
    have h := (P.sphereCells n m).sum_eq fun i =>
      vector P.radius_pos hn α i * vector P.radius_pos hn β i
    simp only [sphereCells,one_mul] at h
    refine h.trans ?_
    have h2 := orthogonal P.radius_pos hn α β
    unfold Mesh.pair at h2
    simp only [mul_assoc] at h2
    rw [h2]

theorem spec_spectral (g : ℝ → ℝ) (p : Angles × Angles) :
    Spectral.spec (P.ringSystem hn m) (fun α => g (frequency P.radius_pos hn α)) p =
      spectral P.radius_pos hn g (P.cell n m p.1) (P.cell n m p.2) := rfl

theorem freq_ge (α : Index n m) : 1 ≤ frequency P.radius_pos hn α := by
  have hv := Latitude.sphere_valid P.radius_pos n m
  have h := hv.integration_by_parts (vector P.radius_pos hn α) (vector P.radius_pos hn α)
  have h1 := orthogonal P.radius_pos hn α α
  simp only [ite_true] at h1
  rw [eigen,h1] at h
  have h2 : (Latitude.sphere P.R n m).pair (vector P.radius_pos hn α)
      (frequency P.radius_pos hn α^2 • vector P.radius_pos hn α) = frequency P.radius_pos hn α^2 := by
    have : (Latitude.sphere P.R n m).pair (vector P.radius_pos hn α)
        (frequency P.radius_pos hn α^2 • vector P.radius_pos hn α) = frequency P.radius_pos hn α^2 *
        (Latitude.sphere P.R n m).pair (vector P.radius_pos hn α) (vector P.radius_pos hn α) := by
      unfold Mesh.pair
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring
    rw [this,h1,mul_one]
  rw [h2] at h
  have h3 : 0 ≤ (Latitude.sphere P.R n m).form (vector P.radius_pos hn α) (vector P.radius_pos hn α) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rw [mul_assoc,← sq]
    exact div_nonneg (mul_nonneg (hv.nonneg i j) (sq_nonneg _)) (by norm_num)
  have h4 := frequency_pos P.radius_pos hn α
  nlinarith

/-- The harmonics read on the box. -/
def ringFrame : Spectral.Frame P.angleMeasure Resolution.Modes where
  y k y := K.H.Y k.1 (P.orient a y) k.2
  meas k := (K.continuous k.1 k.2).measurable.comp (P.orient_measurable a)
  lp k := (K.lp k.1 k.2).comp_measurePreserving (P.orient_preserving a)
  complete f hf hl := by
    obtain ⟨g,hg,he⟩ := P.factor_sphere a f hf
    have hp := P.orient_preserving a
    have hgl : MemLp g 2 (sphereMeasure P.R) := by
      rw [← hp.map_eq,memLp_map_measure_iff hg.aestronglyMeasurable (P.orient_measurable a).aemeasurable]
      exact hl.ae_eq he
    have h1 := K.complete g hgl
    have hc (k : Resolution.Modes) : ∫ y, f y * K.H.Y k.1 (P.orient a y) k.2 ∂P.angleMeasure =
        K.H.coord g k.1 k.2 := by
      have h2 := integral_map (μ := P.angleMeasure) (P.orient_measurable a).aemeasurable
        (f := fun z => g z * K.H.Y k.1 z k.2)
        (hg.mul (K.continuous k.1 k.2).measurable).aestronglyMeasurable
      rw [hp.map_eq] at h2
      rw [Harmonics.coord,h2]
      refine integral_congr_ae ?_
      filter_upwards [he] with y hy
      rw [hy]
      rfl
    have hr : ∫⁻ y, ‖f y‖ₑ^2 ∂P.angleMeasure = ENNReal.ofReal (∫ z, g z^2 ∂sphereMeasure P.R) := by
      rw [ofReal_integral_eq_lintegral_ofReal hgl.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
        ← hp.lintegral_comp (hg.pow_const 2).ennreal_ofReal]
      refine lintegral_congr_ae ?_
      filter_upwards [he] with y hy
      rw [hy,Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
      rfl
    simp only [hc]
    rw [hr,← h1.tsum_eq,ENNReal.tsum_sigma',
      ENNReal.ofReal_tsum_of_nonneg (fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _) h1.summable]
    refine tsum_congr fun j => ?_
    rw [tsum_fintype,ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]

/-- The images are functions of the spherical operator. -/
theorem ringImage_spectral (N : ℕ) [NeZero N] (l : ℤ) (x y : RingSites n m N) :
    P.ringImage n m N l x y = spectral P.radius_pos hn
      (fun w => Longitude.line (P.period/N) w (raw x y l * (P.period/N))) x.2 y.2 := by
  let G := Latitude.sphere P.R n m
  let e := P.period/N
  have he : 0 < e := P.step_pos N
  let D := P.lineData hn m N
  let J := fun p x y => D.lineGreen 1 x y p
  have h1 := LineWalk.bounded he (Latitude.spatial P.hR hn m)
  have h2 := LineWalk.source he (Latitude.spatial P.hR hn m)
  have hi : IsLineInverse G e J := by
    refine ⟨h1,?_⟩
    intro t i j
    have hop : G.op (J t i) j = J t i j + Thermal.matAct G.matrix (J t i) j := by
      rw [G.matrix_action]; rfl
    rw [hop]
    refine (h2 t i j).trans ?_
    unfold Mesh.delta
    by_cases hij : i = j
    · subst j
      by_cases ht : t = 0 <;> simp [G,e,ht,mul_inv_rev,div_eq_mul_inv,mul_comm]
    · simp [hij,Ne.symm hij]
  have h3 := congrFun (congrFun (congrFun (line_unique P.radius_pos hn he hi) (raw x y l)) x.2) y.2
  exact h3

/-- The time average of the product resolvent is the spherical resolvent. -/
theorem ring_average (N : ℕ) [NeZero N] (t : ZMod N) (i j : Latitude.Sites n m) :
    ∑ s : ZMod N, P.period/N * (P.ring_valid n m N).C (t,i) (s,j) =
      spectral P.radius_pos hn (fun w => 1/w^2) i j := by
  let G := Latitude.sphere P.R n m
  have hv := Latitude.sphere_valid P.radius_pos n m
  let e := P.period/N
  have he : 0 < e := P.step_pos N
  let H := P.ring_valid n m N
  let f := fun z => H.C (t,i) z
  let g := fun j => ∑ s : ZMod N, e * f (s,j)
  have h1 (z) : f z + (P.ring n m N).lap f z = (P.ring n m N).delta (t,i) z := by
    have h := congrFun (H.solve ((P.ring n m N).delta (t,i))) z
    have hf : f = H.iso.symm ((P.ring n m N).delta (t,i)) := funext fun z => H.C_symm z (t,i)
    rw [hf]
    exact h
  have h2 : G.op g = G.delta i := by
    funext j
    have h3 : G.op g j = ∑ s : ZMod N, e * (f (s,j) + G.lap (fun k => f (s,k)) j) := by
      have hg : g = ∑ s : ZMod N, e • fun k => f (s,k) := by
        funext k
        simp only [g,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [hg,map_sum,Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul]
      rfl
    have h4 (s : ZMod N) : f (s,j) + G.lap (fun k => f (s,k)) j =
        (P.ring n m N).delta (t,i) (s,j) - (CircleHeat.mesh N e).lap (fun r => f (r,j)) s := by
      have h5 : (P.ring n m N).lap f (s,j) = G.lap (fun k => f (s,k)) j +
          (CircleHeat.mesh N e).lap (fun r => f (r,j)) s := hv.periodic_lap he f s j
      have h6 := h1 (s,j)
      rw [h5] at h6
      linarith
    have h7 : ∑ s : ZMod N, (CircleHeat.mesh N e).lap (fun r => f (r,j)) s = 0 := by
      simp only [CircleHeat.lap]
      rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
      have e1 := Equiv.sum_comp (Equiv.addRight (1:ZMod N)) (fun r => f (r,j))
      have e2 := Equiv.sum_comp (Equiv.subRight (1:ZMod N)) (fun r => f (r,j))
      simp only [Equiv.coe_addRight,Equiv.subRight_apply] at e1 e2
      rw [e1,e2]
      simp only [div_eq_zero_iff]
      left
      ring
    rw [h3]
    simp only [h4]
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,h7,sub_zero]
    have h8 : ∀ s : ZMod N, (P.ring n m N).delta (t,i) (s,j) =
        if s = t then (if j = i then (e*G.w i)⁻¹ else 0) else 0 := fun s => by
      unfold Mesh.delta
      by_cases hs : s = t <;> by_cases hj : j = i
      · subst hs hj
        simp only [ite_true]
        rfl
      all_goals simp [hs,hj]
    simp only [h8,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    unfold Mesh.delta
    split_ifs with hj
    · subst hj
      have := hv.pos j
      change e*(e*G.w j)⁻¹ = (G.w j)⁻¹
      field_simp
    · simp
  have h3 : G.op (spectral P.radius_pos hn (fun w => 1/w^2) i) = G.delta i := by
    funext j
    rw [spectral_op]
    have h4 := complete P.radius_pos hn i j
    refine Eq.trans ?_ (h4.trans ?_)
    · refine Finset.sum_congr rfl fun α _ => ?_
      have := frequency_pos P.radius_pos hn α
      field_simp
    · unfold Mesh.delta
      by_cases hij : i = j
      · subst hij; simp; rfl
      · simp [Ne.symm hij,hij]
  exact congrFun (hv.injective (h2.trans h3.symm)) j

end Ordered.Charts.Physical
end
