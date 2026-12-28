-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSlicesScalar
public import Ordered.Proofs.LatitudeGeoRingCubeRows

/-! Spatial heat as a mode sum. The diagonal of the inverse square of the spatial operator is bounded. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.Profile.Built.SlicesModes
open Longitude Thermal Thermal.Varying Charts.Latitude RingModes SlicesScalar

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (g : Longitude.Grid b R) [NeZero g.m]

abbrev Place (n : ℕ) (g : Longitude.Grid b R) := Model.Site n g.m
/-- Spatial heat of the ring. -/
abbrev space := (P.space g (le_refl spatialConstant)).kernel
theorem space_heat : SpatialGraphHeat (P.S g).weight (P.spatialLap g) (space P g) spatialConstant :=
  (P.space g (le_refl spatialConstant)).heat

theorem space_formula (t : ℝ) (x y : Place n g) : space P g t x y =
    ∑ α, Real.exp (-(t*(P.freq g α^2-1)))*P.mode g α x*P.mode g α y :=
  P.heat_formula g (le_refl spatialConstant) t x y

theorem freq_one (α : Index n g.m) : 1 ≤ P.freq g α := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  let G := sphere R n g.m
  let v := vector P.pos P.rings α
  have hv := sphere_valid P.pos n g.m
  have h1 : G.pair v v = 1 := (orthogonal P.pos P.rings α α).trans (ite_eq_left rfl)
  have h2 : G.pair v (G.lap v) = P.freq g α^2 - 1 := by
    have : G.lap v = fun i => (P.freq g α^2-1)*v i := funext fun i => eigen_lap P.pos P.rings α i
    rw [this]
    calc _ = (P.freq g α^2-1)*G.pair v v := by
          unfold Charts.Mesh.pair
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [h1,mul_one]
  have h3 : 0 ≤ G.pair v (G.lap v) := by
    rw [hv.lap_pair]
    exact hv.energy_nn v
  have h4 := P.freq_pos g α
  nlinarith

/-- The diagonal of the inverse square of the spatial operator. -/
def square (x : Place n g) := ∑ α, P.mode g α x^2/P.freq g α^4

theorem moment_integral {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u*Real.exp (-(u*a))) (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), u*Real.exp (-(u*a))) = 1/a^2 := by
  obtain ⟨hi,he⟩ := ScaleEvolution.Windows.Dirichlet.first_moment
  have h1 := integral_comp_mul_left_Ioi (fun t : ℝ => t*Real.exp (-t)) 0 ha
  have h2 := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => t*Real.exp (-t)) 0 ha).mpr
    (by rwa [mul_zero])
  rw [mul_zero,he] at h1
  have e (u : ℝ) : u*Real.exp (-(u*a)) = a⁻¹*(a*u*Real.exp (-(a*u))) := by
    rw [mul_comm u a]; field_simp
  simp only [e]
  refine ⟨h2.const_mul _,?_⟩
  rw [integral_const_mul,h1,smul_eq_mul]
  field_simp

theorem square_le (x : Place n g) : square P g x ≤ 2*spatialConstant := by
  have hB := spatial_pos
  have hh := space_heat P g
  have hf (α : Index n g.m) : 0 < P.freq g α^2 := by have := P.freq_pos g α; positivity
  have h1 : square P g x = ∫ u in Ioi (0:ℝ), u*Real.exp (-u)*space P g u x x := by
    have e (u : ℝ) : u*Real.exp (-u)*space P g u x x =
        ∑ α, P.mode g α x^2*(u*Real.exp (-(u*P.freq g α^2))) := by
      rw [space_formula,Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have : Real.exp (-(u*P.freq g α^2)) = Real.exp (-u)*Real.exp (-(u*(P.freq g α^2-1))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    simp only [e]
    rw [integral_finsetSum _ fun α _ => (moment_integral (hf α)).1.const_mul _]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_const_mul,(moment_integral (hf α)).2]
    ring
  obtain ⟨hi,he⟩ := ScaleEvolution.Windows.Dirichlet.first_moment
  have h0 : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := integrableOn_exp_neg_Ioi 0
  have h2 : (∫ u in Ioi (0:ℝ), Real.exp (-u)) = 1 := by rw [integral_exp_neg_Ioi]; simp
  rw [h1]
  calc _ ≤ ∫ u in Ioi (0:ℝ), spatialConstant*(u*Real.exp (-u)+Real.exp (-u)) := by
        refine integral_mono_of_nonneg ?_ ((hi.add h0).const_mul _) ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact mul_nonneg (mul_nonneg (le_of_lt hu) (Real.exp_pos _).le) (hh.nonneg u (le_of_lt hu) _ _)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu' : 0 < u := hu
          calc _ ≤ u*Real.exp (-u)*(spatialConstant*(1+u⁻¹)) :=
                mul_le_mul_of_nonneg_left (hh.heat_bound u hu' x x) (by positivity)
            _ = _ := by field_simp
    _ = _ := by
        rw [integral_const_mul,integral_add hi h0,he,h2]; ring

end Ordered.Profile.Built.SlicesModes
end
