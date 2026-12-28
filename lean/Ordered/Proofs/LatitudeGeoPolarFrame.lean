-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Model
public import Ordered.Proofs.LatitudeGeoPolarPlane

/-! Spherical coordinates about the first vector of an orthonormal frame of
Euclidean space. The integral over directions is kept as one function of the
radius, so a radial weight passes through it. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace
namespace Ordered.Charts.Spherical

variable {k w v : E}

def join (k w v : E) (q : ℝ × ℝ × ℝ) : E := q.1 • k + (q.2.1 • w + q.2.2 • v)

/-- The unit vector at latitude angle φ from `k` and longitude θ from `w` to `v`. -/
def dir (k w v : E) (φ θ : ℝ) : E := cos φ • k + sin φ • (cos θ • w + sin θ • v)

/-- Integral over all directions at radius ρ. -/
def ray (k w v : E) (f : E → ℝ≥0∞) (ρ : ℝ) :=
  ∫⁻ φ in Ioo 0 π, ENNReal.ofReal (sin φ) * ∫⁻ θ in Ioo 0 (2*π), f (ρ • dir k w v φ θ)

theorem join_preserving (h : Orthonormal ℝ ![k,w,v]) : MeasurePreserving (join k w v) := by
  let b := OrthonormalBasis.mk h (h.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have h1 := (volume_preserving_finTwoArrow ℝ).symm
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod h1
  have h3 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h4 := PiLp.volume_preserving_toLp (Fin 3)
  have h5 := (b.measurePreserving_repr_symm.comp h4).comp (h3.comp h2)
  have he : join k w v = (b.repr.symm ∘ WithLp.toLp 2) ∘
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm ∘
        Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)).symm) := by
    ext1 q
    change _ = b.repr.symm (WithLp.toLp 2 (Fin.insertNth 0 q.1 ![q.2.1,q.2.2]))
    rw [← b.sum_repr_symm,Fin.sum_univ_three]
    simp [b,join,add_assoc]
  rw [he]
  exact h5

theorem join_polar (ρ φ θ : ℝ) :
    join k w v (ρ*cos φ,ρ*sin φ*cos θ,ρ*sin φ*sin θ) = ρ • dir k w v φ θ := by
  unfold join dir
  module

theorem dir_norm (h : Orthonormal ℝ ![k,w,v]) (φ θ : ℝ) : ‖dir k w v φ θ‖ = 1 := by
  have h1 := h.1
  have h2 : ⟪k,w⟫ = 0 := h.2 (i := 0) (j := 1) (by decide)
  have h3 : ⟪k,v⟫ = 0 := h.2 (i := 0) (j := 2) (by decide)
  have h4 : ⟪w,v⟫ = 0 := h.2 (i := 1) (j := 2) (by decide)
  have hk : ‖k‖ = 1 := h1 0
  have hw : ‖w‖ = 1 := h1 1
  have hv : ‖v‖ = 1 := h1 2
  have he : ‖dir k w v φ θ‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,dir]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm k w,real_inner_comm k v,real_inner_comm w v,h2,h3,h4,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hk,hw,hv]
    linear_combination sin φ^2 * sin_sq_add_cos_sq θ + sin_sq_add_cos_sq φ
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (one_pow 2).symm)

theorem dir_cont (k w v : E) : Continuous fun q : ℝ × ℝ => dir k w v q.1 q.2 := by
  unfold dir
  fun_prop

theorem polar (h : Orthonormal ℝ ![k,w,v]) (f : E → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ ρ in Ioi (0:ℝ), ENNReal.ofReal (ρ^2) * ray k w v f ρ := by
  have hj := join_preserving h
  rw [← hj.lintegral_comp hf,space (fun q => f (join k w v q)) (hf.comp hj.measurable)]
  simp_rw [join_polar]
  rfl

/-- A constant passes through the integral over directions. -/
theorem angle_const (c : ℝ≥0∞) (u : ℝ × ℝ → ℝ≥0∞) (hu : Measurable u) :
    ∫⁻ φ in Ioo 0 π, ENNReal.ofReal (sin φ) * ∫⁻ θ in Ioo 0 (2*π), c * u (φ,θ) =
      c * ∫⁻ φ in Ioo 0 π, ENNReal.ofReal (sin φ) * ∫⁻ θ in Ioo 0 (2*π), u (φ,θ) := by
  have hm : Measurable fun φ : ℝ => ∫⁻ θ in Ioo 0 (2*π), u (φ,θ) := hu.lintegral_prod_right'
  have hq : Measurable fun φ : ℝ => ENNReal.ofReal (sin φ) * ∫⁻ θ in Ioo 0 (2*π), u (φ,θ) :=
    measurable_sin.ennreal_ofReal.mul hm
  rw [← lintegral_const_mul _ hq]
  refine lintegral_congr fun φ => ?_
  have hs : Measurable fun θ : ℝ => u (φ,θ) := hu.comp measurable_prodMk_left
  rw [lintegral_const_mul _ hs,mul_left_comm]

theorem sample_meas (k w v : E) (f : E → ℝ≥0∞) (hf : Measurable f) (ρ : ℝ) :
    Measurable fun q : ℝ × ℝ => f (ρ • dir k w v q.1 q.2) := by
  have hd : Continuous fun q : ℝ × ℝ => ρ • dir k w v q.1 q.2 := (dir_cont k w v).const_smul ρ
  exact hf.comp hd.measurable

theorem ray_radial (h : Orthonormal ℝ ![k,w,v]) (g : ℝ → ℝ≥0∞) (f : E → ℝ≥0∞)
    (hf : Measurable f) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ray k w v (fun z => g ‖z‖ * f z) ρ = g ρ * ray k w v f ρ := by
  have hp (φ θ : ℝ) : ‖ρ • dir k w v φ θ‖ = ρ := by
    rw [norm_smul,dir_norm h,mul_one,Real.norm_of_nonneg hρ]
  unfold ray
  simp only [hp]
  exact angle_const (g ρ) _ (sample_meas k w v f hf ρ)

end Ordered.Charts.Spherical
end
