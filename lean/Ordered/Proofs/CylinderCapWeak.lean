-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderCapAction

/-! The Green operator is tested on two smooth pieces with matching value and derivative. No surface charge is assumed for the Yukawa kernel. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Cap

variable {R r : ℝ} {x : Sphere3 R} {p : Cyl R}

variable {K : Cyl R → ℝ}

/-- Green representation for regular zonal tests. The argument is an affine
function of the angular cosine at fixed time. Only nonsingular tests enter.
Both pieces are twice continuously differentiable up to the interface.
The trace and first derivative agree there. -/
def Inverse (p : Cyl R) (K : Cyl R → ℝ) : Prop :=
  ∀ (x : Sphere3 R) (r : ℝ), 0 < r → r < distance x p →
    ∀ f g : ℝ → ℝ, (∀ s ∈ Icc 0 (r^2), ContDiffAt ℝ 2 f s) →
      (∀ s ∈ Ici (r^2), ContDiffAt ℝ 2 g s) →
      f (r^2) = g (r^2) → deriv f (r^2) = deriv g (r^2) →
      (∃ B : ℝ, ∀ s ≥ 1, |g s| + |deriv g s| ≤ B * exp (-√s)) →
      IntegrableOn (fun q => K q * op x f q) (disk x r) (cylMeasure R) →
      IntegrableOn (fun q => K q * op x g q) (disk x r)ᶜ (cylMeasure R) →
      g (distance x p ^ 2) =
        (∫ q in disk x r, K q * op x f q ∂cylMeasure R) +
        ∫ q in (disk x r)ᶜ, K q * op x g q ∂cylMeasure R

theorem source_int (hR : 0 < R) (hm : Measurable K) (hc : ContinuousAt K (0,x)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, IntegrableOn (fun q => K q * op x (innerPart r) q)
      (disk x r) (cylMeasure R) := by
  filter_upwards [self_mem_nhdsWithin,bound hR (source_cont hc) (source_meas x hm) one_pos]
    with r hr hb
  refine (hb.1.div_const (r^3)).congr (ae_of_all _ fun q => ?_)
  dsimp only [source]
  rw [inner_eq hR hr,mul_div_assoc]

theorem exterior (hR : 0 < R) (hr : 0 < r) (x : Sphere3 R) (K : Cyl R → ℝ) :
    EqOn (fun q => K q * op x outer q) (fun q => K q * err x q) (disk x r)ᶜ := by
  intro q hq
  exact congrArg (K q * ·) (outer_eq hR (hr.trans (not_le.mp hq)))

theorem identity (hR : 0 < R) (hp : p ≠ (0,x)) (h : Inverse p K)
    (hm : Measurable K) (hi : Integrable (fun q => K q^2) (cylMeasure R))
    (hc : ContinuousAt K (0,x)) :
    UKernel R p.1 (x:E3) (p.2:E3) - K (0,x) =
      ∫ q, K q * err x q ∂cylMeasure R := by
  have hK := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  have hE := (memLp_two_iff_integrable_sq (measurable_ferror_cyl x).aestronglyMeasurable).mpr
    (ferror_sq_integrable_and_le hR x).1
  have hv : Integrable (fun q => K q * err x q) (cylMeasure R) := hK.integrable_mul hE
  have ht := (source_limit hR hm hc).add (remove_ball hR x hv)
  have hd : 0 < distance x p := (dist_pos.mpr hp).trans_le (dist_le hR x p)
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm (∫ q, K q * err x q ∂cylMeasure R)]
  refine tendsto_nhds_unique (tendsto_const_nhds (x := UKernel R p.1 (x:E3) (p.2:E3))
    (f := 𝓝[>] (0:ℝ))) ?_
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
    source_int hR hm hc] with r hr hrp hi'
  have hr : 0 < r := hr
  have ho := exterior hR hr x K
  have hu := h x r hr hrp (innerPart r) outer (fun _ _ => inner_smooth _ _)
    (fun s hs => smooth_out ((pow_pos hr 2).trans_le hs))
    (by simp [innerPart,outer_value hr]) (by rw [(inner_at r _).deriv,outer_first hr])
    decay hi' (hv.integrableOn.congr_fun ho.symm (measure_disk x r).compl)
  rw [outer_value hd,setIntegral_congr_fun (measure_disk x r).compl ho,
    show (disk x r)ᶜ = {q | r < distance x q} by ext; simp [disk]] at hu
  exact hu.symm

end Ordered.FiniteParts.Flux.Cap
end
