-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatDyadic

/-! A bounded symmetric semigroup with square integrable sections has a jointly measurable kernel for which the semigroup identity holds at every pair of points. The exceptional null set is chosen once, at dyadic times. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal RealInnerProductSpace
namespace Ordered.Charts.RingHeat


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A kernel family exact at every point. -/
structure Exact (T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) where
  kernel : ℝ → Heat.Kernel X
  measurable : Measurable fun x : (X × X) × ℝ => (kernel x.2).val x.1
  half : ∀ s > 0, ((kernel s).mix (kernel s) μ).val = (kernel (s+s)).val
  represents : ∀ s > 0, (kernel s).Represents (T s)

def positive (s : ℝ) : Ioi (0:ℝ) := if h : 0 < s then ⟨s,h⟩ else ⟨1,one_pos⟩

theorem positive_eq {s : ℝ} (h : 0 < s) : positive s = ⟨s,h⟩ := dite_eq_left h

theorem positive_meas : Measurable positive := by
  apply Measurable.subtype_mk (f := fun s => (positive s).1) (h := fun s => (positive s).2)
  have : (fun s => (positive s).1) = fun s : ℝ => if 0 < s then s else 1 := by
    funext s
    unfold positive
    split <;> rfl
  rw [this]
  exact Measurable.ite measurableSet_Ioi measurable_id measurable_const

theorem exact_kernel [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    {T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (h : Semigroup T)
    (hk : ∀ t > 0, ∃ k C, Sections (T t) k C) : Nonempty (Exact T) := by
  choose k0 C0 h0 using hk
  let k (n : ℕ) := k0 (tau n) (tau_pos n)
  let C (n : ℕ) := C0 (tau n) (tau_pos n)
  have hk : ∀ n, Sections (T (tau n)) (k n) (C n) := fun n => h0 _ _
  obtain ⟨S,hS,hSa,hSg⟩ := good_set h hk
  let K := flowSection T k S
  have hKm : StronglyMeasurable (Function.uncurry fun (s : Ioi (0:ℝ)) x => K s x) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (flowSection_cont h hSg) (flowSection_meas h hk hS hSg)
  let half (s : ℝ) := positive (s/2)
  have hhm : Measurable half := positive_meas.comp (measurable_id.div_const 2)
  let V (s : ℝ) (p : X × X) : ℝ := if 0 < s then ⟪K (half s) p.1, K (half s) p.2⟫ else 0
  have hVm : Measurable fun x : (X × X) × ℝ => V x.2 x.1 := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
    have m1 := hKm.comp_measurable ((hhm.comp measurable_snd).prodMk
      (measurable_fst.fst : Measurable fun x : (X × X) × ℝ => x.1.1))
    have m2 := hKm.comp_measurable ((hhm.comp measurable_snd).prodMk
      (measurable_fst.snd : Measurable fun x : (X × X) × ℝ => x.1.2))
    exact (m1.inner m2).measurable
  let H (s : ℝ) : Heat.Kernel X :=
    { val := V s
      meas := hVm.comp (measurable_id.prodMk measurable_const)
      bound := |C (index (half s))| * |C (index (half s))|
      le := fun p => by
        change ‖V s p‖ ≤ _
        by_cases hs : 0 < s
        · simp only [V, hs, ite_true]
          exact (norm_inner_le_norm _ _).trans (mul_le_mul (flowSection_bound h hSg _ _)
            (flowSection_bound h hSg _ _) (norm_nonneg _) (abs_nonneg _))
        · simp only [V, hs, ite_false, norm_zero]
          positivity }
  have hV {s : ℝ} (hs : 0 < s) (x y : X) : V s (x,y) =
      ⟪K ⟨s/2, half_pos hs⟩ x, K ⟨s/2, half_pos hs⟩ y⟫ := by
    simp only [V, hs, ite_true, half, positive_eq (half_pos hs)]
  have pair {s : ℝ} (hs : 0 < s) (g : Lp ℝ 2 μ) :
      ⇑(T s g) =ᵐ[μ] fun x => ⟪K ⟨s,hs⟩ x, g⟫ := flowSection_apply h hk hSa hSg ⟨s,hs⟩ g
  refine ⟨⟨H, hVm, fun s hs => ?_, fun s hs v hv => ?_⟩⟩
  · funext p
    rcases p with ⟨x,y⟩
    change (∫ z, V s (x,z) * V s (y,z) ∂μ) = V (s+s) (x,y)
    let r : Ioi (0:ℝ) := ⟨s/2, half_pos hs⟩
    have e1 : (∫ z, V s (x,z) * V s (y,z) ∂μ) = ⟪T (s/2) (K r x), T (s/2) (K r y)⟫ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [pair (half_pos hs) (K r x), pair (half_pos hs) (K r y)] with z a b
      rw [a, b, hV hs, hV hs, Real.inner_apply, real_inner_comm, real_inner_comm (K r z) (K r y)]

    have e2 (z : X) : T (s/2) (K r z) = K ⟨(s+s)/2, half_pos (add_pos hs hs)⟩ z := by
      have := flowSection_add (x := z) h hSg r r
      refine this.trans ?_
      congr 2
      change s/2 + s/2 = (s+s)/2
      ring
    rw [e1, e2, e2, hV (add_pos hs hs)]
  · let r : Ioi (0:ℝ) := ⟨s/2, half_pos hs⟩
    filter_upwards [pair hs (hv.toLp v)] with x hx
    rw [hx]
    have e2 : T (s/2) (K r x) = K ⟨s,hs⟩ x := by
      have := flowSection_add (x := x) h hSg r r
      refine this.trans ?_
      congr 2
      change s/2 + s/2 = s
      ring
    rw [← e2, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [pair (half_pos hs) (K r x), hv.coeFn_toLp] with z a b
    change _ = V s (x,z) * v z
    rw [a, b, hV hs, Real.inner_apply, real_inner_comm]

end Ordered.Charts.RingHeat
end
