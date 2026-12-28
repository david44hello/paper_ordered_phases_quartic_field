-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopPathsChain

/-! Sections 22–23. The end slices of the weighted line on a longer
interval, with tests on the retained intervals inside. Their joint law
has an explicit density with one integral over the retained paths. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace Ordered.RingLoop.Paths
open MeridianApprox.FreeIntervals RingModes RingModes.Noise
open OU (Rate State History)

theorem Between.mono {R : Rate} {a b c d : ℝ} {H : Path → ℝ≥0∞} (h : Between R a b H)
    (hab : a ≤ b) (hc : c ≤ a) (hd : b ≤ d) : Between R c d H := by
  obtain ⟨Γ,hΓ,he⟩ := h
  refine ⟨Γ ∘ hold (fun t => max a (min b t)),hΓ.comp (hold_meas _),he.trans ?_⟩
  refine ae_of_all _ fun ω => congrArg Γ (funext fun p => ?_)
  change whole R ω (max a (min b p.1),p.2) =
    whole R ω (max c (min d (max a (min b p.1))),p.2)
  rw [min_eq_right ((max_le hab (min_le_left _ _)).trans hd),
    max_eq_right (hc.trans (le_max_left _ _))]

variable {n : ℕ} {R b : ℝ} {P : Model n R b} (W : Weights P)

namespace Weights
variable {m : ℕ} {s e : Fin (m+1) → ℝ} {φ : Fin (m+1) → Skeleton → ℝ≥0∞} {β : State → ℝ≥0∞}

theorem body_between (h : Times s e) (hφ : ∀ l, Measurable (φ l)) (hβ : Measurable β) :
    Between (rate P) (s 0) (e (Fin.last m)) (W.body s e φ β) := by
  induction m with
  | zero =>
    have hb : W.body s e φ β = (W.N (s 0) (e 0) * (φ 0 ∘ lineRead P (s 0) (e 0))) *
        (β ∘ OU.x (rate P) (e 0)) := by
      funext ω
      simp [body,slabs,gaps,tests]
    have h₀ := h.slab 0
    rw [hb]
    exact ((W.between _ _ h₀).mul (read_between (hφ 0) _ _)).mul (Between.slice h₀.le le_rfl hβ)
  | succ m ih =>
    have hB := ih (φ := fun l => φ l.succ) h.tail (fun l => hφ l.succ)
    have h₀ := h.slab 0
    have h₁ : e 0 < s 1 := h.gap 0
    have h₂ : s 1 < e (Fin.last (m+1)) := h.tail.order
    rw [show W.body s e φ β = (W.N (s 0) (e 0) * (φ 0 ∘ lineRead P (s 0) (e 0))) *
      (W.N (e 0) (s 1) * W.body (fun l : Fin (m+1) => s l.succ) (fun l => e l.succ)
        (fun l => φ l.succ) β) from funext (W.body_succ s e φ β)]
    exact (((W.between _ _ h₀).mul (read_between (hφ 0) _ _)).mono h₀.le le_rfl
      (h₁.trans h₂).le).mul (((W.between _ _ h₁).mono h₁.le h₀.le h₂.le).mul
        (hB.mono h₂.le (h₀.trans h₁).le le_rfl))

variable {a d : ℝ}

/-- Entrance through the first exterior gap. -/
theorem enter (h : Times s e) (hφ : ∀ l, Measurable (φ l)) (hβ : Measurable β)
    (ha : a < s 0) {f : State → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f (OU.x (rate P) a ω) * (W.N a (s 0) ω * W.body s e φ β ω) ∂law) =
      ∫⁻ z, f z * ∫⁻ y, ENNReal.ofReal (W.k a (s 0) (z,value (y 0) (s 0))) *
        W.onPieces s e φ β y ∂Measure.pi (fun l => W.piece (s l) (e l)) ∂OU.μ := by
  obtain ⟨hF,hI⟩ := W.chain h hφ hβ
  obtain ⟨Θ,hΘ,hM⟩ := hF.markov
  have hact (x : State) : W.act a (s 0) Θ x = ∫⁻ y,
      ENNReal.ofReal (W.k a (s 0) (x,value (y 0) (s 0))) * W.onPieces s e φ β y
        ∂Measure.pi (fun l => W.piece (s l) (e l)) := by
    have hk : Measurable (fun z => ENNReal.ofReal (W.k a (s 0) (x,z))) :=
      ((W.kernel _ _).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have e₁ := (OU.stationary (rate P) (s 0)).lintegral_comp (hk.mul hΘ)
    have e₂ := hM _ ((Between.slice (R := rate P) (le_refl (s 0)) (le_refl (s 0)) hk).past
      le_rfl le_rfl)
    exact e₁.symm.trans (e₂.symm.trans (hI _ hk))
  have hG : Past (rate P) (s 0) ((f ∘ OU.x (rate P) a) * W.N a (s 0)) :=
    ((Between.slice le_rfl ha.le hf).mul (W.between _ _ ha)).past ha.le le_rfl
  calc
    _ = ∫⁻ ω, ((f ∘ OU.x (rate P) a) * W.N a (s 0)) ω * W.body s e φ β ω ∂law :=
      lintegral_congr fun ω => (mul_assoc _ _ _).symm
    _ = ∫⁻ ω, f (OU.x (rate P) a ω) * (W.N a (s 0) ω * Θ (OU.x (rate P) (s 0) ω)) ∂law := by
      rw [hM _ hG]
      exact lintegral_congr fun ω => mul_assoc _ _ _
    _ = ∫⁻ z, f z * W.act a (s 0) Θ z ∂OU.μ := W.ends ha hf hΘ
    _ = _ := lintegral_congr fun z => by rw [hact]

/-- Density of the two exterior slices after testing the retained paths. -/
def density (a d : ℝ) (s e : Fin (m+1) → ℝ) (φ : Fin (m+1) → Skeleton → ℝ≥0∞)
    (p : State × State) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (W.k a (s 0) (p.1,value (y 0) (s 0))) *
    W.onPieces s e φ (fun x => ENNReal.ofReal (W.k (e (Fin.last m)) d (x,p.2))) y
      ∂Measure.pi (fun l => W.piece (s l) (e l))

theorem density_joint (hφ : ∀ l, Measurable (φ l)) :
    Measurable (fun q : (State × State) × (Fin (m+1) → Skeleton) =>
      ENNReal.ofReal (W.k a (s 0) (q.1.1,value (q.2 0) (s 0))) *
        W.onPieces s e φ (fun x => ENNReal.ofReal (W.k (e (Fin.last m)) d (x,q.1.2))) q.2) := by
  refine Measurable.mul ?_ (Measurable.mul (Measurable.mul ?_ ?_) ?_)
  · exact ((W.kernel _ _).comp (measurable_fst.fst.prodMk
      ((value_at _).comp ((measurable_pi_apply _).comp measurable_snd)))).ennreal_ofReal
  · exact W.edges_meas.comp measurable_snd
  · exact Finset.measurable_fun_prod _ fun l _ =>
      (hφ l).comp ((measurable_pi_apply l).comp measurable_snd)
  · exact ((W.kernel _ _).comp (((value_at _).comp ((measurable_pi_apply _).comp
      measurable_snd)).prodMk measurable_fst.snd)).ennreal_ofReal

theorem density_meas (h : Times s e) (hφ : ∀ l, Measurable (φ l)) :
    Measurable (W.density a d s e φ) := by
  have : ∀ l, IsFiniteMeasure (W.piece (s l) (e l)) := fun l => W.piece_finite (h.slab l)
  exact (W.density_joint hφ).lintegral_prod_right'

theorem tested (h : Times s e) (hφ : ∀ l, Measurable (φ l)) (ha : a < s 0)
    (hd : e (Fin.last m) < d) {f g : State → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ ω, f (OU.x (rate P) a ω) * (W.N a d ω * tests (P := P) s e φ ω) *
      g (OU.x (rate P) d ω) ∂law) =
      ∫⁻ p, f p.1 * g p.2 * W.density a d s e φ p ∂OU.μ.prod OU.μ := by
  have hfin : ∀ l, IsFiniteMeasure (W.piece (s l) (e l)) := fun l => W.piece_finite (h.slab l)
  have ho := h.order
  let B := W.body s e φ 1
  have hB := W.body_between h hφ (β := 1) measurable_one
  have hG : Past (rate P) (e (Fin.last m)) ((f ∘ OU.x (rate P) a) * (W.N a (s 0) * B)) :=
    ((Between.slice (R := rate P) (le_refl a) (ha.trans ho).le hf).mul
      (((W.between _ _ ha).mono ha.le le_rfl ho.le).mul (hB.mono ho.le ha.le le_rfl))).past
        (ha.trans ho).le le_rfl
  let γ := W.act (e (Fin.last m)) d g
  have hγ : Measurable γ := W.act_meas hg
  have h₁ := W.mul a (s 0) d ha (ho.trans hd)
  have h₂ := W.mul (s 0) (e (Fin.last m)) d ho hd
  calc
    _ = ∫⁻ ω, ((f ∘ OU.x (rate P) a) * (W.N a (s 0) * B)) ω *
        (W.N (e (Fin.last m)) d ω * g (OU.x (rate P) d ω)) ∂law := by
      apply lintegral_congr_ae
      filter_upwards [h₁,h₂,W.slab_total h] with ω h₁ h₂ h₃
      rw [h₁,Pi.mul_apply,h₂,Pi.mul_apply,h₃]
      simp only [Pi.mul_apply,Function.comp_apply,B,body,Pi.one_apply]
      ring
    _ = ∫⁻ ω, ((f ∘ OU.x (rate P) a) * (W.N a (s 0) * B)) ω *
        γ (OU.x (rate P) (e (Fin.last m)) ω) ∂law := W.propagate hd hG hg
    _ = ∫⁻ ω, f (OU.x (rate P) a ω) * (W.N a (s 0) ω * W.body s e φ γ ω) ∂law := by
      refine lintegral_congr fun ω => ?_
      simp only [Pi.mul_apply,Function.comp_apply,B,body,Pi.one_apply]
      ring
    _ = _ := W.enter h hφ hγ ha hf
    _ = _ := by
      have hD := W.density_meas (a := a) (d := d) h hφ
      have hj : Measurable (fun p : State × State => f p.1 * g p.2 * W.density a d s e φ p) :=
        ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul hD
      rw [lintegral_prod _ hj.aemeasurable]
      refine lintegral_congr fun z => ?_
      have hm : Measurable (fun w => g w * W.density a d s e φ (z,w)) :=
        hg.mul (hD.comp (measurable_const.prodMk measurable_id))
      simp only [mul_assoc]
      rw [lintegral_const_mul _ hm]
      congr 1
      let F := fun (y : Fin (m+1) → Skeleton) (w : State) =>
        g w * (ENNReal.ofReal (W.k a (s 0) (z,value (y 0) (s 0))) *
          W.onPieces s e φ (fun x => ENNReal.ofReal (W.k (e (Fin.last m)) d (x,w))) y)
      have hF : Measurable (Function.uncurry F) :=
        (hg.comp measurable_snd).mul ((W.density_joint (a := a) (d := d) hφ).comp
          ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
      have h₄ (w : State) : g w * W.density a d s e φ (z,w) =
          ∫⁻ y, F y w ∂Measure.pi (fun l => W.piece (s l) (e l)) :=
        (lintegral_const_mul _ ((W.density_joint (a := a) (d := d) hφ).comp
          (measurable_const.prodMk measurable_id))).symm
      simp_rw [h₄]
      rw [← lintegral_lintegral_swap hF.aemeasurable]
      refine lintegral_congr fun y => ?_
      have hk : Measurable (fun w => ENNReal.ofReal
          (W.k (e (Fin.last m)) d (value (y (Fin.last m)) (e (Fin.last m)),w)) * g w) :=
        ((W.kernel _ _).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.mul hg
      unfold F onPieces γ act
      rw [← mul_assoc,← lintegral_const_mul _ hk]
      refine lintegral_congr fun w => ?_
      ring

theorem end_law (h : Times s e) (hφ : ∀ l, Measurable (φ l)) (h₁ : ∀ l y, φ l y ≤ 1)
    (ha : a < s 0) (hd : e (Fin.last m) < d) :
    (law.withDensity (fun ω => W.N a d ω * tests (P := P) s e φ ω)).map
      (fun ω => (OU.x (rate P) a ω,OU.x (rate P) d ω)) =
        (OU.μ.prod OU.μ).withDensity (W.density a d s e φ) := by
  have hp : Measurable (fun ω => (OU.x (rate P) a ω,OU.x (rate P) d ω)) :=
    (OU.x_meas _ a).prodMk (OU.x_meas _ d)
  have ht : Measurable (tests (P := P) s e φ) := Finset.measurable_fun_prod _ fun l _ =>
    (hφ l).comp (lineRead_measurable P _ _)
  have hm : Measurable (fun ω => W.N a d ω * tests (P := P) s e φ ω) := (W.meas a d).mul ht
  have : IsFiniteMeasure (law.withDensity (fun ω => W.N a d ω * tests (P := P) s e φ ω)) := by
    apply isFiniteMeasure_withDensity
    refine ne_top_of_le_ne_top (W.finite a d (ha.trans (h.order.trans hd))) ?_
    refine lintegral_mono fun ω => mul_le_of_le_one_right' ?_
    exact Finset.prod_le_one' fun l _ => h₁ l _
  apply Measure.ext_prod
  intro u v hu hv
  have hi (w : Set State) (hw : MeasurableSet w) : Measurable (w.indicator (1 : State → ℝ≥0∞)) :=
    measurable_one.indicator hw
  have he := W.tested h hφ ha hd (hi u hu) (hi v hv)
  rw [Measure.map_apply hp (hu.prod hv),withDensity_apply _ (hp (hu.prod hv)),
    withDensity_apply _ (hu.prod hv),← lintegral_indicator (hp (hu.prod hv)),
    ← lintegral_indicator (hu.prod hv)]
  refine Eq.trans (lintegral_congr fun ω => ?_) (he.trans (lintegral_congr fun p => ?_))
  · by_cases x : OU.x (rate P) a ω ∈ u <;> by_cases y : OU.x (rate P) d ω ∈ v <;>
      simp [x,y,indicator]
  · by_cases x : p.1 ∈ u <;> by_cases y : p.2 ∈ v <;> simp [x,y,indicator]

end Weights

end Ordered.RingLoop.Paths
end
