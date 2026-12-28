-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopFrame
public import Ordered.Proofs.RingLoopPathsMarkov

/-! Sections 22–23. The weighted stationary line cut into retained
intervals and gaps. The path law on the intervals has the gap kernels as
its density, with an arbitrary test on each retained interval. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace Ordered.RingLoop.Paths
open MeridianApprox.FreeIntervals RingModes RingModes.Noise
open OU (Rate State History)

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

/-- Multiplicative positive path weights with their endpoint kernels. -/
structure Weights where
  N : ℝ → ℝ → Path → ℝ≥0∞
  k : ℝ → ℝ → State × State → ℝ
  meas : ∀ s e, Measurable (N s e)
  between : ∀ s e, s < e → Between (rate P) s e (N s e)
  mul : ∀ s t e, s < t → t < e → N s e =ᵐ[law] N s t * N t e
  kernel : ∀ s e, Measurable (k s e)
  nonneg : ∀ s e p, 0 ≤ k s e p
  joint : ∀ s e, s < e → (law.withDensity (N s e)).map
    (fun ω => (OU.x (rate P) s ω,OU.x (rate P) e ω)) =
      (OU.μ.prod OU.μ).withDensity (fun p => ENNReal.ofReal (k s e p))
  finite : ∀ s e, s < e → (∫⁻ ω, N s e ω ∂law) ≠ ∞

theorem value_at (t : ℝ) : Measurable (fun y : Skeleton => value y t) :=
  value_measurable.comp (measurable_id.prodMk measurable_const)

variable {P} (W : Weights P) {s e t : ℝ}

theorem read_between {φ : Skeleton → ℝ≥0∞} (hφ : Measurable φ) (s e : ℝ) :
    Between (rate P) s e (φ ∘ lineRead P s e) := by
  refine ⟨fun h => φ fun p => h ((p.1:ℝ),p.2),hφ.comp (Measurable.of_eval fun _ =>
    measurable_pi_apply _),ae_of_all _ fun ω => rfl⟩

namespace Weights

/-- The weighted path law on one interval, read at rational times. -/
def piece (s e : ℝ) : Measure Skeleton := (law.withDensity (W.N s e)).map (lineRead P s e)

theorem piece_lintegral (s e : ℝ) {Φ : Skeleton → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ y, Φ y ∂W.piece s e) = ∫⁻ ω, W.N s e ω * Φ (lineRead P s e ω) ∂law := by
  rw [piece,lintegral_map hΦ (lineRead_measurable P s e)]
  exact lintegral_withDensity_eq_lintegral_mul _ (W.meas s e) (hΦ.comp (lineRead_measurable P s e))

theorem piece_finite (h : s < e) : IsFiniteMeasure (W.piece s e) := by
  constructor
  have := W.piece_lintegral s e (Φ := fun _ => 1) measurable_const
  rw [lintegral_one] at this
  rw [this]
  simpa only [mul_one] using (W.finite s e h).lt_top

/-- Integrate out the later slice against the kernel. -/
def act (s e : ℝ) (β : State → ℝ≥0∞) (x : State) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (W.k s e (x,z)) * β z ∂OU.μ

theorem act_meas {β : State → ℝ≥0∞} (hβ : Measurable β) : Measurable (W.act s e β) :=
  ((W.kernel s e).ennreal_ofReal.mul (hβ.comp measurable_snd)).lintegral_prod_right'

theorem ends (h : s < e) {f β : State → ℝ≥0∞} (hf : Measurable f) (hβ : Measurable β) :
    (∫⁻ ω, f (OU.x (rate P) s ω) * (W.N s e ω * β (OU.x (rate P) e ω)) ∂law) =
      ∫⁻ x, f x * W.act s e β x ∂OU.μ := by
  have hp : Measurable (fun ω => (OU.x (rate P) s ω,OU.x (rate P) e ω)) :=
    (OU.x_meas _ s).prodMk (OU.x_meas _ e)
  let F := fun p : State × State => f p.1 * β p.2
  have hF : Measurable F := (hf.comp measurable_fst).mul (hβ.comp measurable_snd)
  have hk := (W.kernel s e).ennreal_ofReal
  have h₁ := congrArg (fun m => ∫⁻ p, F p ∂m) (W.joint s e h)
  rw [lintegral_map hF hp,lintegral_withDensity_eq_lintegral_mul _ (W.meas s e)
      (g := fun ω => F (OU.x (rate P) s ω,OU.x (rate P) e ω)) (hF.comp hp),
    lintegral_withDensity_eq_lintegral_mul _ hk hF,lintegral_prod _ (hk.mul hF).aemeasurable] at h₁
  refine Eq.trans ?_ (h₁.trans ?_)
  · refine lintegral_congr fun ω => ?_
    simp only [Pi.mul_apply,Function.comp_apply,F]
    ring
  refine lintegral_congr fun x => ?_
  have hm : Measurable (fun z => ENNReal.ofReal (W.k s e (x,z)) * β z) :=
    (hk.comp (measurable_const.prodMk measurable_id)).mul hβ
  rw [act,← lintegral_const_mul _ hm]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply,F]
  ring

/-- Conditional propagation through one interval with any past test. -/
theorem propagate (h : s < e) {G : Path → ℝ≥0∞} (hG : Past (rate P) s G)
    {β : State → ℝ≥0∞} (hβ : Measurable β) :
    (∫⁻ ω, G ω * (W.N s e ω * β (OU.x (rate P) e ω)) ∂law) =
      ∫⁻ ω, G ω * W.act s e β (OU.x (rate P) s ω) ∂law := by
  have hs := OU.stationary (rate P) s
  have hF : Future (rate P) s (W.N s e * (β ∘ OU.x (rate P) e)) :=
    ((W.between s e h).mul (Between.slice h.le le_rfl hβ)).future le_rfl
  obtain ⟨Θ,hΘ,he⟩ := hF.markov
  have hu : Θ =ᵐ[OU.μ] W.act s e β := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hΘ (W.act_meas hβ)
    intro u hu _
    have hi : Measurable (u.indicator (1 : State → ℝ≥0∞)) := measurable_one.indicator hu
    have h₁ := he _ ((Between.slice (R := rate P) (le_refl s) (le_refl s) hi).past le_rfl le_rfl)
    have h₂ := W.ends h hi hβ
    have h₃ := hs.lintegral_comp (hi.mul hΘ)
    simp only [Pi.mul_apply,Function.comp_apply] at h₁ h₃
    rw [h₃,h₂] at h₁
    have hr (g : State → ℝ≥0∞) : (∫⁻ x, u.indicator 1 x * g x ∂OU.μ) = ∫⁻ x in u, g x ∂OU.μ := by
      rw [← lintegral_indicator hu]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ u <;> simp [hx]
    rw [hr,hr] at h₁
    exact h₁.symm
  refine (he G hG).trans (lintegral_congr_ae ?_)
  filter_upwards [hs.quasiMeasurePreserving.ae_eq_comp hu] with ω hω
  simp only [Function.comp_apply] at hω
  rw [hω]

end Weights

/-- Separate the first coordinate of a finite product. -/
theorem split_first {k : ℕ} {Z : Type} [MeasurableSpace Z] (τ : Fin (k+1) → Measure Z)
    [∀ l, IsFiniteMeasure (τ l)] {f : Z × (Fin k → Z) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f (y 0,fun l => y l.succ) ∂Measure.pi τ) =
      ∫⁻ a, ∫⁻ c, f (a,c) ∂Measure.pi (fun l => τ l.succ) ∂τ 0 := by
  refine ((measurePreserving_piFinSuccAbove τ 0).lintegral_comp hf).trans ?_
  exact lintegral_prod (μ := τ 0) (ν := Measure.pi (fun l : Fin k => τ l.succ))
    f hf.aemeasurable

/-- Increasing endpoints of the retained intervals. -/
structure Times {m : ℕ} (s e : Fin (m+1) → ℝ) : Prop where
  slab : ∀ l, s l < e l
  gap : ∀ l : Fin m, e l.castSucc < s l.succ

theorem Times.tail {m : ℕ} {s e : Fin (m+2) → ℝ} (h : Times s e) :
    Times (fun l : Fin (m+1) => s l.succ) (fun l => e l.succ) :=
  ⟨fun l => h.slab l.succ,fun l => h.gap l.succ⟩

theorem Times.order {m : ℕ} {s e : Fin (m+1) → ℝ} (h : Times s e) : s 0 < e (Fin.last m) := by
  induction m with
  | zero => exact h.slab 0
  | succ m ih =>
    exact (h.slab 0).trans ((h.gap 0).trans (ih h.tail))

namespace Weights

section Body
variable {m : ℕ} (s e : Fin (m+1) → ℝ) (φ : Fin (m+1) → Skeleton → ℝ≥0∞) (β : State → ℝ≥0∞)

def slabs (ω : Path) := ∏ l, W.N (s l) (e l) ω
def gaps (ω : Path) := ∏ l : Fin m, W.N (e l.castSucc) (s l.succ) ω
def tests (ω : Path) := ∏ l, φ l (lineRead P (s l) (e l) ω)

def body (ω : Path) : ℝ≥0∞ :=
  W.slabs s e ω * W.gaps s e ω * tests (P := P) s e φ ω * β (OU.x (rate P) (e (Fin.last m)) ω)

def edges (y : Fin (m+1) → Skeleton) : ℝ≥0∞ := ∏ l : Fin m, ENNReal.ofReal
  (W.k (e l.castSucc) (s l.succ) (value (y l.castSucc) (e l.castSucc),value (y l.succ) (s l.succ)))

def onPieces (y : Fin (m+1) → Skeleton) : ℝ≥0∞ :=
  W.edges s e y * (∏ l, φ l (y l)) * β (value (y (Fin.last m)) (e (Fin.last m)))

variable {s e φ β}

theorem edges_meas : Measurable (W.edges s e) :=
  Finset.measurable_fun_prod _ fun _ _ => ((W.kernel _ _).comp
    (((value_at _).comp (measurable_pi_apply _)).prodMk
      ((value_at _).comp (measurable_pi_apply _)))).ennreal_ofReal

theorem onPieces_meas (hφ : ∀ l, Measurable (φ l)) (hβ : Measurable β) :
    Measurable (W.onPieces s e φ β) :=
  (W.edges_meas.mul (Finset.measurable_fun_prod _ fun l _ =>
    (hφ l).comp (measurable_pi_apply _))).mul (hβ.comp ((value_at _).comp (measurable_pi_apply _)))

end Body

section Peel
variable {m : ℕ} (s e : Fin (m+2) → ℝ) (φ : Fin (m+2) → Skeleton → ℝ≥0∞) (β : State → ℝ≥0∞)

theorem slabs_succ (ω : Path) : W.slabs s e ω = W.N (s 0) (e 0) ω *
    W.slabs (fun l : Fin (m+1) => s l.succ) (fun l => e l.succ) ω := Fin.prod_univ_succ _

theorem gaps_succ (ω : Path) : W.gaps s e ω = W.N (e 0) (s 1) ω *
    W.gaps (fun l : Fin (m+1) => s l.succ) (fun l => e l.succ) ω := Fin.prod_univ_succ _

theorem body_succ (ω : Path) : W.body s e φ β ω =
    (W.N (s 0) (e 0) ω * φ 0 (lineRead P (s 0) (e 0) ω)) * (W.N (e 0) (s 1) ω *
      W.body (fun l : Fin (m+1) => s l.succ) (fun l => e l.succ) (fun l => φ l.succ) β ω) := by
  unfold body
  rw [slabs_succ,gaps_succ,tests,Fin.prod_univ_succ]
  change _ * β (OU.x (rate P) (e (Fin.last m).succ) ω) = _
  unfold tests
  ring

theorem onPieces_succ (y : Fin (m+2) → Skeleton) : W.onPieces s e φ β y =
    φ 0 (y 0) * (ENNReal.ofReal (W.k (e 0) (s 1) (value (y 0) (e 0),value (y 1) (s 1))) *
      W.onPieces (fun l : Fin (m+1) => s l.succ) (fun l => e l.succ) (fun l => φ l.succ) β
        (fun l => y l.succ)) := by
  have he : W.edges s e y = ENNReal.ofReal
      (W.k (e 0) (s 1) (value (y 0) (e 0),value (y 1) (s 1))) *
      W.edges (fun l : Fin (m+1) => s l.succ) (fun l => e l.succ) (fun l => y l.succ) :=
    Fin.prod_univ_succ _
  unfold onPieces
  rw [he,Fin.prod_univ_succ (fun l => φ l (y l))]
  change _ * β (value (y (Fin.last m).succ) (e (Fin.last m).succ)) = _
  ring

end Peel

theorem slab_total {m : ℕ} {s e : Fin (m+1) → ℝ} (h : Times s e) :
    W.N (s 0) (e (Fin.last m)) =ᵐ[law] fun ω => W.slabs s e ω * W.gaps s e ω := by
  induction m with
  | zero =>
    refine ae_of_all _ fun ω => ?_
    simp [slabs,gaps]
  | succ m ih =>
    have h₁ := W.mul (s 0) (e 0) (e (Fin.last (m+1))) (h.slab 0)
      ((h.gap 0).trans h.tail.order)
    have h₂ := W.mul (e 0) (s 1) (e (Fin.last (m+1))) (h.gap 0) h.tail.order
    filter_upwards [h₁,h₂,ih h.tail] with ω h₁ h₂ h₃
    rw [h₁,Pi.mul_apply,h₂,Pi.mul_apply,slabs_succ,gaps_succ]
    change W.N (s 0) (e 0) ω * (W.N (e 0) (s 1) ω *
      W.N (s (Fin.succ 0)) (e (Fin.last m).succ) ω) = _
    rw [h₃]
    ring

theorem slab_integral (h : s < e) {f β : State → ℝ≥0∞} {φ : Skeleton → ℝ≥0∞}
    (hf : Measurable f) (hφ : Measurable φ) (hβ : Measurable β) :
    (∫⁻ ω, f (OU.x (rate P) s ω) * (W.N s e ω * φ (lineRead P s e ω)) *
      β (OU.x (rate P) e ω) ∂law) =
      ∫⁻ y, f (value y s) * φ y * β (value y e) ∂W.piece s e := by
  have hm : Measurable (fun y : Skeleton => f (value y s) * φ y * β (value y e)) :=
    ((hf.comp (value_at s)).mul hφ).mul (hβ.comp (value_at e))
  rw [W.piece_lintegral s e hm]
  apply lintegral_congr_ae
  filter_upwards [line_value P h.le s,line_value P h.le e] with ω h₁ h₂
  have hs : clamp s e s = s := max_eq_left (min_le_right _ _)
  have he : clamp s e e = e := by rw [clamp,min_self,max_eq_right h.le]
  rw [h₁,h₂,hs,he]
  ring

/-- The path measure on all retained intervals, tested at the first
entrance. The later part is a future functional of that entrance. -/
theorem chain {m : ℕ} {s e : Fin (m+1) → ℝ} {φ : Fin (m+1) → Skeleton → ℝ≥0∞}
    {β : State → ℝ≥0∞} (h : Times s e) (hφ : ∀ l, Measurable (φ l)) (hβ : Measurable β) :
    Future (rate P) (s 0) (W.body s e φ β) ∧ ∀ f : State → ℝ≥0∞, Measurable f →
      (∫⁻ ω, f (OU.x (rate P) (s 0) ω) * W.body s e φ β ω ∂law) =
        ∫⁻ y, f (value (y 0) (s 0)) * W.onPieces s e φ β y
          ∂Measure.pi (fun l => W.piece (s l) (e l)) := by
  induction m with
  | zero =>
    have hb : W.body s e φ β = (W.N (s 0) (e 0) * (φ 0 ∘ lineRead P (s 0) (e 0))) *
        (β ∘ OU.x (rate P) (e 0)) := by
      funext ω
      simp [body,slabs,gaps,tests]
    have h₀ := h.slab 0
    constructor
    · rw [hb]
      exact (((W.between _ _ h₀).mul (read_between (hφ 0) _ _)).mul
        (Between.slice h₀.le le_rfl hβ)).future le_rfl
    intro f hf
    have hfin : ∀ l, IsFiniteMeasure (W.piece (s l) (e l)) := fun l => W.piece_finite (h.slab l)
    let g := fun a : Skeleton => f (value a (s 0)) * φ 0 a * β (value a (e 0))
    have hg : Measurable (fun p : Skeleton × (Fin 0 → Skeleton) => g p.1) :=
      (((hf.comp (value_at _)).mul (hφ 0)).mul (hβ.comp (value_at _))).comp measurable_fst
    have hs := split_first (fun l => W.piece (s l) (e l)) hg
    simp only [lintegral_const,Measure.pi_univ,Finset.univ_eq_empty,Finset.prod_empty,mul_one] at hs
    refine Eq.trans ?_ ((W.slab_integral h₀ hf (hφ 0) hβ).trans (hs.symm.trans ?_))
    · refine lintegral_congr fun ω => ?_
      rw [hb]
      simp only [Pi.mul_apply,Function.comp_apply]
      ring
    refine lintegral_congr fun y => ?_
    simp [onPieces,edges,g,mul_assoc]
  | succ m ih =>
    obtain ⟨hF,hI⟩ := ih (φ := fun l => φ l.succ) h.tail (fun l => hφ l.succ)
    have hfin : ∀ l, IsFiniteMeasure (W.piece (s l) (e l)) := fun l => W.piece_finite (h.slab l)
    let B := W.body (fun l : Fin (m+1) => s l.succ) (fun l => e l.succ) (fun l => φ l.succ) β
    let S := W.N (s 0) (e 0) * (φ 0 ∘ lineRead P (s 0) (e 0))
    have hb : W.body s e φ β = S * (W.N (e 0) (s 1) * B) := funext (W.body_succ s e φ β)
    have h₀ := h.slab 0
    have h₁ : e 0 < s 1 := h.gap 0
    have hS : Between (rate P) (s 0) (e 0) S := (W.between _ _ h₀).mul (read_between (hφ 0) _ _)
    have hB : Future (rate P) (s 1) B := hF
    constructor
    · rw [hb]
      exact (hS.future le_rfl).mul (((W.between _ _ h₁).future h₀.le).mul
        (hB.mono (h₀.trans h₁).le))
    intro f hf
    obtain ⟨Θ,hΘ,hM⟩ := hB.markov
    let G := (f ∘ OU.x (rate P) (s 0)) * S
    have hG : Past (rate P) (e 0) G :=
      ((Between.slice le_rfl h₀.le hf).mul hS).past h₀.le le_rfl
    have hact (x : State) : W.act (e 0) (s 1) Θ x = ∫⁻ y : Fin (m+1) → Skeleton,
        ENNReal.ofReal (W.k (e 0) (s 1) (x,value (y 0) (s 1))) *
          W.onPieces (fun l : Fin (m+1) => s l.succ) (fun l => e l.succ) (fun l => φ l.succ) β y
          ∂Measure.pi (fun l : Fin (m+1) => W.piece (s l.succ) (e l.succ)) := by
      have hk : Measurable (fun z => ENNReal.ofReal (W.k (e 0) (s 1) (x,z))) :=
        ((W.kernel _ _).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      have e₁ := (OU.stationary (rate P) (s 1)).lintegral_comp (hk.mul hΘ)
      have e₂ := hM _ ((Between.slice (R := rate P) (le_refl (s 1)) (le_refl (s 1)) hk).past
        le_rfl le_rfl)
      exact e₁.symm.trans (e₂.symm.trans (hI _ hk))
    have hj : Measurable (fun p : Skeleton × (Fin (m+1) → Skeleton) =>
        f (value p.1 (s 0)) * (φ 0 p.1 * (ENNReal.ofReal
          (W.k (e 0) (s 1) (value p.1 (e 0),value (p.2 0) (s 1))) *
          W.onPieces (fun l : Fin (m+1) => s l.succ) (fun l => e l.succ)
            (fun l => φ l.succ) β p.2))) := by
      refine ((hf.comp (value_at _)).comp measurable_fst).mul (((hφ 0).comp measurable_fst).mul
        (Measurable.mul ?_ ((W.onPieces_meas (fun l => hφ l.succ) hβ).comp measurable_snd)))
      exact ((W.kernel _ _).comp (((value_at _).comp measurable_fst).prodMk
        ((value_at _).comp ((measurable_pi_apply _).comp measurable_snd)))).ennreal_ofReal
    calc
      _ = ∫⁻ ω, (G * W.N (e 0) (s 1)) ω * B ω ∂law := by
        refine lintegral_congr fun ω => ?_
        rw [hb]
        simp only [G,Pi.mul_apply,Function.comp_apply]
        ring
      _ = ∫⁻ ω, G ω * (W.N (e 0) (s 1) ω * Θ (OU.x (rate P) (s 1) ω)) ∂law := by
        rw [hM _ ((hG.mono h₁.le).mul ((W.between _ _ h₁).past h₁.le le_rfl))]
        exact lintegral_congr fun ω => mul_assoc _ _ _
      _ = ∫⁻ ω, G ω * W.act (e 0) (s 1) Θ (OU.x (rate P) (e 0) ω) ∂law := W.propagate h₁ hG hΘ
      _ = ∫⁻ a, f (value a (s 0)) * φ 0 a * W.act (e 0) (s 1) Θ (value a (e 0))
          ∂W.piece (s 0) (e 0) := W.slab_integral h₀ hf (hφ 0) (W.act_meas hΘ)
      _ = _ := by
        rw [lintegral_congr fun y => congrArg _ (W.onPieces_succ s e φ β y)]
        refine Eq.trans ?_ (split_first (fun l => W.piece (s l) (e l)) hj).symm
        refine lintegral_congr fun a => ?_
        rw [hact]
        have hm : Measurable (fun y : Fin (m+1) → Skeleton => ENNReal.ofReal
            (W.k (e 0) (s 1) (value a (e 0),value (y 0) (s 1))) *
            W.onPieces (fun l : Fin (m+1) => s l.succ) (fun l => e l.succ)
              (fun l => φ l.succ) β y) :=
          (((W.kernel _ _).comp (measurable_const.prodMk
            ((value_at _).comp (measurable_pi_apply _)))).ennreal_ofReal).mul
            (W.onPieces_meas (fun l => hφ l.succ) hβ)
        rw [← lintegral_const_mul _ hm]
        exact lintegral_congr fun y => mul_assoc _ _ _

end Weights

end Ordered.RingLoop.Paths
end
