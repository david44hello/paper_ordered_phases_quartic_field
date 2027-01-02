-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopCutoffNelson

/-! Section 22. L² distance between two integrated Wick polynomials on one
slice, for a change of the longitude multiplier and for the removal of the
two ends of the half circle. All bounds are uniform in the cutoff. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real ProbabilityTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity.Rings
open RingModes Longitude

/-- Second moment of a difference of actions from its covariance density. -/
theorem gap_le {T : Type} [MeasurableSpace T] {X : Interaction} (F G : GaussianSites T X)
    (ν : Measure T) [IsProbabilityMeasure ν] {A D : ℝ} (hf : F.dataBound A) (hg : G.dataBound D)
    {a g : T → T → ℝ} {M : T → ℝ}
    (ha : ∀ t s, Mean X.μ (fun z => (F.density z t - G.density z t) *
      (F.density z s - G.density z s)) (a t s))
    (hb : ∀ t s, |a t s| ≤ g t s) (hi : ∀ t, Integrable (g t) ν)
    (hM : ∀ t, (∫ s, g t s ∂ν) ≤ M t) (hMi : Integrable M ν) :
    Integrable (fun z => |F.action ν z - G.action ν z|^2) X.μ ∧
      (∫ z, |F.action ν z - G.action ν z|^2 ∂X.μ) ≤ ∫ t, M t ∂ν := by
  obtain ⟨C,hC⟩ := GaussianSites.uniform_second (T := T) A
  obtain ⟨E,hE⟩ := GaussianSites.uniform_second (T := T) D
  let P₁ := F.process (hC F hf)
  let P₂ := G.process (hE G hg)
  have hs (t : T) : Mean X.μ (fun z => (F.density z t - G.density z t)^2) (a t t) :=
    (ha t t).congr (fun z => (sq _).symm) rfl
  let P : Average.Process T X (2*C + 2*E) := {
    f := fun z t => F.density z t - G.density z t
    meas := F.site_meas.sub G.site_meas
    sq_int := fun t => (hs t).integrable
    sq_bound := fun t => by
      have h₁ := P₁.sq_int t
      have h₂ := P₂.sq_int t
      have ha := P₁.sq_bound t
      have hb := P₂.sq_bound t
      refine (integral_mono (hs t).integrable
        ((h₁.const_mul (2:ℝ)).add (h₂.const_mul (2:ℝ))) ?_).trans ?_
      · intro z
        change (F.density z t - G.density z t)^2 ≤ 2 * (F.density z t)^2 + 2 * (G.density z t)^2
        linarith [sq_nonneg (F.density z t + G.density z t)]
      · rw [integral_add' (h₁.const_mul _) (h₂.const_mul _), integral_const_mul,
          integral_const_mul]
        linarith }
  have he := P.avg_product ν P ha
  have hae : (fun z => P.avg ν z * P.avg ν z) =ᵐ[X.μ]
      fun z => |F.action ν z - G.action ν z|^2 := by
    filter_upwards [(P₁.joint ν).prod_right_ae,(P₂.joint ν).prod_right_ae] with z h₁ h₂
    have hp : P.avg ν z = F.action ν z - G.action ν z := integral_sub h₁ h₂
    rw [hp,sq_abs,sq]
  refine ⟨he.integrable.congr hae,?_⟩
  rw [← integral_congr_ae hae,he.value]
  have ht (t : T) : ‖∫ s, a t s ∂ν‖ ≤ M t :=
    (norm_integral_le_of_norm_le (hi t) (ae_of_all _ fun s => hb t s)).trans (hM t)
  exact (le_abs_self _).trans (norm_integral_le_of_norm_le hMi (ae_of_all _ ht))

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

/-- The covariance density of a difference at one cutoff. -/
def loss₀ (q r : Symbol) (l : ℕ) (B C : Vertex n) (x y : Place n) : ℝ :=
  24 * (B.L x * B.L y * covar P (q.mul q) l x y^4 - B.L x * C.L y * covar P (q.mul r) l x y^4 -
      C.L x * B.L y * covar P (q.mul r) l x y^4 + C.L x * C.L y * covar P (r.mul r) l x y^4) +
    (1/2) * (B.d x * B.d y * covar P (q.mul q) l x y^2 - B.d x * C.d y * covar P (q.mul r) l x y^2 -
      C.d x * B.d y * covar P (q.mul r) l x y^2 + C.d x * C.d y * covar P (r.mul r) l x y^2)

variable {V : OU.State → ℝ} {cut : ℕ → OU.State → ℝ} {hV : Measurable V}
  {hc : ∀ l, Measurable (cut l)}

theorem cross_mean (q r : Symbol) (l : ℕ) (B C : Vertex n) (x y : Place n) :
    Mean OU.μ (fun s => value₀ P q l B s x * value₀ P r l C s y)
      (24 * B.L x * C.L y * covar P (q.mul r) l x y^4 +
        (1/2) * B.d x * C.d y * covar P (q.mul r) l x y^2) := by
  let F : GaussianSites (Place n) (system (fun _ => 0) (fun _ _ => 0) measurable_const
    fun _ => measurable_const) := sites P q l B
  let G : GaussianSites (Place n) (system (fun _ => 0) (fun _ _ => 0) measurable_const
    fun _ => measurable_const) := sites P r l C
  have h : F.Coupled G (covar P (q.mul r) l) := pair P q r l
  have hm := F.density_product G h x y
  refine hm.congr (fun _ => rfl) ?_
  unfold GaussianSites.mixed
  have h1 : F.correction x = B.d x/2 := correction_eq P q l B x
  have h2 : G.correction y = C.d y/2 := correction_eq P r l C y
  have h3 : F.offset x = 0 := offset_zero P q l B x
  rw [h1,h2,h3]
  change 24 * B.L x * C.L y * covar P (q.mul r) l x y^4 +
    2 * (B.d x/2) * (C.d y/2) * covar P (q.mul r) l x y^2 + 0 * G.offset y = _
  ring

theorem loss_mean (q r : Symbol) (l : ℕ) (B C : Vertex n) (x y : Place n) :
    Mean OU.μ (fun s => (value₀ P q l B s x - value₀ P r l C s x) *
      (value₀ P q l B s y - value₀ P r l C s y)) (loss₀ P q r l B C x y) := by
  refine ((((cross_mean P q q l B B x y).sub (cross_mean P q r l B C x y)).sub
    (cross_mean P r q l C B x y)).add (cross_mean P r r l C C x y)).congr
      (fun s => by ring) ?_
  rw [Symbol.mul_comm r q]
  unfold loss₀
  ring

variable [NeZero n]

theorem distance_le (q r : Symbol) (l : ℕ) {B C : Vertex n} {A : ℝ} (hB : B.Bounded A)
    (hC : C.Bounded A) {g : Place n → Place n → ℝ} {M : Place n → ℝ}
    (hb : ∀ x y, |loss₀ P q r l B C x y| ≤ g x y) (hi : ∀ x, Integrable (g x) (places n))
    (hM : ∀ x, (∫ y, g x y ∂places n) ≤ M x) (hMi : Integrable M (places n)) :
    Integrable (fun s => |total P q l B s - total P r l C s|^2) OU.μ ∧
      (∫ s, |total P q l B s - total P r l C s|^2 ∂OU.μ) ≤ ∫ x, M x ∂places n := by
  let F : GaussianSites (Place n) (system (fun _ => 0) (fun _ _ => 0) measurable_const
    fun _ => measurable_const) := sites P q l B
  let G : GaussianSites (Place n) (system (fun _ => 0) (fun _ _ => 0) measurable_const
    fun _ => measurable_const) := sites P r l C
  obtain ⟨_,hf⟩ := data_bound (V := fun _ => 0) (cut := fun _ _ => 0) (hV := measurable_const)
    (hc := fun _ => measurable_const) P B hB q l
  obtain ⟨_,hg⟩ := data_bound (V := fun _ => 0) (cut := fun _ _ => 0) (hV := measurable_const)
    (hc := fun _ => measurable_const) P C hC r l
  exact gap_le F G (places n) hf hg (loss_mean P q r l B C) hb hi hM hMi

/-! ### Change of the multiplier -/

/-- Distance of a multiplier to one in the weighted coefficient norm. -/
def Close (q : Symbol) (τ : ℝ) : Prop :=
  ∀ l, ∑ k ∈ low l, ((1 - q k) / Cube.width k)^2 ≤ τ

theorem fourth_young {δ : ℝ} (hd : 0 < δ) (x y : ℝ) :
    |x^4 - y^4| ≤ 2*((x-y)^2/δ) + δ*(x^6+y^6) := by
  have h (u v : ℝ) (_ : 0 ≤ v) : 2*(|u| * v) ≤ u^2/δ + δ*v^2 := by
    have h := sq_nonneg (|u| - δ*v)
    rw [← sq_abs u]
    have he : |u|^2/δ + δ*v^2 - 2*(|u| * v) = (|u| - δ*v)^2/δ := by field_simp; ring
    linarith [div_nonneg h hd.le]
  have h1 := h (x-y) (|x|^3) (by positivity)
  have h2 := h (x-y) (|y|^3) (by positivity)
  have h3 : |x^4-y^4| ≤ 2*|x-y| * (|x|^3+|y|^3) := by
    rw [show x^4-y^4 = (x-y)*((x+y)*(x^2+y^2)) by ring,abs_mul,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ x^2+y^2),mul_comm 2,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_right (abs_add_le x y) (by positivity)).trans ?_
    rw [← sq_abs x,← sq_abs y]
    nlinarith [mul_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y)) (sq_nonneg (|x|-|y|))]
  have h4 : (|x|^3)^2 = x^6 := by rw [← pow_mul,show 3*2 = 6 by norm_num,(by decide : Even 6).pow_abs]
  have h5 : (|y|^3)^2 = y^6 := by rw [← pow_mul,show 3*2 = 6 by norm_num,(by decide : Even 6).pow_abs]
  rw [h4] at h1
  rw [h5] at h2
  linarith

theorem second_young {δ : ℝ} (hd : 0 < δ) (x y : ℝ) :
    |x^2 - y^2| ≤ (x-y)^2/δ + δ*(x^2+y^2) := by
  rw [abs_le]
  have h1 : 0 ≤ ((x-y) - δ*(x+y))^2/δ := by positivity
  have h2 : 0 ≤ ((x-y) + δ*(x+y))^2/δ := by positivity
  have e1 : ((x-y) - δ*(x+y))^2/δ = (x-y)^2/δ + δ*(x+y)^2 - 2*(x^2-y^2) := by field_simp; ring
  have e2 : ((x-y) + δ*(x+y))^2/δ = (x-y)^2/δ + δ*(x+y)^2 + 2*(x^2-y^2) := by field_simp; ring
  have h3 : δ*(x+y)^2 ≤ 2*(δ*(x^2+y^2)) := by nlinarith [mul_nonneg hd.le (sq_nonneg (x-y))]
  have h4 : 0 ≤ (x-y)^2/δ := by positivity
  constructor <;> linarith

def rowError (δ x y z : ℝ) : ℝ :=
  50 * (((x-y)^2 + (z-y)^2)/δ + δ*((x^2+x^6) + 2*(y^2+y^6) + (z^2+z^6)))

theorem symbol_loss {q : Symbol} {l : ℕ} {B : Vertex n} {A : ℝ} (hB : B.Bounded A) {δ : ℝ}
    (hd : 0 < δ) (x y : Place n) :
    |loss₀ P q Symbol.one l B B x y| ≤ A^2 * rowError δ (covar P (q.mul q) l x y)
      (covar P (q.mul Symbol.one) l x y) (covar P (Symbol.one.mul Symbol.one) l x y) := by
  set u := covar P (q.mul q) l x y
  set v := covar P (q.mul Symbol.one) l x y
  set w := covar P (Symbol.one.mul Symbol.one) l x y
  have he : loss₀ P q Symbol.one l B B x y =
      (B.L x * B.L y) * (24*((u^4-v^4) + (w^4-v^4))) +
      (B.d x * B.d y) * ((1/2)*((u^2-v^2) + (w^2-v^2))) := by
    unfold loss₀
    ring
  have hp {a c : ℝ} (ha : |a| ≤ A) (hc : |c| ≤ A) : |a*c| ≤ A^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h1 := hp (hB x).1 (hB y).1
  have h2 := hp (hB x).2 (hB y).2
  have h3 : |24*((u^4-v^4) + (w^4-v^4))| ≤ 24*(|u^4-v^4| + |w^4-v^4|) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 24)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
  have h4 : |(1/2)*((u^2-v^2) + (w^2-v^2))| ≤ (1/2)*(|u^2-v^2| + |w^2-v^2|) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (B.L x * B.L y),abs_mul (B.d x * B.d y)]
  refine (add_le_add (mul_le_mul h1 h3 (abs_nonneg _) (sq_nonneg A))
    (mul_le_mul h2 h4 (abs_nonneg _) (sq_nonneg A))).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg A)
  have a1 := fourth_young hd u v
  have a2 := fourth_young hd w v
  have a3 := second_young hd u v
  have a4 := second_young hd w v
  have b1 : 0 ≤ (u-v)^2/δ := by positivity
  have b2 : 0 ≤ (w-v)^2/δ := by positivity
  have c1 : 0 ≤ δ*u^2 := by positivity
  have c2 : 0 ≤ δ*v^2 := by positivity
  have c3 : 0 ≤ δ*w^2 := by positivity
  have c4 : 0 ≤ δ*u^6 := by positivity
  have c5 : 0 ≤ δ*v^6 := by positivity
  have c6 : 0 ≤ δ*w^6 := by positivity
  unfold rowError
  rw [add_div]
  linarith

theorem symbol_distance {q : Symbol} {τ : ℝ} (hq : Close q τ) (l : ℕ) {B : Vertex n} {A : ℝ}
    (hB : B.Bounded A) {δ : ℝ} (hd : 0 < δ) :
    Integrable (fun s => |total P q l B s - total P Symbol.one l B s|^2) OU.μ ∧
      (∫ s, |total P q l B s - total P Symbol.one l B s|^2 ∂OU.μ) ≤
        A^2 * (100 * rowSize P * (τ/δ + 2*δ)) := by
  let u (x y : Place n) := covar P (q.mul q) l x y
  let v (x y : Place n) := covar P (q.mul Symbol.one) l x y
  let w (x y : Place n) := covar P (Symbol.one.mul Symbol.one) l x y
  have t1 : ∑ k ∈ low l, (((q.mul q) k - (q.mul Symbol.one) k) / Cube.width k)^2 ≤ τ := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans (hq l)
    change ((q k * q k - q k * 1)/_)^2 ≤ _
    rw [show q k * q k - q k * 1 = -(q k) * (1 - q k) by ring,mul_div_assoc,mul_pow,neg_sq]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (q.bound k)
  have t2 : ∑ k ∈ low l, (((Symbol.one.mul Symbol.one) k - (q.mul Symbol.one) k) /
      Cube.width k)^2 ≤ τ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (hq l)
    change ((1*1 - q k*1)/_)^2 = _
    ring
  have hr := rowSize_nonneg P
  have hs : 2*π*(size P)^2 ≤ rowSize P := by
    have h1 := fullSize_nonneg (size_nonneg P) 2
    have h2 := fullSize_nonneg (size_nonneg P) 6
    have h3 := shellSize_nonneg (size_nonneg P) 2
    unfold rowSize
    linarith
  have hτ : 0 ≤ τ := (Finset.sum_nonneg fun k _ => sq_nonneg _).trans (hq l)
  have row (x : Place n) : Integrable (fun y => A^2 * rowError δ (u x y) (v x y) (w x y))
      (places n) ∧ (∫ y, A^2 * rowError δ (u x y) (v x y) (w x y) ∂places n) ≤
        A^2 * (100 * rowSize P * (τ/δ + 2*δ)) := by
    have a1 := row_symbol P (q.mul q) (q.mul Symbol.one) l x t1
    have a2 := row_symbol P (Symbol.one.mul Symbol.one) (q.mul Symbol.one) l x t2
    have i (s : Symbol) : Integrable (fun y => covar P s l x y^2 + covar P s l x y^6)
        (places n) := (row_power P s l (Or.inl rfl) x).1.add (row_power P s l (Or.inr rfl) x).1
    have r1 := row_sum P (q.mul q) l x
    have r2 := row_sum P (q.mul Symbol.one) l x
    have r3 := row_sum P (Symbol.one.mul Symbol.one) l x
    have j1 := (a1.1.add a2.1).div_const δ
    have j2 := (((i (q.mul q)).add ((i (q.mul Symbol.one)).const_mul 2)).add
      (i (Symbol.one.mul Symbol.one))).const_mul δ
    have hi : Integrable (fun y => rowError δ (u x y) (v x y) (w x y)) (places n) :=
      (j1.add j2).const_mul 50
    refine ⟨hi.const_mul _,?_⟩
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg A)
    have he : (∫ y, rowError δ (u x y) (v x y) (w x y) ∂places n) =
        50 * (((∫ y, (u x y - v x y)^2 ∂places n) + (∫ y, (w x y - v x y)^2 ∂places n))/δ +
          δ*(((∫ y, u x y^2+u x y^6 ∂places n) + 2*(∫ y, v x y^2+v x y^6 ∂places n)) +
            (∫ y, w x y^2+w x y^6 ∂places n))) := by
      unfold rowError
      rw [integral_const_mul]
      have e1 := integral_add j1 j2
      simp only [Pi.add_apply] at e1
      have e2 := integral_add a1.1 a2.1
      have e3 := integral_add ((i (q.mul q)).add ((i (q.mul Symbol.one)).const_mul 2))
        (i (Symbol.one.mul Symbol.one))
      have e4 := integral_add (i (q.mul q)) ((i (q.mul Symbol.one)).const_mul 2)
      simp only [Pi.add_apply] at e3 e4
      rw [integral_div,integral_const_mul,e2,e3,e4,integral_const_mul] at e1
      exact congrArg _ e1
    rw [he]
    have hq1 : (∫ y, (u x y - v x y)^2 ∂places n) + (∫ y, (w x y - v x y)^2 ∂places n) ≤
        2*(rowSize P*τ) := by
      have := mul_le_mul_of_nonneg_right hs hτ
      linarith [a1.2,a2.2]
    have hq2 := div_le_div_of_nonneg_right hq1 hd.le
    have hq3 : δ*(((∫ y, u x y^2+u x y^6 ∂places n) + 2*(∫ y, v x y^2+v x y^6 ∂places n)) +
        (∫ y, w x y^2+w x y^6 ∂places n)) ≤ δ*(4*rowSize P) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    refine (mul_le_mul_of_nonneg_left (add_le_add hq2 hq3) (by norm_num)).trans (le_of_eq ?_)
    ring
  have h := distance_le P q Symbol.one l hB hB
    (g := fun x y => A^2 * rowError δ (u x y) (v x y) (w x y))
    (M := fun _ => A^2 * (100 * rowSize P * (τ/δ + 2*δ)))
    (symbol_loss P hB hd) (fun x => (row x).1) (fun x => (row x).2) (integrable_const _)
  rwa [integral_const,probReal_univ,one_smul] at h

/-! ### Removal of the ends -/

def inside (ρ : ℝ) : Set (Place n) := {x | x.2 ∈ Set.Icc ρ (π-ρ)}

omit [NeZero n] in
theorem inside_meas (ρ : ℝ) : MeasurableSet (inside (n := n) ρ) :=
  measurable_snd measurableSet_Icc

def Vertex.core (B : Vertex n) (ρ : ℝ) : Vertex n where
  L := (inside ρ).indicator B.L
  d := (inside ρ).indicator B.d
  ml := B.ml.indicator (inside_meas ρ)
  md := B.md.indicator (inside_meas ρ)

omit [NeZero n] in
theorem Vertex.Bounded.core {B : Vertex n} {A : ℝ} (h : B.Bounded A) (ρ : ℝ) :
    (B.core ρ).Bounded A := by
  intro x
  have h0 : 0 ≤ A := (abs_nonneg _).trans (h x).1
  by_cases hx : x ∈ inside ρ
  · simpa only [Vertex.core,Set.indicator_of_mem hx] using h x
  · simpa only [Vertex.core,Set.indicator_of_notMem hx,abs_zero,and_self] using h0

theorem ends_mass {ρ : ℝ} (h : 0 < ρ) :
    Integrable ((inside (n := n) ρ)ᶜ.indicator (fun _ => (1:ℝ))) (places n) ∧
      (∫ x, (inside (n := n) ρ)ᶜ.indicator (fun _ => (1:ℝ)) x ∂places n) ≤ 2*ρ/π := by
  have hm : MeasurableSet (Set.Icc ρ (π-ρ))ᶜ := measurableSet_Icc.compl
  have he (i : Fin n) (θ : ℝ) : (inside (n := n) ρ)ᶜ.indicator (fun _ => (1:ℝ)) (i,θ) =
      (Set.Icc ρ (π-ρ))ᶜ.indicator (fun _ => (1:ℝ)) θ := rfl
  have hs : Sectional ((inside (n := n) ρ)ᶜ.indicator (fun _ => (1:ℝ))) := fun i => by
    simp only [he]
    exact ((integrable_const (1:ℝ)).indicator hm)
  refine ⟨hs.integrable,?_⟩
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hi : (∫ θ in (0:ℝ)..π, (Set.Icc ρ (π-ρ))ᶜ.indicator (fun _ => (1:ℝ)) θ) ≤ 2*ρ := by
    rw [intervalIntegral.integral_of_le pi_pos.le]
    have e := integral_indicator_one (μ := volume.restrict (Set.Ioc 0 π)) hm
    refine (le_of_eq e).trans ?_
    rw [measureReal_restrict_apply hm]
    have hsub : (Set.Icc ρ (π-ρ))ᶜ ∩ Set.Ioc 0 π ⊆ Set.Icc 0 ρ ∪ Set.Icc (π-ρ) π := by
      rintro θ ⟨h1,h2⟩
      by_cases h3 : ρ ≤ θ
      · right
        refine ⟨le_of_lt (lt_of_not_ge fun h4 => h1 ⟨h3,h4⟩),h2.2⟩
      · exact Or.inl ⟨h2.1.le,(not_le.mp h3).le⟩
    refine (measureReal_mono hsub (by
      refine (measure_union_lt_top ?_ ?_).ne <;> exact measure_Icc_lt_top)).trans
      ((measureReal_union_le _ _).trans (le_of_eq ?_))
    rw [Real.volume_real_Icc_of_le h.le,Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [hs.integral]
  simp only [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv,
    show (n:ℝ)⁻¹ * π⁻¹ * (n * ∫ θ in (0:ℝ)..π, (Set.Icc ρ (π-ρ))ᶜ.indicator (fun _ => (1:ℝ)) θ) =
      (∫ θ in (0:ℝ)..π, (Set.Icc ρ (π-ρ))ᶜ.indicator (fun _ => (1:ℝ)) θ)/π by field_simp]
  exact div_le_div_of_nonneg_right hi pi_pos.le

theorem core_distance (l : ℕ) {B : Vertex n} {A : ℝ} (hB : B.Bounded A) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun s => |total P Symbol.one l B s - total P Symbol.one l (B.core ρ) s|^2) OU.μ ∧
      (∫ s, |total P Symbol.one l B s - total P Symbol.one l (B.core ρ) s|^2 ∂OU.μ) ≤
        25*A^2*rowSize P*(2*ρ/π) := by
  let K (x y : Place n) := covar P (Symbol.one.mul Symbol.one) l x y
  let e : Place n → ℝ := (inside (n := n) ρ)ᶜ.indicator (fun _ => (1:ℝ))
  have he (x : Place n) : 0 ≤ e x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have split (f : Place n → ℝ) (x : Place n) : f x - (inside ρ).indicator f x = e x * f x := by
    unfold e
    by_cases hx : x ∈ inside ρ
    · rw [Set.indicator_of_mem hx,Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      ring
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_mem hx]
      ring
  have e1 (x : Place n) : e x ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) x
  have hA (x : Place n) : 0 ≤ A := (abs_nonneg _).trans (hB x).1
  have hloss (x y : Place n) : |loss₀ P Symbol.one Symbol.one l B (B.core ρ) x y| ≤
      e x * (25*A^2*(K x y^2 + K x y^6)) := by
    have h1 : loss₀ P Symbol.one Symbol.one l B (B.core ρ) x y =
        24 * ((e x * B.L x) * (e y * B.L y)) * K x y^4 +
          (1/2) * ((e x * B.d x) * (e y * B.d y)) * K x y^2 := by
      rw [← split,← split,← split,← split]
      unfold loss₀ Vertex.core K
      ring
    have hp {a c : ℝ} (ha : |a| ≤ A) (hc : |c| ≤ A) :
        |(e x * a) * (e y * c)| ≤ e x * A^2 := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (he x),abs_of_nonneg (he y),sq,mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ha ?_ (by have := he y; positivity) (hA x)) (he x)
      exact (mul_le_of_le_one_left (abs_nonneg _) (e1 y)).trans hc
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul (24:ℝ),abs_mul _ (K x y^2),abs_mul (1/2:ℝ),
      abs_of_pos (by norm_num : (0:ℝ) < 24),abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      abs_of_nonneg (by positivity : 0 ≤ K x y^4),abs_of_nonneg (by positivity : 0 ≤ K x y^2)]
    have h2 := mul_le_mul_of_nonneg_right (hp (hB x).1 (hB y).1) (by positivity : 0 ≤ K x y^4)
    have h3 := mul_le_mul_of_nonneg_right (hp (hB x).2 (hB y).2) (by positivity : 0 ≤ K x y^2)
    have h4 : 2*K x y^4 ≤ K x y^2 + K x y^6 := by
      nlinarith [mul_nonneg (sq_nonneg (K x y)) (sq_nonneg (K x y^2-1))]
    have h5 : 0 ≤ e x * A^2 := mul_nonneg (he x) (sq_nonneg A)
    have h6 := mul_le_mul_of_nonneg_left h4 h5
    have h7 : 0 ≤ (e x * A^2) * K x y^6 := mul_nonneg h5 (by positivity)
    have h8 : 0 ≤ (e x * A^2) * K x y^2 := mul_nonneg h5 (by positivity)
    linarith
  have row (x : Place n) := row_sum P (Symbol.one.mul Symbol.one) l x
  have hint (x : Place n) : Integrable (fun y => K x y^2 + K x y^6) (places n) :=
    (row_power P _ l (Or.inl rfl) x).1.add (row_power P _ l (Or.inr rfl) x).1
  obtain ⟨m1,m2⟩ := ends_mass (n := n) hρ
  have h := distance_le P Symbol.one Symbol.one l hB (hB.core ρ)
    (g := fun x y => e x * (25*A^2*(K x y^2 + K x y^6)))
    (M := fun x => e x * (25*A^2*rowSize P)) hloss
    (fun x => ((hint x).const_mul _).const_mul _) (fun x => by
      rw [integral_const_mul,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (row x) (by positivity)) (he x))
    (m1.mul_const _)
  refine ⟨h.1,h.2.trans ?_⟩
  rw [integral_mul_const,mul_comm]
  exact mul_le_mul_of_nonneg_left m2 (mul_nonneg (by positivity) (rowSize_nonneg P))

end Ordered.RingLoop
end
