-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopFrame
public import Ordered.Proofs.RingLoopCutoffPlaces

/-! Section 22. The slice field with an even longitude multiplier, as a
finite Gaussian sum over independent coordinates, and its covariance. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real ProbabilityTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity.Rings
open RingModes Longitude

/-- An even longitude multiplier with values in [-1,1]. -/
structure Symbol where
  val : ℤ → ℝ
  even : ∀ k, val (-k) = val k
  bound : ∀ k, |val k| ≤ 1

namespace Symbol
instance : CoeFun Symbol (fun _ => ℤ → ℝ) := ⟨val⟩

def one : Symbol := ⟨fun _ => 1,fun _ => rfl,fun _ => by simp⟩

def mul (q r : Symbol) : Symbol where
  val k := q k * r k
  even k := by rw [q.even,r.even]
  bound k := by
    rw [abs_mul]
    exact mul_le_one₀ (q.bound k) (abs_nonneg _) (r.bound k)

theorem one_mul (q : Symbol) : one.mul q = q := by
  cases q
  simp [mul,one]

theorem mul_comm (q r : Symbol) : q.mul r = r.mul q := by
  have h : (fun k => q k * r k) = fun k => r k * q k := funext fun k => _root_.mul_comm _ _
  simp only [mul,h]

theorem one_one : one.mul one = one := one_mul _
end Symbol

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

def lineCov (i j : Fin n) (k : ℤ) := P.M.contLine k 0 (P.data.x i) (P.data.x j)

theorem lineCov_even (i j : Fin n) (k : ℤ) : lineCov P i j (-k) = lineCov P i j k := by
  simp only [lineCov,Meridian.contLine,Int.cast_neg,abs_neg]

theorem lineCov_symm (i j : Fin n) (k : ℤ) : lineCov P j i k = lineCov P i j k := by
  unfold lineCov Meridian.contLine
  exact Row.entry_symm _ _ _ _

theorem lineCov_sum (i j : Fin n) (k : ℤ) :
    ∑ r : Level n, amplitude P (k,r) i * amplitude P (k,r) j = lineCov P i j k := by
  unfold lineCov Meridian.contLine Meridian.entry
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := P.omega_pos (k,r)
  have he : √(2*P.omega (k,r)) * √(2*P.omega (k,r)) = 2*P.omega (k,r) :=
    mul_self_sqrt (by positivity)
  have hp : profile ((P.M.band r).freq |(k:ℝ)|) (2*(P.M.band r).freq |(k:ℝ)|) 0 =
      1 / (2*P.omega (k,r)) := by simp [profile,Model.omega]
  dsimp only
  rw [hp,amplitude,amplitude,div_mul_div_comm,he,real_inner_comm (P.data.x j)]
  ring

theorem angular_sum {g : ℤ → ℝ} (hg : ∀ k, g (-k) = g k) (l : ℕ) (θ φ : ℝ) :
    ∑ k ∈ low l, g k * (angular k θ * angular k φ) = cosine g l (θ-φ) := by
  let d (k : ℤ) := g k * (angular k θ * angular k φ) - g k * cos (k*(θ-φ))
  have h2 : √2 * √2 = (2:ℝ) := mul_self_sqrt (by norm_num)
  have hodd (k : ℤ) : d (-k) = -d k := by
    unfold d
    rw [hg]
    rcases lt_trichotomy k 0 with hk|rfl|hk
    · have h1 : ¬ k = 0 := hk.ne
      have h3 : ¬ 0 < k := not_lt.mpr hk.le
      simp only [angular,h1,h3,neg_eq_zero,Left.neg_pos_iff,hk,ite_true,ite_false]
      push_cast
      rw [show -(k:ℝ)*(θ-φ) = -((k:ℝ)*θ-k*φ) by ring,show (k:ℝ)*(θ-φ) = (k:ℝ)*θ-k*φ by ring,
        cos_neg,cos_sub,neg_mul,neg_mul,cos_neg,cos_neg,sin_neg,sin_neg]
      linear_combination g k * (cos (k*θ) * cos (k*φ) + sin (k*θ) * sin (k*φ)) * h2
    · simp [angular]
    · have h1 : ¬ k = 0 := hk.ne'
      have h3 : ¬ k < 0 := not_lt.mpr hk.le
      simp only [angular,h1,h3,neg_eq_zero,Left.neg_pos_iff,hk,ite_true,ite_false]
      push_cast
      rw [show -(k:ℝ)*(θ-φ) = -((k:ℝ)*θ-k*φ) by ring,show (k:ℝ)*(θ-φ) = (k:ℝ)*θ-k*φ by ring,
        cos_neg,cos_sub,neg_mul,neg_mul,neg_neg,neg_neg]
      linear_combination g k * (cos (k*θ) * cos (k*φ) + sin (k*θ) * sin (k*φ)) * h2
  have hs : ∑ k ∈ low l, d k = ∑ k ∈ low l, -d k := by
    apply Finset.sum_bij (fun k _ => -k)
    · intro k hk; simpa only [mem_low,abs_neg] using hk
    · intro i _ j _ e; exact neg_injective e
    · intro k hk; exact ⟨-k,by simpa only [mem_low,abs_neg] using hk,neg_neg _⟩
    · intro k _; rw [hodd,neg_neg]
  rw [Finset.sum_neg_distrib] at hs
  have hz : ∑ k ∈ low l, d k = 0 := by linarith
  unfold d at hz
  rw [Finset.sum_sub_distrib] at hz
  exact sub_eq_zero.mp hz

/-! ### Fields -/

def loading (q : Symbol) (c : Channel n) (x : Place n) : ℝ :=
  q c.1 * (amplitude P c x.1 * angular c.1 x.2)

def filtered (q : Symbol) (l : ℕ) (s : OU.State) (x : Place n) : ℝ :=
  ∑ c ∈ support n l, loading P q c x * s ((channel P).symm c)

theorem filtered_one (l : ℕ) (s : OU.State) (x : Place n) :
    filtered P Symbol.one l s x = field P l s x.1 x.2 := by
  simp only [filtered,loading,Symbol.one,_root_.one_mul,field]

def covar (q : Symbol) (l : ℕ) (x y : Place n) : ℝ :=
  cosine (fun k => q k * lineCov P x.1 y.1 k) l (x.2-y.2)

theorem loading_sum (q r : Symbol) (l : ℕ) (x y : Place n) :
    ∑ c ∈ support n l, loading P q c x * loading P r c y = covar P (q.mul r) l x y := by
  rw [support,Finset.sum_product,covar,← angular_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← lineCov_sum,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [loading,Symbol.mul]
    ring
  · intro k
    rw [(q.mul r).even,lineCov_even]

theorem covar_symm (q : Symbol) (l : ℕ) (x y : Place n) : covar P q l y x = covar P q l x y := by
  unfold covar cosine
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [lineCov_symm,← neg_sub x.2,mul_neg,cos_neg]

def variance (q : Symbol) (l : ℕ) (i : Fin n) := ∑ k ∈ low l, q k * lineCov P i i k

theorem covar_diag (q : Symbol) (l : ℕ) (x : Place n) : covar P q l x x = variance P q l x.1 := by
  simp [covar,cosine,variance]

theorem variance_one (l : ℕ) (i : Fin n) :
    variance P Symbol.one l i = P.M.contVariance l (P.data.x i) := by
  simp [variance,Symbol.one,Meridian.contVariance,lineCov]

/-! ### Gaussian laws -/

def noise (c : Channel n) (s : OU.State) : ℝ := s ((channel P).symm c)

theorem noise_meas (c : Channel n) : Measurable (noise P c) := measurable_pi_apply _

theorem noise_independent : iIndepFun (noise P) OU.μ := by
  have h : iIndepFun (fun (i : ℕ) (s : OU.State) => s i) OU.μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
      (fun _ => measurable_id)
  exact iIndepFun.precomp (g := (channel P).symm) (channel P).symm.injective h

theorem noise_law (c : Channel n) (a : ℝ) :
    ∃ v : ℝ≥0, (v:ℝ) = a^2 ∧ HasLaw (fun s => a * noise P c s) (gaussianReal 0 v) OU.μ := by
  have h : HasLaw (noise P c) (gaussianReal 0 1) OU.μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) _).hasLaw
  refine ⟨.mk (a^2) (sq_nonneg _) * 1,by simp,?_⟩
  simpa using gaussianReal_const_mul h a

/-- Any finite linear combination of the coordinates. -/
theorem forms (S : Finset (Channel n)) (a : Channel n → ℝ) :
    ∃ v : ℝ≥0, (v:ℝ) = ∑ c ∈ S, a c^2 ∧
      HasLaw (fun s => ∑ c ∈ S, a c * noise P c s) (gaussianReal 0 v) OU.μ :=
  sum_normals S (fun c s => a c * noise P c s) (fun c => a c^2)
    ((noise_independent P).comp (fun c x => a c * x) (fun c => by fun_prop))
    (fun c => noise_law P c _) (fun c => (noise_meas P c).const_mul _)

theorem mode_continuous (k : ℤ) : Continuous (angular k) := by
  unfold angular
  split_ifs <;> fun_prop

theorem loading_continuous (q : Symbol) (c : Channel n) (i : Fin n) :
    Continuous (fun θ => loading P q c (i,θ)) := by
  have h := mode_continuous c.1
  unfold loading
  fun_prop

theorem loading_meas (q : Symbol) (c : Channel n) : Measurable (loading P q c) := by
  have h : Measurable (fun x : Place n => amplitude P c x.1) :=
    (measurable_of_countable (amplitude P c)).comp measurable_fst
  have h' : Measurable (fun x : Place n => angular c.1 x.2) :=
    (mode_continuous c.1).measurable.comp measurable_snd
  exact (h.mul h').const_mul _

theorem filtered_meas (q : Symbol) (l : ℕ) :
    Measurable (fun p : OU.State × Place n => filtered P q l p.1 p.2) :=
  Finset.measurable_fun_sum _ fun c _ =>
    ((loading_meas P q c).comp measurable_snd).mul ((noise_meas P c).comp measurable_fst)

theorem filtered_continuous (q : Symbol) (l : ℕ) (s : OU.State) (i : Fin n) :
    Continuous (fun θ => filtered P q l s (i,θ)) :=
  continuous_finsetSum _ fun c _ => (loading_continuous P q c i).mul continuous_const

/-- Linear forms at different cutoffs and with different multipliers. -/
theorem mixed_forms (r : ℕ) (q : Fin r → Symbol) (l : Fin r → ℕ) (x : Fin r → Place n)
    (u : Fin r → ℝ) : ∃ v : ℝ≥0,
      HasLaw (fun s => ∑ i, u i * filtered P (q i) (l i) s (x i)) (gaussianReal 0 v) OU.μ := by
  let B := Finset.univ.sup l
  let a (c : Channel n) := ∑ i, if c ∈ support n (l i) then u i * loading P (q i) c (x i) else 0
  obtain ⟨v,_,h⟩ := forms P (support n B) a
  have he : (fun s => ∑ i, u i * filtered P (q i) (l i) s (x i)) =
      fun s => ∑ c ∈ support n B, a c * noise P c s := by
    funext s
    simp only [a,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle : support n (l i) ⊆ support n B := support_mono n (Finset.le_sup (Finset.mem_univ i))
    rw [filtered,Finset.mul_sum]
    simp only [ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hle]
    exact Finset.sum_congr rfl fun c _ => by rw [noise,mul_assoc]
  exact ⟨v,he.symm ▸ h⟩

theorem same_forms (r : ℕ) (q : Fin r → Symbol) (l : ℕ) (x : Fin r → Place n)
    (u : Fin r → ℝ) : ∃ v : ℝ≥0,
      (v:ℝ) = ∑ i, ∑ j, u i * u j * covar P ((q i).mul (q j)) l (x i) (x j) ∧
      HasLaw (fun s => ∑ i, u i * filtered P (q i) l s (x i)) (gaussianReal 0 v) OU.μ := by
  obtain ⟨v,hv,h⟩ := forms P (support n l) (fun c => ∑ i, u i * loading P (q i) c (x i))
  refine ⟨v,?_,?_⟩
  · have he (c : Channel n) : (∑ i, u i * loading P (q i) c (x i))^2 =
        ∑ i, ∑ j, (u i * loading P (q i) c (x i)) * (u j * loading P (q j) c (x j)) := by
      rw [sq,Finset.sum_mul_sum]
    simp only [hv,he,← loading_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
  · convert h using 2 with s
    simp only [filtered,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by rw [noise,mul_assoc]

/-- Two fields on the same slice form a Gaussian pair. -/
theorem pair (q r : Symbol) (l : ℕ) (x y : Place n) :
    GaussianPair OU.μ (fun s => filtered P q l s x) (fun s => filtered P r l s y)
      (covar P (q.mul q) l x x) (covar P (r.mul r) l y y) (covar P (q.mul r) l x y) := by
  intro u v
  obtain ⟨w,hw,h⟩ := same_forms P 2 ![q,r] l ![x,y] ![u,v]
  refine ⟨w,?_,by simpa [Fin.sum_univ_two] using h⟩
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hw
  have hs : covar P (r.mul q) l y x = covar P (q.mul r) l x y := by
    rw [covar_symm,Symbol.mul_comm]
  rw [hw,hs]
  ring

end Ordered.RingLoop
end
