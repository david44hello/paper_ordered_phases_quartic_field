-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingShift
public import Ordered.Proofs.ChartsIterated

/-! The difference of the scalar shifts of test and base on the ring graphs converges to the integral of the ring density with the regular values of the common resolvent. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Charts Curvature RingModes Annular Model Collars Pressure FiniteParts.Flux

section Algebra
variable (P : Charts.Physical)

theorem sr_chart (p a : ℝ) : exactChartB P.R P.lam P.mu P.B₁ P.J₁ p a =
    (1 - 1/(4*P.R^2) + P.dR a)/(2*p^2) - 1/2 := rfl

/-- The three coefficients of the difference of two local terms. -/
def srFirst (k k' r r' f D : ℝ) : ℝ := -3*(k-k')*D^2 - (r-r')/(2*f^2)*D
def srSecond (k k' : ℝ) : ℝ := 12*(k^2-k'^2)
def srThird (k k' : ℝ) : ℝ := 288*(k^3-k'^3)

theorem sr_amount (k k' V r r' f D H T : ℝ) :
    amount k ((V-1+r/f^2)/2) D H T - amount k' ((V-1+r'/f^2)/2) D H T =
      srFirst k k' r r' f D + srSecond k k' * H + srThird k k' * T := by
  unfold amount srFirst srSecond srThird
  ring

theorem sr_bounds {k k' r r' f D κ c c₀ : ℝ} (hk : |k| ≤ κ) (hk' : |k'| ≤ κ) (hr : |r| ≤ c) (hr' : |r'| ≤ c)
    (hf : 1 ≤ f) (hD : |D| ≤ c₀) :
    |srFirst k k' r r' f D| ≤ 6*κ*c₀^2 + c*c₀ ∧ |srSecond k k'| ≤ 24*κ^2 ∧ |srThird k k'| ≤ 576*κ^3 := by
  have h0 : 0 ≤ κ := (abs_nonneg _).trans hk
  have hc : 0 ≤ c := (abs_nonneg _).trans hr
  have hc₀ : 0 ≤ c₀ := (abs_nonneg _).trans hD
  have h1 : |k-k'| ≤ 2*κ := (abs_sub _ _).trans (by linarith)
  have h2 : |r-r'| ≤ 2*c := (abs_sub _ _).trans (by linarith)
  have hp (m : ℕ) : |k^m-k'^m| ≤ 2*κ^m := by
    refine (abs_sub _ _).trans ?_
    rw [abs_pow,abs_pow]
    linarith [pow_le_pow_left₀ (abs_nonneg _) hk m,pow_le_pow_left₀ (abs_nonneg _) hk' m]
  refine ⟨?_,?_,?_⟩
  · unfold srFirst
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_mul,abs_pow,show |(-3:ℝ)| = 3 by norm_num]
      calc
        _ ≤ 3*(2*κ)*c₀^2 := by gcongr
        _ = _ := by ring
    · rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*f^2)]
      have h3 : |r-r'|/(2*f^2) ≤ c := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 ≤ f^2 := one_le_pow₀ hf
        nlinarith
      exact mul_le_mul h3 hD (abs_nonneg _) hc
  · unfold srSecond
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 12)]
    linarith [hp 2]
  · unfold srThird
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 288)]
    linarith [hp 3]

end Algebra

variable {lam mu : ℝ} {R b : ℝ} {B : Budget} (hB : withConstants B = B) (cylinder : Cylinder R)
    (hl : 0 < lam) {v : E} (e : Motion.Axes v) (hb : 0 < b) (hb' : 4 ≤ b)
    {n m : ℕ → ℕ} (hn : ∀ i, 2 ≤ n i) (hn' : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 5)
    (hax : Tendsto a atTop (𝓝 x))
    (Z : Grids B R lam hb a)
    (hZ : ∀ i, Z.P i = graph (cylinder.forBudget B hB) (hn i) hl mu (m i))
    (hZ' : ∀ i, RingLaw (P := ⟨R,lam,mu,(cylinder.forBudget B hB).K.BR1,
      (cylinder.forBudget B hB).K.JR1,(cylinder.forBudget B hB).K.hR,hl⟩) (Z.Q i))
    (S : (metric (cylinder.forBudget B hB) hl mu).HeatFamily
      (factor (metric (cylinder.forBudget B hB) hl mu)))
    (hS : (metric (cylinder.forBudget B hB) hl mu).RingLimit width_pos (width_small _) S)

/-- The shift of one ring law in the grid of a family. -/
theorem sr_family {J : Kernel R B} {n : ℕ} (hn : 2 ≤ n) [NeZero n] {j : ℕ} {Q : Ring R lam}
    (hQ : Q = graph J hn hl mu j) (W : Q.Conformal) (hW : RingLaw (P := metric J hl mu) W)
    {q : ℝ → ℝ} (hq : Valid R q) : (W.physical hq).shift =
      ∑ y, (srGraph J hl mu j (n := n)).mesh.w y * srTerm J hl mu j q y := by
  subst hQ
  exact sr_shift W hW hq

include hb' hn' hm hx hax hZ hZ' hS in
/-- The difference of the scalar shifts of test and base on the ring graphs converges to the integral of the ring density. -/
theorem ring_scalar : ∃ d H T : Coordinates → ℝ,
    RingValues (metric (cylinder.forBudget B hB) hl mu) e S cylinder.K
      (busy (metric (cylinder.forBudget B hB) hl mu) hb) d H T ∧
    Integrable (ringDensity (cylinder.forBudget B hB) hl hb x mu d H T)
      ((metric (cylinder.forBudget B hB) hl mu).coordMeasure (factor _)) ∧
    Tendsto (fun i => (Z.KLaw ha i true).shift - (Z.KLaw ha i false).shift) atTop
      (𝓝 (∫ y, ringDensity (cylinder.forBudget B hB) hl hb x mu d H T y
        ∂(metric (cylinder.forBudget B hB) hl mu).coordMeasure (factor _))) := by
  let J := cylinder.forBudget B hB
  let P := metric J hl mu
  let F := factor P
  let ν := P.coordMeasure F
  let K := cylinder.K
  have _ (i) : NeZero (n i) := ⟨by have := hn i; omega⟩
  let g := fun i => matchGrid J hl mu (m i)
  let M := fun i => (g i).m
  let N := fun i => (g i).N
  have _ (i) : NeZero (g i).N := matchGrid_time J hl mu (m i)
  have _ (i) : NeZero (g i).m := matchGrid_angle J hl mu (m i)
  have _ (i) : NeZero (N i) := matchGrid_time J hl mu (m i)
  have _ (i) : NeZero (M i) := matchGrid_angle J hl mu (m i)
  have hM : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun i => show m i ≤ m i + 2 by omega) hm
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun i => show m i ≤ 2*(m i + 2) by omega) hm
  have hN2 (i) : 2 ≤ N i := matchGrid_two J hl mu (m i)
  let lab := fun i y => P.label (n i) (M i) (N i) y
  let G := fun i => P.ringModel F (n i) (M i) (N i)
  let c := fun i => P.partition width_pos (width_small P) (n i) (M i) (N i)
  obtain ⟨H,h4,h4'⟩ := sr_four_limit P e K S hS (n := n) (m := M) (N := N) hn hn' hM hN hN2
  obtain ⟨T,h3,h3'⟩ := sr_tri_limit P e K S hS (n := n) (m := M) (N := N) hn hn' hM hN hN2
  let d := P.ringValue e K width_pos (width_small P) S
  have hd : Converges ν (fun i y => P.srDiag F (lab i y)) d :=
    P.ring_values e K width_pos (width_small P) S hS (n := n) (m := M) (N := N) hn hn' hM hN hN2
  obtain ⟨c₀,hc₀,hnear⟩ := profile_near P width_pos (width_small P)
  have hdb (i) (y : Charts.Physical.RingSites (n i) (M i) (N i)) : |P.srDiag F y| ≤ c₀ := by
    obtain ⟨z,rfl⟩ := (position P (g i) (n i)).surjective y
    have h := hnear (matchModel J hl mu (hn i)) (g i) (matchGrid_two J hl mu (m i)) z z
    rw [near,wrap_ring P _ (g i),match_offset,zero_add,profileC_ring,abs_sub_comm] at h
    exact h
  -- the two tests
  let q₁ := fun i => (ramp R hb).patch (a i)
  let r₁ := (ramp R hb).patch x
  let r₀ := P.profile
  have ht₁ : MatchTests P (5+4/b) q₁ r₁ := by
    refine ⟨fun i => patch_profile P hb (ha i),patch_profile P hb hx,?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hax ε hε] with i hi t _
    have hh := (ramp R hb).range t
    rw [Real.dist_eq] at hi ⊢
    have he : r₁ t - q₁ i t = (ramp R hb).χ t * (x - a i) := by
      simp only [r₁,q₁,Mask.patch]
      ring
    rw [he,abs_mul,abs_of_nonneg hh.1,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans_lt hi
  have ht₀ : MatchTests P 5 (fun _ => r₀) r₀ :=
    ⟨fun _ => base_profile P,base_profile P,Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ _ _ => by simpa using hε⟩
  have ha₁ : Converges ν (fun i y => q₁ i (P.instant (lab i y).1)) (fun y => r₁ (P.clock y)) :=
    match_test_limit width_pos (width_small P) g (n := n) ht₁ hN
  have ha₀ : Converges ν (fun i y => r₀ (P.instant (lab i y).1)) (fun y => r₀ (P.clock y)) :=
    match_test_limit width_pos (width_small P) g (n := n) ht₀ hN
  have hf : Converges ν (fun i y => (G i).f (lab i y)) (fun y => F.f (P.clock y)) :=
    match_factor_limit width_pos (width_small P) g (n := n) hN
  have hfp (y) : 0 < F.f (P.clock y) := F.positive _
  have hf1 (i y) : 1 ≤ (G i).f y := (P.smooth_bounds width_pos (width_small P) _).1
  have p₁ (y) : 0 < r₁ (P.clock y) := zero_lt_one.trans_le (ht₁.limit.range _ (match_clock_mem y)).1
  have p₀ (y) : 0 < r₀ (P.clock y) := zero_lt_one.trans_le (ht₀.limit.range _ (match_clock_mem y)).1
  have hk₁ := P.k_limit ha₁ hf hfp
  have hk₀ := P.k_limit ha₀ hf hfp
  have hr₁ := P.dR_limit ha₁ p₁
  have hr₀ := P.dR_limit ha₀ p₀
  let κ := P.lam*5
  have hκ {q f : ℝ} (hq : q ∈ Icc (1:ℝ) 5) (h : 1 ≤ f) : |P.k q f| ≤ κ := by
    have h0 : 0 < P.lam*q := mul_pos P.hlam (zero_lt_one.trans_le hq.1)
    have h1 : 0 < f := zero_lt_one.trans_le h
    unfold Charts.Physical.k
    rw [abs_of_pos (div_pos h0 h1)]
    exact (div_le_self h0.le h).trans (mul_le_mul_of_nonneg_left hq.2 P.hlam.le)
  obtain ⟨c₁,hc₁⟩ := P.dR_bound
  have hbd (i) (y : Charts.Physical.RingSites (n i) (M i) (N i)) := sr_bounds
    (hκ ((ht₁.each i).range _ (P.instant_mem y.1)) (hf1 i y))
    (hκ ((ht₀.each i).range _ (P.instant_mem y.1)) (hf1 i y))
    (hc₁ _ ((ht₁.each i).range _ (P.instant_mem y.1)))
    (hc₁ _ ((ht₀.each i).range _ (P.instant_mem y.1))) (hf1 i y) (hdb i y)
  -- the three multipliers with the cell density
  let θ := fun i y => (c i).density (lab i y)
  have hθ : Converges ν θ (fun _ => 1) := Converges.ae (fun i => (c i).step (c i).density)
    (ae_of_all _ fun y => P.partition_density width_pos (width_small P) (n' := n) (m' := M) hN y)
  have hθb (i y) : |θ i y| ≤ 25^3 := by
    have h := P.partition_bounds width_pos (width_small P) (n := n i) (m := M i) (N := N i) (lab i y)
    have h0 : 0 ≤ (c i).density (lab i y) := by
      have := h.1
      by_contra! hh
      linarith
    exact (abs_of_nonneg h0).trans_le h.2
  let U1 := fun i y => srFirst (P.k (q₁ i (P.instant (lab i y).1)) ((G i).f (lab i y)))
    (P.k (r₀ (P.instant (lab i y).1)) ((G i).f (lab i y)))
    (P.dR (q₁ i (P.instant (lab i y).1))) (P.dR (r₀ (P.instant (lab i y).1)))
    ((G i).f (lab i y)) (P.srDiag F (lab i y))
  let U2 := fun i y => srSecond (P.k (q₁ i (P.instant (lab i y).1)) ((G i).f (lab i y)))
    (P.k (r₀ (P.instant (lab i y).1)) ((G i).f (lab i y)))
  let U3 := fun i y => srThird (P.k (q₁ i (P.instant (lab i y).1)) ((G i).f (lab i y)))
    (P.k (r₀ (P.instant (lab i y).1)) ((G i).f (lab i y)))
  let u1 := fun y => srFirst (P.k (r₁ (P.clock y)) (F.f (P.clock y))) (P.k (r₀ (P.clock y)) (F.f (P.clock y)))
    (P.dR (r₁ (P.clock y))) (P.dR (r₀ (P.clock y))) (F.f (P.clock y)) (d y)
  let u2 := fun y => srSecond (P.k (r₁ (P.clock y)) (F.f (P.clock y))) (P.k (r₀ (P.clock y)) (F.f (P.clock y)))
  let u3 := fun y => srThird (P.k (r₁ (P.clock y)) (F.f (P.clock y))) (P.k (r₀ (P.clock y)) (F.f (P.clock y)))
  have c1 : Converges ν U1 u1 :=
    (((Converges.const ν (-3)).mul (hk₁.sub hk₀)).mul hd.sq).sub
      (((hr₁.sub hr₀).div ((Converges.const ν 2).mul hf.sq)
        (ae_of_all _ fun y => (mul_pos two_pos (pow_pos (hfp y) 2)).ne')).mul hd)
  have c2 : Converges ν U2 u2 := (Converges.const ν 12).mul (hk₁.sq.sub hk₀.sq)
  have c3 : Converges ν U3 u3 := by
    refine ((Converges.const ν 288).mul ((hk₁.sq.mul hk₁).sub (hk₀.sq.mul hk₀))).congr
      (fun i y => ?_) (fun y => ?_)
    · simp only [U3,srThird,← pow_succ]
    · simp only [u3,srThird,← pow_succ]
  have hmul {s t A : ℝ} (h1 : |s| ≤ 25^3) (h2 : |t| ≤ A) : |s*t| ≤ 25^3*A := by
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  have s1 := ((hθ.mul c1).bounded_strong (M := 25^3*(6*κ*c₀^2+c₁*c₀))
    (fun i y => hmul (hθb i y) (hbd i (lab i y)).1)).two_one
  have s2 := h4.weight (hθ.mul c2) (M := 25^3*(24*κ^2))
    (fun i => ae_of_all _ fun y => hmul (hθb i y) (hbd i (lab i y)).2.1)
  have s3 := h3.weight (hθ.mul c3) (M := 25^3*(576*κ^3))
    (fun i => ae_of_all _ fun y => hmul (hθb i y) (hbd i (lab i y)).2.2)
  have s := (s1.add s2).add s3
  have hlim (y) : 1*u1 y + 1*u2 y*H y + 1*u3 y*T y = ringDensity J hl hb x mu d H T y := by
    set t := P.clock y with ht
    by_cases hy : (ramp R hb).χ t = 0
    · have he : (ramp R hb).patch x t = profile R t := by rw [Mask.patch,hy,zero_mul,add_zero]
      have h1 : r₁ t = r₀ t := he
      have h2 : ringDensity J hl hb x mu d H T y = 0 := by
        change ringTerm J mu t ((ramp R hb).patch x t) _ _ _ - ringTerm J mu t (profile R t) _ _ _ = 0
        rw [he,sub_self]
      rw [h2]
      simp only [u1,u2,u3,srFirst,srSecond,srThird,← ht,h1,sub_self]
      ring
    · have hp : F.f t = profile R t := busy_factor P hb hb' (match_clock_mem y) hy
      change _ = amount (lam*(ramp R hb).patch x t/profile R t)
          (exactChartB P.R P.lam P.mu P.B₁ P.J₁ (profile R t) ((ramp R hb).patch x t)) (d y) (H y) (T y) -
        amount (lam*profile R t/profile R t)
          (exactChartB P.R P.lam P.mu P.B₁ P.J₁ (profile R t) (profile R t)) (d y) (H y) (T y)
      have h0 : profile R t ≠ 0 := by rw [← hp]; exact (F.positive t).ne'
      have hc (z : ℝ) : exactChartB P.R P.lam P.mu P.B₁ P.J₁ (profile R t) z =
          (((1 - 1/(4*P.R^2))/profile R t^2) - 1 + P.dR z/profile R t^2)/2 := by
        rw [sr_chart]
        field_simp
        ring
      rw [hc,hc,sr_amount]
      simp only [u1,u2,u3,← ht,hp,one_mul]
      rfl
  refine ⟨d,H,T,⟨P.ring_averages e K width_pos (width_small P) S hS,?_,?_⟩,?_,?_⟩
  · filter_upwards [h4'] with y hy hA
    have hp : F.f (P.clock y) = P.profile (P.clock y) := busy_factor P hb hb' (match_clock_mem y) hA
    have hy' := hy
    change Tendsto (fun η => common4 P e S η y - line4 K η/F.f (P.clock y) - _) _ _ at hy'
    rw [hp] at hy'
    exact hy'
  · filter_upwards [h3'] with y hy _
    exact hy
  · exact (memLp_one_iff_integrable.mp s.limit).congr (ae_of_all _ hlim)
  · have hs := s.integral_limit
    rw [integral_congr_ae (ae_of_all _ hlim)] at hs
    refine hs.congr fun i => ?_
    have e₁ : (Z.KLaw ha i true).shift = ∑ y, (G i).mesh.w y * srTerm J hl mu (m i) (q₁ i) y :=
      sr_family hl (hn i) (hZ i) (Z.Q i) (hZ' i) _
    have e₀ : (Z.KLaw ha i false).shift = ∑ y, (G i).mesh.w y * srTerm J hl mu (m i) r₀ y :=
      sr_family hl (hn i) (hZ i) (Z.Q i) (hZ' i) _
    rw [e₁,e₀,← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    refine Eq.trans ?_ ((c i).sum_eq fun y => srTerm J hl mu (m i) (q₁ i) y - srTerm J hl mu (m i) r₀ y)
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hA := sr_amount (P.k (q₁ i (P.instant (lab i y).1)) ((G i).f (lab i y)))
      (P.k (r₀ (P.instant (lab i y).1)) ((G i).f (lab i y))) ((G i).V (lab i y))
      (P.dR (q₁ i (P.instant (lab i y).1))) (P.dR (r₀ (P.instant (lab i y).1))) ((G i).f (lab i y))
      (P.srDiag F (lab i y)) (∑ z, (G i).mesh.w z * P.srFour F (lab i y) z)
      (∑ z, ∑ u, (G i).mesh.w z * (G i).mesh.w u * P.srTri F (lab i y) z u)
    change θ i y * U1 i y + θ i y * U2 i y * _ + θ i y * U3 i y * _ =
      θ i y * (srTerm J hl mu (m i) (q₁ i) (lab i y) - srTerm J hl mu (m i) r₀ (lab i y))
    refine Eq.trans ?_ (congrArg (θ i y * ·) hA.symm)
    simp only [mul_add,mul_assoc]
    rfl

end Ordered.Profile.Built
end
