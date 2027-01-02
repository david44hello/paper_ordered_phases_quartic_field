-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltCubesGauss
public import Ordered.Proofs.ProfileTorus

/-! The finite tori and their free Gaussian dilation. The large torus has mass one, and the substitution by the square root of p gives the torus of spacing ε/p. No limit is involved. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars

variable {p ε : ℝ}

/-- The lattice function of squared mass p⁻² at spacing ε. -/
def volumeMassive (h : 0 < ε/p) (z : QuarticField.Site) : ℝ :=
  p⁻¹ * (Charts.Cubic.reference h).E z

theorem volume_massive (hp : 0 < p) (hε : 0 < ε) (h : 0 < ε/p) :
    IsMassive (p^(-2:ℤ)) ε (volumeMassive h) where
  summable := (cubes_isGreen h).summable.mul_left _
  nonneg z := mul_nonneg (inv_pos.mpr hp).le ((cubes_isGreen h).nonneg z)
  equation z := by
    have he := (cubes_isGreen h).equation z
    unfold volumeMassive
    have hs : ∀ a b c : ℝ, 2*(p⁻¹*a) - p⁻¹*b - p⁻¹*c = p⁻¹*(2*a-b-c) := fun a b c => by ring
    simp only [hs,← Finset.mul_sum]
    rw [one_mul] at he
    have h2 (x : ℝ) : x^(-2:ℤ) = (x^2)⁻¹ := by rw [zpow_neg]; norm_cast
    have h3 (x : ℝ) : x^(-3:ℤ) = (x^3)⁻¹ := by rw [zpow_neg]; norm_cast
    simp only [h2,h3] at he ⊢
    by_cases hz : z = 0
    · rw [if_pos hz] at he ⊢
      have := congrArg (p^(-3:ℤ) * ·) he
      simp only [h3] at this
      field_simp at this ⊢
      linarith
    · rw [if_neg hz] at he ⊢
      have := congrArg (p^(-3:ℤ) * ·) he
      simp only [h3,mul_zero] at this
      field_simp at this ⊢
      linarith

theorem volume_rows (hp : 0 < p) (h : 0 < ε/p) :
    (rowsOf ε (volumeMassive h)).dilate p = rowsOf (ε/p) (Charts.Cubic.reference h).E := by
  have h₂ (a b c : ℝ) : (p⁻¹^2*a) * (p⁻¹^2*b) * (p⁻¹^2*c) = p⁻¹^6 * (a*b*c) := by ring
  unfold rowsOf volumeMassive Reference.dilate
  simp only [mul_pow,h₂,tsum_mul_left]
  congr 1
  · field_simp
  · field_simp
  · field_simp
  · field_simp

/-- The free substitution, for any two free laws with these volumes and conductances. -/
theorem volume_change {k : ℕ} (hp : 0 < p) {G F : Collars.Grid (Fin k)} {J : Fin k → Fin k → ℝ}
    {S : Fin k → Fin k → ℝ} (hG : Free G J) (hF : Free F S) (hw : ∀ i, G.w i = p^3 * F.w i)
    (hJ : ∀ i j, J i j = p * S i j) (γ : ℝ) :
    ∃ norm : ℝ, ∀ f : (Fin k → ℝ) → ℝ, (∫ x, f x ∂F.μ) =
      ∫ x, exp (norm - massChange p * Scale.single G.w (fun i => Scale.wick γ (x i) false)) *
        f (fun i => √p * x i) ∂G.μ := by
  obtain ⟨a,ha,hf⟩ := hG.mean
  obtain ⟨b,hb,hg⟩ := hF.mean
  have hs := Real.sqrt_pos.mpr hp
  let r := |(√p ^ Module.finrank ℝ (Fin k → ℝ))⁻¹|
  have hr : 0 < r := abs_pos.mpr (inv_pos.mpr (pow_pos hs _)).ne'
  refine ⟨log (b/(a*r)) - massChange p * (∑ i, G.w i) * γ,fun f => ?_⟩
  have hx (x : Fin k → ℝ) : quadratic F.w S (√p • x) =
      quadratic G.w J x + massChange p * ∑ i, G.w i * x i^2 := by
    unfold quadratic massChange
    simp only [Pi.smul_apply,smul_eq_mul,hw,hJ]
    have h₁ : (∑ i, F.w i * (√p * x i)^2) = p * ∑ i, F.w i * x i^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_pow,Real.sq_sqrt hp.le]; ring
    have h₂ : (∑ i, ∑ j, S i j * (√p * x i - √p * x j)^2) =
        p * ∑ i, ∑ j, S i j * (x i - x j)^2 := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [← mul_sub,mul_pow,Real.sq_sqrt hp.le]; ring
    have h₃ : (∑ i, p^3 * F.w i * x i^2) = p^3 * ∑ i, F.w i * x i^2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h₄ : (∑ i, ∑ j, p * S i j * (x i - x j)^2) = p * ∑ i, ∑ j, S i j * (x i - x j)^2 := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h₁,h₂,h₃,h₄]
    field_simp
    ring
  have hi := Measure.integral_comp_smul (volume : Measure (Fin k → ℝ))
    (fun x => exp (-quadratic F.w S x) * f x) √p
  have he (x : Fin k → ℝ) : exp (-quadratic G.w J x) *
      (exp (log (b/(a*r)) - massChange p * (∑ i, G.w i) * γ - massChange p *
        Scale.single G.w (fun i => Scale.wick γ (x i) false)) * f (fun i => √p * x i)) =
      b/(a*r) * (exp (-quadratic F.w S (√p • x)) * f (√p • x)) := by
    have hh : Scale.single G.w (fun i => Scale.wick γ (x i) false) =
        (∑ i, G.w i * x i^2) - (∑ i, G.w i) * γ := by
      unfold Scale.single Scale.wick
      rw [Finset.sum_mul,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [hh,hx,← mul_assoc,← Real.exp_add]
    rw [show -quadratic G.w J x + (log (b/(a*r)) - massChange p * (∑ i, G.w i) * γ -
        massChange p * ((∑ i, G.w i * x i^2) - (∑ i, G.w i) * γ)) =
        log (b/(a*r)) + -(quadratic G.w J x + massChange p * ∑ i, G.w i * x i^2) by ring,
      Real.exp_add,Real.exp_log (div_pos hb (mul_pos ha hr)),mul_assoc]
    rfl
  rw [hf,hg]
  simp only [he]
  rw [integral_const_mul,hi,smul_eq_mul]
  change b * _ = a * (b/(a*r) * (r * _))
  field_simp

/-- One dilation, for every even size and every spacing. -/
theorem volume_dilation {H : ℝ} {m : ℕ} (hm : 2 ≤ m) (hε : 0 < ε) (hp : 0 < p)
    (hH : ((2*m:ℕ):ℝ)*ε = H) : ∃ D : Dilation H p, Dilated D m ε := by
  classical
  have : NeZero (2*m) := ⟨by omega⟩
  let label : Fin (Fintype.card (Collars.Site (2*m))) ≃ Collars.Site (2*m) := (Fintype.equivFin _).symm
  have h := div_pos hε hp
  obtain ⟨G,hG⟩ := cubes_torus hm hε label
  obtain ⟨F,hF⟩ := cubes_torus hm h label
  obtain ⟨c,hc⟩ := volume_change hp hG.free hF.free
    (fun i => by rw [hG.volume,hF.volume]; field_simp)
    (fun i j => by split_ifs <;> [field_simp; simp]) (rowsOf ε (volumeMassive h)).γ
  have hv : (∑ i, G.w i) = H^3 := by
    simp only [hG.volume]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_congr label,nsmul_eq_mul,← hH]
    simp [Collars.Site,ZMod.card]
    ring
  refine ⟨⟨_,F,G,rowsOf ε (volumeMassive h),rowsOf ε (Charts.Cubic.reference hε).E,c,
    fun i => by rw [hG.volume,hF.volume]; field_simp,hv,fun f _ => hc f⟩,
    hH,⟨label,hG,?_⟩,_,volume_massive hp hε h,rfl⟩
  change CubicTorus F ((rowsOf ε (volumeMassive h)).dilate p) m label (ε/p)
  rw [volume_rows hp h]
  exact hF

theorem volume_family {H : ℝ} (hH : 0 < H) (hp : 0 < p) : ∃ D : ℕ → Dilation H p,
    (∃ (m : ℕ → ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ i, Dilated (D i) (m i) (ε i)) ∧
    ∀ N : ℕ, H = 2^N → p = 1 → ∀ n, ∃ m, Dilated (D n) m (QuarticField.mesh (n+1)) := by
  by_cases h : ∃ N : ℕ, H = 2^N ∧ p = 1
  · obtain ⟨N,hN,rfl⟩ := h
    have hs (n : ℕ) : ((2*2^(N+n+1):ℕ):ℝ) * QuarticField.mesh (n+1) = H := by
      rw [hN,QuarticField.mesh]
      push_cast
      rw [show (2:ℝ)*2^(N+n+1) = 2^N * 2^(n+1+1) by ring,mul_assoc,← mul_pow]
      norm_num
    have hm (n : ℕ) : 2 ≤ 2^(N+n+1) := by
      calc 2 = 2^1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have he (n : ℕ) : 0 < QuarticField.mesh (n+1) := by unfold QuarticField.mesh; positivity
    choose D hD using fun n => volume_dilation (hm n) (he n) one_pos (hs n)
    refine ⟨D,⟨_,_,?_,hD⟩,fun _ _ _ n => ⟨_,hD n⟩⟩
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 2)
    exact ht
  · have he (n : ℕ) : 0 < H/((2*(n+2):ℕ):ℝ) := by positivity
    choose D hD using fun n : ℕ => volume_dilation (H := H) (m := n+2) (by omega) (he n) hp
      (by have : ((2*(n+2):ℕ):ℝ) ≠ 0 := by positivity
          field_simp)
    refine ⟨D,⟨_,_,?_,hD⟩,fun N hN h1 => (h ⟨N,hN,h1⟩).elim⟩
    refine squeeze_zero (fun n => (he n).le) (fun n => ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul H)
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hH.le (by positivity) (by push_cast; linarith)

/-- The finite tori and their free Gaussian dilation. No limit is involved. -/
theorem exists_dilation : ∃ (D : ∀ H : ℝ, 0 < H → ∀ p : ℝ, 0 < p → ℕ → Dilation H p),
    (∀ H hH p hp, ∃ (m : ℕ → ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      ∀ i, Dilated (D H hH p hp i) (m i) (ε i)) ∧
    ∀ N n : ℕ, ∃ T : Torus (D (2^N) (by positivity) 1 one_pos n), Dyadic T (n+1) := by
  choose D hD hD' using fun (H : ℝ) (hH : 0 < H) (p : ℝ) (hp : 0 < p) => volume_family hH hp
  refine ⟨D,hD,fun N n => ?_⟩
  obtain ⟨m,h⟩ := hD' (2^N) (by positivity) 1 one_pos N rfl rfl n
  obtain ⟨label,hG,_⟩ := h.tori
  exact ⟨⟨m,⟨by have := hG.two; omega⟩,label,QuarticField.mesh (n+1),hG.step,h.side,
    fun i => WithLp.toLp 2 fun k => ((i k).valMinAbs : ℝ) * QuarticField.mesh (n+1),hG.free.prob⟩,
    rfl,hG,fun _ _ => rfl⟩

end Ordered.Profile.Built
end
