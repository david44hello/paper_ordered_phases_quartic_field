-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltCollar

/-! The collar inputs on the ring graph from the separate statements of Section 20.
The constant is chosen before the radius and the ring count. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

variable {lam mu b : ℝ}

theorem weight_mono {k : ℕ} {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ}
    {a v : Fin k → ℝ} {M A c c' : ℝ} (h : Weight G L a v M A c) (hA : 0 ≤ A) (hc : c ≤ c') :
    Weight G L a v M A c' :=
  { h with
    positive := fun i => ⟨(h.positive i).1,(h.positive i).2.trans hc⟩
    area := h.area.trans (mul_le_mul_of_nonneg_right hc hA)
    change := fun i => (h.change i).trans
      (mul_le_mul_of_nonneg_right hc (h.positive i).1.le) }

theorem collar_inputs (hl : 0 < lam) (mu : ℝ) (T₀ : ScaleEvolution.Calculus) (hb : 0 < b) :
    ∃ g : ℝ, ∀ (B : Budget), withConstants B = B → ∀ (R : ℝ) (K : Kernel R B), 8 ≤ R →
      ∀ (n : ℕ) (hn : 2 ≤ n), ∃ lower : ℕ, ∀ j ≥ lower, ∀ x ∈ Icc (1:ℝ) 5, ∃ d c : ℝ, c ≤ g ∧
        Nonempty ((graph K hn hl mu j).Data (ramp R hb) x d c) := by
  obtain ⟨d₀,hw⟩ := ring_windows hl mu hb
  obtain ⟨c₁,hv⟩ := ring_weight hl mu hb
  obtain ⟨c₂,hs⟩ := ring_spins hl mu hb
  obtain ⟨s,hs'⟩ := Finset.exists_le ({c₁,c₂,lam*5,lam⁻¹} : Finset ℝ)
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq] at hs'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs'
  obtain ⟨c',hr⟩ := rough_path s
  obtain ⟨d,hd⟩ := poly_bounds s c'
  obtain ⟨D,hD⟩ := exists_backward s c' d
  obtain ⟨g,hg⟩ := Finset.exists_le ({32000*d₀^7/32,s,D,0} : Finset ℝ)
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq] at hg
  obtain ⟨g₁,g₂,g₃,g₄⟩ := hg
  have hle : s ≤ 32*g := by linarith
  refine ⟨g,fun B hB R K hR n hn => ?_⟩
  obtain ⟨j₁,hw⟩ := hw B hB R K hR n hn
  obtain ⟨j₂,hv⟩ := hv B hB R K hR n hn
  obtain ⟨j₃,hs⟩ := hs B hB R K hR n hn
  refine ⟨max j₁ (max j₂ j₃),fun j hj x hx => ⟨d₀,g,le_rfl,?_⟩⟩
  obtain ⟨W,hW⟩ := hw j ((le_max_left _ _).trans hj) x hx
  obtain ⟨L,T,A₀,hT,hA,hf,hlaw,hwick,hv⟩ := hv j (((le_max_left _ _).trans (le_max_right _ _)).trans hj)
  obtain ⟨v,M,hM⟩ := hv x hx
  obtain ⟨hs₁,hs₂,hs₃⟩ := hs j (((le_max_right _ _).trans (le_max_right _ _)).trans hj) x hx
  let Q := graph K hn hl mu j
  have hr₀ : 0 < R := by linarith
  have hx₀ : 0 < x := zero_lt_one.trans_le hx.1
  have hp (i) : (ramp R hb).patch x (Q.time i) ∈ Icc (1:ℝ) 5 :=
    (ramp R hb).patch_mem hr₀ hx (Q.ht i)
  have hk (i) : 0 < Q.k (fun _ => x) i := mul_pos hl hx₀
  have hq (i) : 0 < Q.k ((ramp R hb).patch x) i := mul_pos hl (zero_lt_one.trans_le (hp i).1)
  have hA' : 0 ≤ area R := area_nonneg R
  have hM' := weight_mono hM hA' h₁
  have hset (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : Setting Q.G L T
      (Collars.Grid.interpolate (Q.k fun _ => x) (Q.k ((ramp R hb).patch x)) u)
      (Q.G.residual (collect Q.F) (Q.k ((ramp R hb).patch x)) (Q.b ((ramp R hb).patch x)))
      (Q.k (fun _ => x) - Q.k ((ramp R hb).patch x)) v A₀ M (area R) s := {
    heat := hT
    heat_le := hA.trans h₁
    free := hf
    prob := Q.probability
    law := hlaw
    wick := hwick
    quartic := fun i => by
      have hy := hp i
      change _ ≤ (1-u)*(lam*_) + u*(lam*x) ∧ (1-u)*(lam*_) + u*(lam*x) ≤ _
      have h1 : 0 ≤ 1-u := by linarith [hu.2]
      have e1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy.1 hl.le) h1
      have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy.2 hl.le) h1
      have e3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.1 hl.le) hu.1
      have e4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.2 hl.le) hu.1
      have e5 : s⁻¹ ≤ lam := inv_le_of_inv_le₀ hl h₄
      constructor <;> linarith
    bare := fun i => (hs₂ i).trans h₂
    pair := fun i l => (hs₃ u hu i l).trans h₂
    weight := hM' }
  exact ⟨{
    probability := Q.probability
    wick := hwick
    windows := W
    images := hW
    dominates := by linarith
    positive_k := hk
    positive_l := hq
    spin_k := fun i => (hs₁ i).trans (h₂.trans hle)
    spin_l := fun i => by
      have h := hs₃ 1 (right_mem_Icc.mpr zero_le_one) i i
      rw [pair_diagonal] at h
      have he : Collars.Grid.interpolate (Q.k fun _ => x) (Q.k ((ramp R hb).patch x)) 1 =
          Q.k fun _ => x := by funext i; simp [Collars.Grid.interpolate]
      rw [he] at h
      exact h.trans (h₂.trans hle)
    M := M
    mass := hM.mass_pos.le
    localized := hM'.area.trans (mul_le_mul_of_nonneg_right hle hA')
    equations := fun u hu => by
      have hset := hset u (Ioo_subset_Icc_self hu)
      obtain ⟨Ω,mΩ,P,⟨F⟩⟩ := exists_flow T₀ Q.G hset
      have hrough := hr Q.G hset F
      obtain ⟨Z,hZ⟩ := hD g g₃ Q.G hset F fun t ht => ⟨fun y hy => ⟨(hrough t ht).1 y hy,
        hd Q.G hset F.prob t ht _ ((hrough t ht).1 y hy)⟩,(hrough t ht).2⟩
      obtain ⟨N,i₁,i₂,hN⟩ := exists_coefficients Q.G _ _ _ v hu hset F Z hZ
      exact ⟨_,inferInstance,inferInstance,Z,N,i₁,i₂,hN⟩ }⟩

end Ordered.Profile.Built
end
