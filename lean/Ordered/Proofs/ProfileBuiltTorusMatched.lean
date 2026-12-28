-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltTorusLimit
public import Ordered.Proofs.ProfileBuiltMatchAttach

/-! Constant prescriptions on two sequences of cubic tori of one side have a common free limit. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Curvature Charts ScaleEvolution

/-- The four numbers converge along every sequence of tori of side H. -/
def TorusNumbers (H : ℝ) (s : Fin 4 → ℝ) : Prop :=
  ∀ X : ℕ → TorusAt H, Tendsto (fun n => (X n).ε) atTop (𝓝 0) →
    ∃ r : ℕ → Fin 4 → ℝ, (∀ n i, (X n).number i = r n) ∧
      ∀ j, Tendsto (fun n => r n j) atTop (𝓝 (s j))

variable {H : ℝ}

/-- The scale process on the torus with constant coefficients, for any side. -/
def TorusAt.data (X : TorusAt H) (hH : 0 < H) {κ r d b : ℝ} (hb : 0 < b) (h₁ : b ≤ κ)
    (h₂ : κ ≤ d) (h₃ : |r| ≤ d) (h₄ : H^3 ≤ d) : Physical.Data (Fin X.k) d (torusHeat H) b where
  G := Dyadic.mesh X.G X.label X.ε
  valid := Dyadic.valid X.cubic
  heat := by
    have := Dyadic.nonzero X.cubic
    convert torus_semigroup X.cubic hH X.side
  k _ := κ
  residual _ := r
  lower := hb
  lam _ := h₁
  upper _ := h₂
  mass _ := h₃
  vol := X.volume.trans_le h₄
  energy := by
    have h0 := (abs_nonneg r).trans h₃
    simpa [Mesh.energy,Mesh.form] using h0

def TorusAt.grid (X : TorusAt H) (hH : 0 < H) {κ r d b : ℝ} (hb : 0 < b) (h₁ : b ≤ κ)
    (h₂ : κ ≤ d) (h₃ : |r| ≤ d) (h₄ : H^3 ≤ d) :
    ScaleEvolution.Grid (torusBox H) d (torusHeat H) b :=
  ⟨Fin X.k,X.data hH hb h₁ h₂ h₃ h₄,X.cells⟩

def torus_attached (X : TorusAt H) (hH : 0 < H) {κ β d b : ℝ} (hκ : 0 < κ) {n : Fin 4 → ℝ}
    (hn : ∀ i, X.number i = n) (hb : 0 < b) (h₁ : b ≤ κ) (h₂ : κ ≤ d)
    (h₃ : |2*(β + 6*κ*n 0 - 48*κ^2*n 1)| ≤ d) (h₄ : H^3 ≤ d) :
    MatchAttached (X.law κ β hκ) (X.grid hH hb h₁ h₂ h₃ h₄) where
  J i j := if Near (X.label i) (X.label j) then X.ε else 0
  free := X.cubic.free
  e := Equiv.refl _
  w _ := rfl
  c _ _ _ := rfl
  k _ := rfl
  res i := congrArg (2 * ·) (X.residual_eq κ β hκ hn i)

def torus_free {X : ℕ → TorusAt H} (hH : 0 < H) (hX : Tendsto (fun n => (X n).ε) atTop (𝓝 0))
    {κ r : ℕ → ℝ} {d b a c : ℝ} (hb : 0 < b) (h₁ : ∀ n, b ≤ κ n) (h₂ : ∀ n, κ n ≤ d)
    (h₃ : ∀ n, |r n| ≤ d) (h₄ : H^3 ≤ d) (hκ : Tendsto κ atTop (𝓝 a))
    (hr : Tendsto (fun n => r n/2) atTop (𝓝 c)) :
    ScaleEvolution.Grid.Free (fun n => (X n).grid hH hb (h₁ n) (h₂ n) (h₃ n) h₄) (torusP hH)
      (fun _ => a) (fun _ => c) where
  heat := {
    D := 1
    pos := zero_le_one
    lower _ _ := by change (1:ℝ) ≤ 1*1; norm_num
    upper _ _ := by change √(1:ℝ) ≤ 1; simp
    densities _ := tendsto_const_nhds
    meas := torusP_measurable hH
    heat t ht := torus_strong hH hX ht }
  coupling := Converges.ae (fun n => (measurable_const : Measurable fun _ : Flat.X => κ n))
    (ae_of_all _ fun _ => hκ)
  residual := Converges.ae (fun n => (measurable_const : Measurable fun _ : Flat.X => r n/2))
    (ae_of_all _ fun _ => hr)

theorem torus_range {κ : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hκ : ∀ n, 0 < κ n)
    (h : Tendsto κ atTop (𝓝 a)) : ∃ b d : ℝ, 0 < b ∧ ∀ n, b ≤ κ n ∧ κ n ≤ d := by
  obtain ⟨d,hd⟩ := h.bddAbove_range
  obtain ⟨M,hM⟩ := (h.inv₀ ha.ne').bddAbove_range
  have h1 (n : ℕ) : (κ n)⁻¹ ≤ M := hM ⟨n,rfl⟩
  have hM0 : 0 < M := (inv_pos.mpr (hκ 0)).trans_le (h1 0)
  exact ⟨M⁻¹,d,inv_pos.mpr hM0,fun n => ⟨inv_le_of_inv_le₀ (hκ n) (h1 n),hd ⟨n,rfl⟩⟩⟩

/-- Two sequences of tori with coefficients of the same limits have a common free limit. -/
theorem torus_matched {H : ℝ} (hH : 0 < H) {s : Fin 4 → ℝ} (hs : TorusNumbers H s)
    {X Y : ℕ → TorusAt H} (hX : Tendsto (fun n => (X n).ε) atTop (𝓝 0))
    (hY : Tendsto (fun n => (Y n).ε) atTop (𝓝 0)) {κ κ' b b' : ℕ → ℝ} {a β : ℝ} (ha : 0 < a)
    (hκ : ∀ n, 0 < κ n) (hκ' : ∀ n, 0 < κ' n) (h1 : Tendsto κ atTop (𝓝 a))
    (h2 : Tendsto κ' atTop (𝓝 a)) (h3 : Tendsto b atTop (𝓝 β)) (h4 : Tendsto b' atTop (𝓝 β)) :
    Law.Matched (fun n => (X n).law (κ n) (b n) (hκ n))
      (fun n => (Y n).law (κ' n) (b' n) (hκ' n)) := by
  obtain ⟨r,hr,hl⟩ := hs X hX
  obtain ⟨r',hr',hl'⟩ := hs Y hY
  let c := β + 6*a*s 0 - 48*a^2*s 1
  let u (n : ℕ) := 2*(b n + 6*κ n*r n 0 - 48*(κ n)^2*r n 1)
  let u' (n : ℕ) := 2*(b' n + 6*κ' n*r' n 0 - 48*(κ' n)^2*r' n 1)
  have hu : Tendsto (fun n => u n/2) atTop (𝓝 c) :=
    ((h3.add ((h1.const_mul 6).mul (hl 0))).sub (((h1.pow 2).const_mul 48).mul (hl 1))).congr
      fun n => by simp only [u]; ring
  have hu' : Tendsto (fun n => u' n/2) atTop (𝓝 c) :=
    ((h4.add ((h2.const_mul 6).mul (hl' 0))).sub (((h2.pow 2).const_mul 48).mul (hl' 1))).congr
      fun n => by simp only [u']; ring
  obtain ⟨lo,hi,l0,l1⟩ := torus_range ha hκ h1
  obtain ⟨lo',hi',l0',l1'⟩ := torus_range ha hκ' h2
  obtain ⟨M,hM⟩ := (hu.const_mul 2).abs.bddAbove_range
  obtain ⟨M',hM'⟩ := (hu'.const_mul 2).abs.bddAbove_range
  have hM1 (n : ℕ) : |u n| ≤ M := by
    have := hM ⟨n,rfl⟩
    simpa [mul_div_cancel₀] using this
  have hM1' (n : ℕ) : |u' n| ≤ M' := by
    have := hM' ⟨n,rfl⟩
    simpa [mul_div_cancel₀] using this
  let d := max (max hi hi') (max (max M M') (H^3))
  have d1 (n : ℕ) : κ n ≤ d := (l1 n).2.trans ((le_max_left _ _).trans (le_max_left _ _))
  have d1' (n : ℕ) : κ' n ≤ d := (l1' n).2.trans ((le_max_right _ _).trans (le_max_left _ _))
  have d2 (n : ℕ) : |u n| ≤ d := (hM1 n).trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have d2' (n : ℕ) : |u' n| ≤ d := (hM1' n).trans
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have d3 : H^3 ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have b0 : 0 < min lo lo' := lt_min l0 l0'
  have b1 (n : ℕ) : min lo lo' ≤ κ n := (min_le_left _ _).trans (l1 n).1
  have b1' (n : ℕ) : min lo lo' ≤ κ' n := (min_le_right _ _).trans (l1' n).1
  exact matchAttached_law
    (fun n => torus_attached (X n) hH (hκ n) (hr n) b0 (b1 n) (d1 n) (d2 n) d3)
    (fun n => torus_attached (Y n) hH (hκ' n) (hr' n) b0 (b1' n) (d1' n) (d2' n) d3)
    measurable_const measurable_const (torus_free hH hX b0 b1 d1 d2 d3 h1 hu)
    (torus_free hH hY b0 b1' d1' d2' d3 h2 hu')

end Ordered.Profile.Built
end
