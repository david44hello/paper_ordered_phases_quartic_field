-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchPotential
public import Ordered.Proofs.ProfileBuiltMatchRingLimit
public import Ordered.Proofs.ProfileBuiltRingLaw

/-! The transformed ring law is attached to the physical graph of its grid. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts Curvature RingModes Annular Model

variable {R lam : ℝ} {B : Budget} (K : Kernel R B) (hl : 0 < lam) (mu : ℝ)

theorem match_dR (z : ℝ) : Annular.d K lam mu z = (metric K hl mu).dR z := by
  unfold Annular.d
  rw [Profile.mass_eq]
  simp only [Charts.Physical.dR,Charts.Physical.B,Charts.Physical.J,Collars.dFlat]
  ring

variable {n : ℕ} (hn : 2 ≤ n) (j : ℕ) {Λ d a b : ℝ} [NeZero n]

abbrev matchGrid : Longitude.Grid (metric K hl mu).period (metric K hl mu).R :=
  full (metric K hl mu).radius_pos j

instance matchGrid_time : NeZero (matchGrid K hl mu j).N := ⟨(matchGrid K hl mu j).hN.ne'⟩
instance matchGrid_angle : NeZero (matchGrid K hl mu j).m := ⟨(matchGrid K hl mu j).hm.ne'⟩

abbrev matchModel : Model n (metric K hl mu).R (metric K hl mu).period := model K hn hl mu

theorem matchGrid_two : 2 ≤ (matchGrid K hl mu j).N := steps_full _ j

/-- The covariance of a free law on the labels of a physical graph. -/
theorem match_cov {X : Type} [MeasurableSpace X] {ν : Measure X} {k : ℕ} {G : Collars.Grid (Fin k)}
    {J : Fin k → Fin k → ℝ} (hF : Free G J) {d a b : ℝ} (H : ScaleEvolution.Grid ν d a b)
    (e : Fin k ≃ H.I) (r : Relabel (⟨G.w,J⟩ : Mesh (Fin k)) H.mesh.G e) (i j : Fin k) :
    G.C i j = H.mesh.valid.C (e i) (e j) := by
  let hv : (⟨G.w,J⟩ : Mesh (Fin k)).Valid := ⟨hF.positive,hF.symm,hF.nonneg⟩
  let D : ScaleEvolution.Physical.Data (Fin k) d a b := {
    G := ⟨G.w,J⟩
    valid := hv
    heat := match_heat_relabel r hv H.mesh.heat
    k := H.mesh.k ∘ e
    residual := H.mesh.residual ∘ e
    lower := H.mesh.lower
    lam i := H.mesh.lam (e i)
    upper i := H.mesh.upper (e i)
    mass i := H.mesh.mass (e i)
    vol := by
      refine le_trans (le_of_eq ?_) H.mesh.vol
      rw [← e.sum_comp]
      exact Finset.sum_congr rfl fun i _ => r.mass i
    energy := (match_energy_relabel r H.mesh.k).trans_le H.mesh.energy }
  rw [(match_free hF D rfl fun _ _ _ => rfl).2]
  exact r.inverse hv H.mesh.valid i j

/-- The labels of the ring law as labels of the grid. -/
def matchIndex : Fin (graph K hn hl mu j).n ≃ IndexAt n (matchGrid K hl mu j) :=
  (index n (full (model K hn hl mu).pos j)).symm

abbrev matchFactor : IndexAt n (matchGrid K hl mu j) → ℝ :=
  profileFactor (metric K hl mu) width_pos (width_small _) (matchGrid K hl mu j)

abbrev matchNative : Mesh (IndexAt n (matchGrid K hl mu j)) :=
  (matchModel K hl mu hn).native (matchGrid K hl mu j)

section Attach
variable {K hl mu hn j}
variable (Z : (graph K hn hl mu j).Conformal) (hZ : RingLaw (P := metric K hl mu) Z)

omit [NeZero n] in
theorem matchIndex_time (i : Fin (graph K hn hl mu j).n) :
    (graph K hn hl mu j).time i = timeAt (matchGrid K hl mu j) (matchIndex K hl mu hn j i) := rfl

include hZ in
omit [NeZero n] in
theorem matchRing_factor (i : Fin (graph K hn hl mu j).n) :
    Z.f i = matchFactor K hl mu j (matchIndex K hl mu hn j i) := by
  rw [hZ.factor,matchIndex_time]
  exact congrArg (factor (metric K hl mu)).f (profile_time (metric K hl mu) (matchGrid K hl mu j) _)

omit [NeZero n] in
theorem matchRing_base {J : Fin (graph K hn hl mu j).n → Fin (graph K hn hl mu j).n → ℝ}
    (h : Free (graph K hn hl mu j).G J) :
    Relabel (⟨(graph K hn hl mu j).G.w,J⟩ : Mesh (Fin (graph K hn hl mu j).n))
      (matchNative K hl mu hn j) (matchIndex K hl mu hn j) where
  mass _ := rfl
  off i l hil := by
    let P := model K hn hl mu
    let g := full P.pos j
    have _ : NeZero g.N := ⟨g.hN.ne'⟩
    have hf := P.ring_free g (steps_full P.pos j) (Model.period_one K.K.hR)
    have hc (i l : Fin (Count n g)) (hil : i ≠ l) : P.ringConductance g i l =
        (P.native g).c ((index n g).symm i) ((index n g).symm l) := by
      unfold ringConductance
      rw [ite_eq_right hil]
      exact (ite_eq_right ((index n g).symm.injective.ne hil)).symm
    exact (match_conductance_unique h hf hil).trans (hc i l hil)

include hZ in
omit [NeZero n] in
theorem matchRing_relabel {J : Fin (graph K hn hl mu j).n → Fin (graph K hn hl mu j).n → ℝ}
    (h : Free (graph K hn hl mu j).G J) :
    Relabel (⟨Z.G.w,fun i l => Real.sqrt (Z.f i * Z.f l) * J i l⟩ :
      Mesh (Fin (graph K hn hl mu j).n))
      ((matchNative K hl mu hn j).change (matchFactor K hl mu j)) (matchIndex K hl mu hn j) where
  mass i := by
    have h₁ : (graph K hn hl mu j).G.w i = (matchNative K hl mu hn j).w (matchIndex K hl mu hn j i) :=
      rfl
    change Z.G.w i = matchFactor K hl mu j (matchIndex K hl mu hn j i) ^ 3 *
      (matchNative K hl mu hn j).w (matchIndex K hl mu hn j i)
    rw [Z.volume,matchRing_factor Z hZ,mul_comm,h₁]
  off i l hil := by
    have h₁ : J i l = (matchNative K hl mu hn j).c (matchIndex K hl mu hn j i)
      (matchIndex K hl mu hn j l) := (matchRing_base h).off i l hil
    change Real.sqrt (Z.f i * Z.f l) * J i l = Real.sqrt (matchFactor K hl mu j (matchIndex K hl mu hn j i) *
      matchFactor K hl mu j (matchIndex K hl mu hn j l)) * _
    rw [matchRing_factor Z hZ,matchRing_factor Z hZ,h₁]

include hZ in
omit [NeZero n] in
theorem matchRing_potential {J : Fin (graph K hn hl mu j).n → Fin (graph K hn hl mu j).n → ℝ}
    (h : Free (graph K hn hl mu j).G J)
    (h' : Free Z.G (fun i l => Real.sqrt (Z.f i * Z.f l) * J i l)) (i : Fin (graph K hn hl mu j).n) :
    Z.V i = (matchNative K hl mu hn j).pot (matchFactor K hl mu j) (matchIndex K hl mu hn j i) := by
  rw [match_potential Z h h',match_potential_mesh h.positive Z.positive]
  exact (congrArg (fun f => (⟨(graph K hn hl mu j).G.w,J⟩ : Mesh (Fin (graph K hn hl mu j).n)).pot f i)
    (funext (matchRing_factor Z hZ))).trans ((matchRing_base h).pot (matchFactor K hl mu j) i)

variable (C : MatchCaps (metric K hl mu) width_pos (width_small _) Λ d a b)
    {q : ℝ → ℝ} (ha : Valid R q) (hq : (metric K hl mu).LipProfile Λ q)
    (hr : ∀ y, |profileResidual (metric K hl mu) width_pos (width_small _) (matchModel K hl mu hn)
      (matchGrid K hl mu j) (matchGrid_two K hl mu j) q y| ≤ d)

include hZ C hq hr in
theorem matchRing_residual {J : Fin (graph K hn hl mu j).n → Fin (graph K hn hl mu j).n → ℝ}
    (h : Free (graph K hn hl mu j).G J)
    (h' : Free Z.G (fun i l => Real.sqrt (Z.f i * Z.f l) * J i l)) (i : Fin (graph K hn hl mu j).n) :
    2 * (Z.physical ha).res i = profileResidual (metric K hl mu) width_pos (width_small _)
      (matchModel K hl mu hn) (matchGrid K hl mu j) (matchGrid_two K hl mu j) q
        (matchIndex K hl mu hn j i) := by
  let P := metric K hl mu
  let g := matchGrid K hl mu j
  let H := matchModel K hl mu hn
  let e := matchIndex K hl mu hn j
  let G := (matchNative K hl mu hn j).change (matchFactor K hl mu j)
  let Cv := profileC P width_pos (width_small _) H g (matchGrid_two K hl mu j)
  let k := profileK P width_pos (width_small _) g q (n := n)
  have hC (i l : Fin (graph K hn hl mu j).n) : Z.G.C i l = Cv (e i) (e l) :=
    match_cov h' (matchRing P width_pos (width_small _) H g C (matchGrid_two K hl mu j) hq hr) e
      (matchRing_relabel Z hZ h) i l
  have hk (i : Fin (graph K hn hl mu j).n) : (Z.physical ha).k i = k (e i) := by
    change lam * q (timeAt g (e i)) / Z.f i = lam * q (timeAt g (e i)) / matchFactor K hl mu j (e i)
    rw [matchRing_factor Z hZ]
  have hw (l : Fin (graph K hn hl mu j).n) : Z.G.w l = G.w (e l) := (matchRing_relabel Z hZ h).mass l
  have hs : ∑ l : Fin (graph K hn hl mu j).n, Z.G.w l * (Z.physical ha).k l * Z.G.C i l ^ 3 =
      G.row Cv k (e i) := by
    rw [Mesh.row,← e.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hk,hC,hw]
  have hb := G.split_bracket Cv k (e i) (H.Jg g unitWeight (e i).2.1 0)
  have h₁ : (Z.physical ha).res i =
      (Z.V i - 1 + Annular.d K lam mu (q (timeAt g (e i))) / Z.f i ^ 2)/2 +
        6 * (Z.physical ha).k i * (Z.G.C i i - (H.S g).v (e i).2 / Z.f i) +
        48 * ((Z.physical ha).k i^2 * H.Jg g unitWeight (e i).2.1 0 - (Z.physical ha).k i *
          ∑ l : Fin (graph K hn hl mu j).n, Z.G.w l * (Z.physical ha).k l * Z.G.C i l ^ 3) :=
    congrFun (Z.physical ha).residual_eq i
  have h₂ : profileResidual P width_pos (width_small _) H g (matchGrid_two K hl mu j) q (e i) =
      (matchNative K hl mu hn j).pot (matchFactor K hl mu j) (e i) - 1 +
        P.dR (q (timeAt g (e i))) / matchFactor K hl mu j (e i) ^ 2 +
        12 * k (e i) * (Cv (e i) (e i) - (H.S g).v (e i).2 / matchFactor K hl mu j (e i)) +
        96 * (Charts.Physical.bracket (k (e i)) (H.Jg g unitWeight (e i).2.1 0 - G.row Cv 1 (e i))
            (G.increment Cv k (e i))) := rfl
  have h₃ : Annular.d K lam mu (q (timeAt g (e i))) = P.dR (q (timeAt g (e i))) := match_dR K hl mu _
  change _ = profileResidual P width_pos (width_small _) H g (matchGrid_two K hl mu j) q (e i)
  rw [h₂,← hb,h₁,hs,hk,hC,matchRing_potential Z hZ h h',matchRing_factor Z hZ,h₃]
  ring

/-- The transformed ring law with the test q is on the physical graph with the test q. -/
def matchRing_attached :
    MatchAttached (Z.physical ha) (matchRing (metric K hl mu) width_pos (width_small _)
      (matchModel K hl mu hn) (matchGrid K hl mu j) C (matchGrid_two K hl mu j) hq hr) where
  J := fun i l => Real.sqrt (Z.f i * Z.f l) * hZ.free.choose i l
  free := hZ.free.choose_spec.2
  e := matchIndex K hl mu hn j
  w := (matchRing_relabel Z hZ hZ.free.choose_spec.1).mass
  c := (matchRing_relabel Z hZ hZ.free.choose_spec.1).off
  k := fun (i : Fin (graph K hn hl mu j).n) => by
    change lam * q (timeAt (matchGrid K hl mu j) (matchIndex K hl mu hn j i)) / Z.f i =
      lam * q (timeAt (matchGrid K hl mu j) (matchIndex K hl mu hn j i)) /
        matchFactor K hl mu j (matchIndex K hl mu hn j i)
    rw [matchRing_factor Z hZ]
  res := matchRing_residual Z hZ C ha hq hr hZ.free.choose_spec.1 hZ.free.choose_spec.2

end Attach

end Ordered.Profile.Built
end
