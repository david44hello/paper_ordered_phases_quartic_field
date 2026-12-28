-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltCubesGauss

/-! The box partition with the infinite-lattice prescription is the pressure of the cubic torus, up to a term per volume which does not depend on the side. This gives the limits on both cubes of the rectangular chain. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Thermal

variable {lam mu : ℝ} {k : ℕ}

/-- Nearest neighbours in coordinates. -/
theorem cubes_near {N : ℕ} (a b c p q r : ZMod N) :
    Near ![a,b,c] ![p,q,r] ↔ ((p = a+1 ∨ p = a-1) ∧ q = b ∧ r = c) ∨
      (p = a ∧ (q = b+1 ∨ q = b-1) ∧ r = c) ∨ (p = a ∧ q = b ∧ (r = c+1 ∨ r = c-1)) := by
  unfold Near
  simp only [Fin.exists_fin_succ,funext_iff,Fin.forall_fin_succ,Pi.add_apply,Pi.sub_apply,
    Pi.single_apply]
  simp
  tauto

open scoped Classical in
theorem cubes_matrix {N : ℕ} [NeZero N] (hN : 3 ≤ N) {ε : ℝ} (hε : 0 < ε)
    (x y : Rectangular.Cell N N N) (h : x ≠ y) :
    ε^3 * Box.matrix N N N ε x y =
      -(if Near ![x.1,x.2.1,x.2.2] ![y.1,y.2.1,y.2.2] then ε else 0) := by
  have h1 : (1:ZMod N) ≠ 0 := by
    intro he
    have hd : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using he)
    have := Nat.le_of_dvd one_pos hd
    omega
  have h2 : (2:ZMod N) ≠ 0 := by
    intro he
    have hd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using he)
    have := Nat.le_of_dvd two_pos hd
    omega
  have hp (a : ZMod N) : ¬ a = a+1 := fun he => h1 (left_eq_add.mp he)
  have hm (a : ZMod N) : ¬ a = a-1 := fun he => h1 (by
    have := congrArg (a - ·) he; simpa using this.symm)
  have hpm (a p : ZMod N) (he : p = a+1) : ¬ p = a-1 := fun hf => h2 (by
    have := he.symm.trans hf
    have hh : (a+1)-(a-1) = 0 := sub_eq_zero.mpr this
    calc (2:ZMod N) = (a+1)-(a-1) := by ring
      _ = 0 := hh)
  have ht (a p : ZMod N) (hap : a ≠ p) : ε^3 * timeLapMat N ε a p =
      -(if p = a+1 ∨ p = a-1 then ε else 0) := by
    unfold timeLapMat
    by_cases hu : p = a+1
    · simp only [hap,hu,hpm a _ rfl,if_true,if_false,true_or]
      simp only [← hu,hap,if_false]
      field_simp
      ring
    · by_cases hv : p = a-1
      · simp only [hap,hu,hv,if_true,if_false,or_true]
        simp only [← hv,hap,hu,if_false]
        field_simp
        ring
      · simp [hap,hu,hv]
  obtain ⟨a,b,c⟩ := x
  obtain ⟨p,q,r⟩ := y
  rw [if_congr (cubes_near a b c p q r) rfl rfl]
  unfold Box.matrix prodLapMat
  by_cases ha : a = p
  · subst ha
    by_cases hb : b = q
    · subst hb
      have hc : c ≠ r := fun hc => h (by rw [hc])
      have := ht c r hc
      simpa [hp,hm,hc,Ne.symm hc] using this
    · by_cases hc : c = r
      · subst hc
        have := ht b q hb
        simpa [hp,hm,hb,Ne.symm hb] using this
      · simp [hb,hc,Ne.symm hb,Ne.symm hc,hp,hm]
  · by_cases hb : b = q
    · subst hb
      by_cases hc : c = r
      · subst hc
        have := ht a p ha
        simpa [hp,hm,ha,Ne.symm ha] using this
      · simp [ha,hc,Ne.symm ha,Ne.symm hc,hp,hm]
    · simp [ha,hb,Ne.symm ha,Ne.symm hb,hp,hm]

/-- The difference per volume of the two normalizations. It depends on the lattice rows only. -/
def cubesVac (E : Reference) (κ b : ℝ) : ℝ :=
  3*κ*E.γ^2 - (b+48*κ^2*E.j)*E.γ - vacuum κ E.h E.tri

/-- The integral of the local action is positive. -/
theorem cubes_local_pos {ι : Type} [Fintype ι] (G : Collars.Grid ι) [IsProbabilityMeasure G.μ]
    (K : Rows ι) (κ b : ι → ℝ) (hκ : ∀ i, 0 < κ i) :
    0 < ∫ x, exp (-G.localAction K κ b x) ∂G.μ := by
  have hh : (∫ x, exp (-G.localAction K κ b x) ∂G.μ) = exp (-Scale.single G.w (G.offset K κ b)) *
      G.Z κ (G.residual K κ b) := by
    unfold Collars.Grid.Z Collars.Grid.weightFn
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Collars.Grid.action_change,← Real.exp_add]
    congr 1
    ring
  rw [hh]
  exact mul_pos (exp_pos _) (G.partition_pos _ _ hκ)

/-- The labels of the cells. -/
def cubesCell (N : ℕ) : Rectangular.Cell N N N ≃ Collars.Site N where
  toFun x := ![x.1,x.2.1,x.2.2]
  invFun z := (z 0,z 1,z 2)
  left_inv _ := rfl
  right_inv z := by funext i; fin_cases i <;> rfl

open scoped Classical in
/-- The two actions agree up to a constant per volume. -/
theorem cubes_action {m : ℕ} [NeZero (2*m)] {G : Collars.Grid (Fin k)} {ε : ℝ} {h₀ : 0 < ε}
    {label : Fin k ≃ Collars.Site (2*m)}
    (h : CubicTorus G (rowsOf ε (Charts.Cubic.reference h₀).E) m label ε) (κ d : ℝ)
    (x : Fin k → ℝ) :
    let e := (cubesCell (2*m)).trans label.symm;
    -Kinetic.energy (fun _ => ε^3) (Box.matrix (2*m) (2*m) (2*m) ε) (fun i => x (e i)) -
      ∑ i, ε^3 * (κ * x (e i) ^ 4 + Box.infiniteMass ε κ d * x (e i) ^ 2 / 2) =
    -quadratic G.w (fun i j => if Near (label i) (label j) then ε else 0) x -
      G.localAction (rowsOf ε (Charts.Cubic.reference h₀).E).rows (fun _ => κ) (fun _ => d/2) x +
      (((2*m:ℕ):ℝ)*ε)^3 * (3*κ*(Charts.Cubic.reference h₀).E 0^2 -
        (d/2+48*κ^2*(ε^3 * ∑' z, (Charts.Cubic.reference h₀).E z^3))*(Charts.Cubic.reference h₀).E 0) := by
  intro e
  have hm := h.two
  have hε := h.step
  obtain ⟨hr₁,hr₂⟩ := cubes_rows h₀
  have hK : Kinetic.energy (fun _ => ε^3) (Box.matrix (2*m) (2*m) (2*m) ε) (fun i => x (e i)) =
      (∑ i, ∑ j, (if Near (label i) (label j) then ε else 0) * (x i - x j)^2) / 4 := by
    unfold Kinetic.energy
    rw [← e.sum_comp (fun i => ∑ j, (if Near (label i) (label j) then ε else 0) * (x i - x j)^2),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.sum_comp (fun j => (if Near (label (e i)) (label j) then ε else 0) * (x (e i) - x j)^2),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · rw [hij]; simp
    · rw [cubes_matrix (by omega) hε i j hij]
      simp only [e,Equiv.trans_apply,Equiv.apply_symm_apply,neg_neg]
      rfl
  have hV : (((2*m:ℕ):ℝ)*ε)^3 * (3*κ*(Charts.Cubic.reference h₀).E 0^2 -
        (d/2+48*κ^2*(ε^3 * ∑' z, (Charts.Cubic.reference h₀).E z^3))*(Charts.Cubic.reference h₀).E 0) =
      ∑ _i : Rectangular.Cell (2*m) (2*m) (2*m), ε^3 * (3*κ*(Charts.Cubic.reference h₀).E 0^2 -
        (d/2+48*κ^2*(ε^3 * ∑' z, (Charts.Cubic.reference h₀).E z^3))*(Charts.Cubic.reference h₀).E 0) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_prod,ZMod.card,nsmul_eq_mul]
    push_cast
    ring
  rw [hK,hV]
  unfold quadratic Collars.Grid.localAction Scale.single
  rw [← e.sum_comp (fun i => G.w i * x i^2),← e.sum_comp (fun i => G.w i * _)]
  have hs : (∑ i, ε^3 * (κ * x (e i) ^ 4 + Box.infiniteMass ε κ d * x (e i) ^ 2 / 2)) =
      (∑ i, G.w (e i) * x (e i)^2)/2 +
      (∑ i, G.w (e i) * (κ * Scale.wick ((rowsOf ε (Charts.Cubic.reference h₀).E).rows.γ (e i)) (x (e i)) true +
        (d/2 + 48*κ^2*(rowsOf ε (Charts.Cubic.reference h₀).E).rows.j (e i)) *
          Scale.wick ((rowsOf ε (Charts.Cubic.reference h₀).E).rows.γ (e i)) (x (e i)) false)) -
      ∑ _i : Rectangular.Cell (2*m) (2*m) (2*m), ε^3 * (3*κ*(Charts.Cubic.reference h₀).E 0^2 -
        (d/2+48*κ^2*(ε^3 * ∑' z, (Charts.Cubic.reference h₀).E z^3))*(Charts.Cubic.reference h₀).E 0) := by
    rw [Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Box.infiniteMass
    rw [hr₁,hr₂]
    simp only [h.volume,Reference.rows,rowsOf,Scale.wick,Bool.false_eq_true,ite_true,ite_false]
    ring
  rw [hs]
  ring

/-- The box partition as a pressure of the cubic torus. -/
theorem cubes_partition {N m : ℕ} [NeZero N] (hN : N = 2*m) {G : Collars.Grid (Fin k)} {ε : ℝ}
    (h₀ : 0 < ε) {label : Fin k ≃ Collars.Site (2*m)}
    (h : CubicTorus G (rowsOf ε (Charts.Cubic.reference h₀).E) m label ε) :
    ∃ z : ℝ, ∀ κ d : ℝ, 0 < κ → log (Box.partition N N N ε κ d) =
      z + G.homogeneousLog (rowsOf ε (Charts.Cubic.reference h₀).E) κ (d/2) +
        ((N:ℝ)*ε)^3 * cubesVac (rowsOf ε (Charts.Cubic.reference h₀).E) κ (d/2) := by
  classical
  subst hN
  let := h.free.prob
  let E := rowsOf ε (Charts.Cubic.reference h₀).E
  obtain ⟨z,hz,hf⟩ := h.free.mean
  refine ⟨-log z,fun κ d hκ => ?_⟩
  let e := (cubesCell (2*m)).trans label.symm
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hT : MeasurePreserving T volume volume := volume_measurePreserving_piCongrLeft (fun _ => ℝ) e
  have ht (X : Rectangular.Cell (2*m) (2*m) (2*m) → ℝ) (i) : T X (e i) = X i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e X i
  let c := (((2*m:ℕ):ℝ)*ε)^3 * (3*κ*E.γ^2 - (d/2+48*κ^2*E.j)*E.γ)
  let I := ∫ x, exp (-G.localAction E.rows (fun _ => κ) (fun _ => d/2) x) ∂G.μ
  have hI : 0 < I := cubes_local_pos G _ _ _ fun _ => hκ
  have hp : Box.partition (2*m) (2*m) (2*m) ε κ d = exp c * (z⁻¹ * I) := by
    have hi : z⁻¹ * I = ∫ x, exp (-quadratic G.w
        (fun i j => if Near (label i) (label j) then ε else 0) x) *
          exp (-G.localAction E.rows (fun _ => κ) (fun _ => d/2) x) := by
      unfold I
      rw [hf,inv_mul_cancel_left₀ hz.ne']
    rw [hi,← integral_const_mul,← hT.integral_comp']
    unfold Box.partition
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    have hx := cubes_action h κ d (T X)
    simp only [show ∀ i, T X (((cubesCell (2*m)).trans label.symm) i) = X i from ht X] at hx
    dsimp only
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    refine hx.trans ?_
    simp only [c,E,rowsOf]
    ring
  rw [hp,log_mul (exp_pos _).ne' (mul_pos (inv_pos.mpr hz) hI).ne',log_exp,
    log_mul (inv_pos.mpr hz).ne' hI.ne',log_inv,Collars.Grid.homogeneous_vacuum]
  have hw : (∑ i, G.w i) = (((2*m:ℕ):ℝ)*ε)^3 := by
    simp only [h.volume]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_congr label,nsmul_eq_mul]
    simp [Collars.Site,ZMod.card]
    ring
  rw [hw]
  unfold cubesVac
  simp only [c,I,E]
  ring

/-- The normalized pressure of a box with the constant prescription. -/
theorem cubes_value (hl : 0 < lam) (mu : ℝ) {a : ℝ} (ha : a ∈ ratios) {N m : ℕ} [NeZero N]
    (hN : N = 2*m) {G : Collars.Grid (Fin k)} {ε H : ℝ} (h₀ : 0 < ε)
    {label : Fin k ≃ Collars.Site (2*m)}
    (h : CubicTorus G (rowsOf ε (Charts.Cubic.reference h₀).E) m label ε)
    (hH : (N:ℝ)*ε = H) :
    let E := rowsOf ε (Charts.Cubic.reference h₀).E
    (gas hl mu ha).value N N N ε (cubesVac E lam (dFlat lam mu 1/2) -
      cubesVac E (lam*a) (dFlat lam mu a/2)) =
      (G.homogeneousLog E (lam*a) (dFlat lam mu a/2) -
        G.homogeneousLog E lam (dFlat lam mu 1/2)) / H^3 := by
  intro E
  have ha' : 0 < a := (by norm_num : (0:ℝ) < 1/5).trans_le ha.1
  obtain ⟨z,hz⟩ := cubes_partition hN h₀ h
  have h₁ := hz (lam*a) (dFlat lam mu a) (mul_pos hl ha')
  have h₂ := hz lam (dFlat lam mu 1) hl
  have hs : 0 < H := by
    rw [← hH]
    exact mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) h₀
  change (log (Box.partition N N N ε (lam*a) (dFlat lam mu a)) -
    log (Box.partition N N N ε lam (dFlat lam mu 1))) / ((N*ε)*(N*ε)*(N*ε)) + _ = _
  rw [h₁,h₂,hH]
  field_simp
  ring

/-- The cubes of the rectangular chain have the same limits. -/
theorem cubes_at (hl : 0 < lam) (mu : ℝ) {P : ℝ → ℝ → ℝ} (hP : FlatPressure lam mu P)
    {a : ℝ} (ha : a ∈ ratios) {H : ℝ} (hH : 2 ≤ H) (n : ℕ) [NeZero n] :
    CubesAt P hl mu ha hH n := by
  have ha' : 0 < a := (by norm_num : (0:ℝ) < 1/5).trans_le ha.1
  have hn : 0 < n := NeZero.pos n
  let S := Side.mesh hH
  let ε := fun i => (S i).ε
  have hε (i) : 0 < ε i := (S i).step
  have hM (i) : (S i).M = i+2 := rfl
  have hm (i) : 2 ≤ (S i).m+1 := (S i).nm.trans (S i).longer
  have hm' (i) : 2 ≤ n*((S i).m+1) := (hm i).trans (Nat.le_mul_of_pos_left _ hn)
  have ht : Tendsto ε atTop (𝓝 0) := by
    have hb : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero (fun i => (hε i).le) (fun i => ?_) hb
    have h := (S i).period.2
    rw [hM] at h
    push_cast at h
    rw [le_div_iff₀ (by positivity)]
    have := hε i
    change 2*((i:ℝ)+2)*ε i ≤ 2 at h
    linarith
  let E := fun i => rowsOf (ε i) (Charts.Cubic.reference (hε i)).E
  let L (M : ℕ) (hz : NeZero (2*M)) : Fin (Fintype.card (Collars.Site (2*M))) ≃ Collars.Site (2*M) :=
    (Fintype.equivFin _).symm
  have z₁ (i) : NeZero (2*((S i).m+1)) := ⟨by omega⟩
  have z₂ (i) : NeZero (2*(n*((S i).m+1))) := ⟨by have := hm' i; omega⟩
  choose G hG using fun i => cubes_torus (hm i) (hε i) (L _ (z₁ i))
  choose F hF using fun i => cubes_torus (hm' i) (hε i) (L _ (z₂ i))
  have e₁ (i) : ((2*((S i).m+1):ℕ):ℝ)*ε i = H := (S i).length.symm
  have e₂ (i) : ((2*(n*((S i).m+1)):ℕ):ℝ)*ε i = n*H := by
    refine Eq.trans ?_ (congrArg ((n:ℝ) * ·) (e₁ i))
    push_cast; ring
  have hs := hP H (by linarith) (fun _ => a) (fun _ => dFlat lam mu a/2) a ha' (fun _ => ha')
    tendsto_const_nhds tendsto_const_nhds _ _ ε G E _ hG e₁ ht
  have hf := hP (n*H) (mul_pos (Nat.cast_pos.mpr hn) (by linarith)) (fun _ => a)
    (fun _ => dFlat lam mu a/2) a ha' (fun _ => ha')
    tendsto_const_nhds tendsto_const_nhds _ _ ε F E _ hF e₂ ht
  refine ⟨fun i => cubesVac (E i) lam (dFlat lam mu 1/2) - cubesVac (E i) (lam*a) (dFlat lam mu a/2),
    hs.congr fun i => ?_,hf.congr fun i => ?_⟩
  · exact (cubes_value hl mu ha (N := (S i).N) (m := (S i).m+1) rfl (hε i) (hG i) (e₁ i)).symm
  · refine (cubes_value hl mu ha (N := n*(S i).N) (m := n*((S i).m+1))
      (by unfold Side.N; ring) (hε i) (hF i) ?_).symm
    rw [← e₂ i]
    congr 2
    unfold Side.N; ring

end Ordered.Profile.Built
end
