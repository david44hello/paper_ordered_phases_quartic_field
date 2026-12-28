-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltWeightRing
public import Ordered.Proofs.ProfileBuiltWeightTime
public import Ordered.Proofs.ProfileBuiltRingFree

/-! Localization on the ring graph. One semigroup with a numerical heat bound, its resolvent, the Wick rule, and the weight around both strips. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal
open RingModes (Model)

/-- The rate of the weight. -/
def weightRate : ℝ := 1/320

/-- The radius of the time circle. -/
def weightRadius (R : ℝ) := Collars.period R / (2*Real.pi)

theorem weight_radius_large {R : ℝ} (hR : 8 ≤ R) : 1 ≤ weightRadius R := by
  have hl : 4/5 ≤ Real.log 5 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ)⁻¹)
    rw [Real.log_inv] at he
    linarith
  have hp := Real.pi_lt_four
  unfold weightRadius Collars.period halfTime
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem weight_half_period (R : ℝ) : halfTime R = Real.pi*weightRadius R := by
  unfold weightRadius Collars.period
  field_simp

theorem weight_near_strip {R b t : ℝ} (hR : 8 ≤ R) (ht : t ∈ Collars.collars R (2*b)) :
    WeightTime.dist (weightRadius R) t ≤ 1+2*b := by
  have ha : 0 < weightRadius R := zero_lt_one.trans_le (weight_radius_large hR)
  have h₁ := weight_half_period R
  have h₂ : Collars.period R = 2*(Real.pi*weightRadius R) := by rw [← h₁]; rfl
  rcases ht with (h | h) | h
  · refine WeightTime.dist_near ha 0 ?_
    rw [Nat.cast_zero,zero_mul,sub_zero,abs_of_nonneg h.1]
    exact h.2
  · refine WeightTime.dist_near ha 1 ?_
    rw [Nat.cast_one,one_mul,← h₁,abs_le]
    constructor <;> linarith [h.1,h.2]
  · refine WeightTime.dist_near ha 2 ?_
    rw [Nat.cast_ofNat,← h₂,abs_le]
    constructor <;> linarith [h.1,h.2,abs_nonneg (t-Collars.period R)]

/-- A periodic function of the time label only depends on the residue class. -/
theorem weight_periodic_label {N : ℕ} [NeZero N] {ε : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f (N*ε))
    (z : ℤ) : f ((((z:ZMod N).val:ℕ):ℝ)*ε) = f (z*ε) := by
  have h : (((z:ZMod N).val:ℕ):ℤ) = z % N := ZMod.val_intCast z
  have h' : (((z:ZMod N).val:ℕ):ℝ) = z - N*(z/N:ℤ) := by
    have e : ((((z:ZMod N).val:ℕ):ℤ):ℝ) = ((z % N:ℤ):ℝ) := congrArg _ h
    rw [Int.emod_def] at e
    push_cast at e
    exact_mod_cast e
  rw [h',sub_mul,show (N:ℝ)*((z/N:ℤ):ℝ)*ε = ((z/N:ℤ):ℝ)*(N*ε) by ring]
  exact hf.sub_int_mul_eq (z/N)

section Ring
variable {lam mu b : ℝ}

theorem weight_constants (hl : 0 < lam) (hb : 0 < b) : ∃ c : ℝ, 1 ≤ c ∧
    4*16*Charts.Latitude.spatialConstant ≤ c ∧ 4*Real.pi/weightRate ≤ c ∧
    lam*4*Real.exp (weightRate*(1+2*b)) ≤ c := by
  obtain ⟨c,hc⟩ := Finset.exists_le ({1,4*16*Charts.Latitude.spatialConstant,4*Real.pi/weightRate,
    lam*4*Real.exp (weightRate*(1+2*b))} : Finset ℝ)
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq] at hc
  exact ⟨c,hc⟩

theorem exists_ring_weight (hl : 0 < lam) (mu : ℝ) (hb : 0 < b) : ∃ c : ℝ,
    ∀ (B : Budget), withConstants B = B → ∀ (R : ℝ) (K : Kernel R B), 8 ≤ R → ∀ (n : ℕ) (hn : 2 ≤ n),
      ∃ lower : ℕ, ∀ j ≥ lower, let Q := graph K hn hl mu j
        ∃ (L : Fin Q.n → Fin Q.n → ℝ) (T : ℝ → Fin Q.n → Fin Q.n → ℝ) (A₀ : ℝ),
          MarkovHeatSemigroup Q.G.w L T A₀ ∧ A₀ ≤ c ∧ (∀ i l, Q.G.C i l = freeResolvent T 1 i l) ∧
          Free Q.G (conductance Q.G L) ∧ Scale.WickRule Q.G.μ Q.G.C (fun i x => x i) ∧
          ∀ x ∈ Icc (1:ℝ) 5, ∃ (v : Fin Q.n → ℝ) (M : ℝ),
            Weight Q.G L (Q.k (fun _ => x) - Q.k ((ramp R hb).patch x)) v M (area R) c := by
  obtain ⟨c,h₁,h₂,h₃,h₄⟩ := weight_constants hl hb
  refine ⟨c,fun B hB R K hR n hn => ?_⟩
  have hr : 0 < R := by linarith
  let a := weightRadius R
  have ha₁ : 1 ≤ a := weight_radius_large hR
  have ha : 0 < a := by linarith
  have hκ : 0 < weightRate := by norm_num [weightRate]
  have hper : 2*Real.pi*a = Collars.period R := by
    unfold a weightRadius
    field_simp
  have hT : 1 ≤ Collars.period R := by
    rw [← hper]
    nlinarith [Real.pi_gt_three]
  have hsmall : Tendsto (fun j => (half hr j).e) atTop (𝓝 0) := Longitude.Grid.tendsto_e (fine hr)
  obtain ⟨lower,hlow⟩ := eventually_atTop.mp (hsmall.eventually_lt_const zero_lt_one)
  refine ⟨lower,fun j hj => ?_⟩
  let P := model K hn hl mu
  let g := full P.pos j
  have hN := steps_full P.pos j
  let _ : NeZero g.N := ⟨g.hN.ne'⟩
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  have he : 0 < g.e := g.he
  have he₁ : g.e ≤ 1 := (hlow j hj).le
  intro Q
  have hheat := WeightRing.graph_heat P g hN hT
  refine ⟨WeightRing.generator P g,WeightRing.heat P g,_,hheat,h₂,WeightRing.graph_free P g hN hT,
    P.ring_free_generator g hN hT,WeightRing.graph_wick P g,fun x hx => ?_⟩
  let v (i : Fin Q.n) := WeightTime.weight a weightRate (Q.time i)
  have hv (i) : 0 < v i := Real.exp_pos _
  have hvol : 0 < ∑ i, Q.G.w i * v i :=
    Finset.sum_pos (fun i _ => mul_pos (hheat.hω i) (hv i))
      ⟨Model.index n g (⟨0,g.hN⟩,(⟨0,by omega⟩,⟨0,g.hm⟩)),Finset.mem_univ _⟩
  refine ⟨v,∑ i, Q.G.w i * v i,?_,rfl,hvol,?_,?_,?_⟩
  · intro i
    refine ⟨hv i,le_trans (Real.exp_le_one_iff.mpr ?_) h₁⟩
    have := WeightTime.norm1_one (a*Real.sin (Q.time i/a))
    change -(weightRate*WeightTime.norm1 _) ≤ 0
    nlinarith
  · -- the area
    have hs := P.sum_sites g (fun t _ => WeightTime.weight a weightRate t)
    change (∑ i, Q.G.w i * v i) = _ at hs
    have hA : ∑ y, (P.S g).weight y = area R :=
      Thermal.grid_area P.pos (by omega) g P.M P.weights
    rw [hs]
    simp only [← Finset.sum_mul,hA]
    have hb' := WeightTime.sum_bound (a := a) hκ (m := (half P.pos j).N) (half P.pos j).hN he
      (by unfold weightRate; linarith) ((half P.pos j).period.trans (weight_half_period R))
    have hrange : ∑ i : Fin g.N, g.e*(area R*WeightTime.weight a weightRate (i.val*g.e)) =
        area R*∑ i ∈ Finset.range (2*(half P.pos j).N), g.e*WeightTime.weight a weightRate (i*g.e) := by
      rw [Finset.mul_sum,← Fin.sum_univ_eq_sum_range
        (fun i => area R*(g.e*WeightTime.weight a weightRate (i*g.e)))]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hrange,mul_comm c]
    exact mul_le_mul_of_nonneg_left (hb'.trans h₃) (area_nonneg R)
  · -- the strips
    intro i
    have ht := Q.ht i
    have hk : (Q.k (fun _ => x) - Q.k ((ramp R hb).patch x)) i =
        lam*(x-(ramp R hb).patch x (Q.time i)) := (mul_sub _ _ _).symm
    rw [hk]
    have hc : 0 ≤ c := by linarith
    by_cases hs : Q.time i ∈ Collars.collars R (2*b)
    · have hp := (ramp R hb).patch_mem hr hx ht
      rw [abs_mul,abs_of_pos hl]
      have hx' : |x-(ramp R hb).patch x (Q.time i)| ≤ 4 := by
        rw [abs_le]
        constructor <;> linarith [hx.1,hx.2,hp.1,hp.2]
      have hd := weight_near_strip hR hs
      have hlow : Real.exp (-(weightRate*(1+2*b))) ≤ v i :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hd hκ.le))
      calc _ ≤ lam*4 := mul_le_mul_of_nonneg_left hx' hl.le
        _ = lam*4*Real.exp (weightRate*(1+2*b))*Real.exp (-(weightRate*(1+2*b))) := by
          rw [mul_assoc,← Real.exp_add]; simp
        _ ≤ c*v i := mul_le_mul h₄ hlow (Real.exp_pos _).le hc
    · rw [(ramp R hb).patch_eq ht hs,sub_self,mul_zero,abs_zero]
      exact mul_nonneg hc (hv i).le
  · -- the powers
    intro m hm i
    let f (t : ℝ) := Real.exp (-(weightRate*m)*WeightTime.dist a t)
    have hpow (t : ℝ) : WeightTime.weight a weightRate t^m = f t := by
      unfold WeightTime.weight f
      rw [← Real.exp_intCast_mul]
      congr 1
      ring
    have hf : Function.Periodic f (g.N*g.e) := by
      rw [g.period,← hper]
      intro t
      unfold f
      rw [WeightTime.dist_periodic ha t]
    let U (t : ZMod g.N) := f (t.val*g.e)
    let s := ((Model.index n g).symm i).1
    have hread (l : Fin Q.n) : v l^m =
        U (Model.reindex n g ((Model.index n g).symm l)).1 := by
      change WeightTime.weight a weightRate _^m = _
      rw [hpow]
      have hz := weight_periodic_label hf ((((Model.index n g).symm l).1.val:ℕ):ℤ)
      push_cast at hz
      exact hz.symm
    have hU (z : ℤ) : U (z : ZMod g.N) = f (z*g.e) := weight_periodic_label hf z
    have hgen := WeightRing.generator_time P g U i
    have hfun : (fun l => v l^m) = fun l => U (Model.reindex n g ((Model.index n g).symm l)).1 :=
      funext hread
    rw [hread i,hfun]
    refine (le_of_eq (congrArg abs hgen)).trans ?_
    have e₀ : (Model.reindex n g ((Model.index n g).symm i)).1 = ((s.val:ℤ) : ZMod g.N) := by
      push_cast
      rfl
    have e₁ : ((s.val:ℤ) : ZMod g.N)+1 = (((s.val:ℤ)+1 : ℤ) : ZMod g.N) := by push_cast; rfl
    have e₂ : ((s.val:ℤ) : ZMod g.N)-1 = (((s.val:ℤ)-1 : ℤ) : ZMod g.N) := by push_cast; rfl
    rw [e₀,e₁,e₂,hU,hU,hU]
    have hc : |-(weightRate*m)| ≤ 1/20 := by
      have : (|m|:ℝ) ≤ 16 := by exact_mod_cast hm
      rw [abs_neg,abs_mul,abs_of_pos hκ]
      unfold weightRate
      linarith
    have hs := WeightTime.slow ha₁ hc he he₁ ((s.val:ℤ)*g.e)
    have q₁ : (((s.val:ℤ)+1:ℤ):ℝ)*g.e = ((s.val:ℤ):ℝ)*g.e+g.e := by push_cast; ring
    have q₂ : (((s.val:ℤ)-1:ℤ):ℝ)*g.e = ((s.val:ℤ):ℝ)*g.e-g.e := by push_cast; ring
    rw [q₁,q₂]
    exact hs

end Ring

end Ordered.Profile.Built
end
