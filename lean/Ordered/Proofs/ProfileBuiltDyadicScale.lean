-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltDyadicMesh
public import Ordered.Proofs.ProfileBuiltDyadicSums
public import Ordered.Proofs.ProfileBuiltDyadicCells

/-! Constant prescriptions on cubic tori of one side. The heat kernels have a common limit on the box, the residuals converge to a constant, and any two such sequences are matched. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Thermal ScaleEvolution

/-- The law of a grid with constant coefficients and one reference. -/
def cubicLaw {k : ℕ} (G : Collars.Grid (Fin k)) (h : IsProbabilityMeasure G.μ) (E : Reference)
    {κ : ℝ} (β : ℝ) (hκ : 0 < κ) : Law where
  n := k
  G := G
  probability := h
  rows _ := ⟨E.γ,E.j,E.h,E.tri⟩
  k _ := κ
  b _ := β
  pos _ := hκ

namespace Dyadic

variable {k m : ℕ} {G : Collars.Grid (Fin k)} {E : Reference} {label : Fin k ≃ Collars.Site (2*m)}
  {ε : ℝ}

/-- The reference in terms of the lattice function. -/
theorem lat_rows (T : CubicTorus G E m label ε) : E.γ = lat ε 0 ∧ E.j = ε^3 * ∑' z, lat ε z^3 ∧
    E.h = ε^3 * ∑' z, lat ε z^4 ∧
    E.tri = ε^6 * ∑' z, ∑' y, lat ε z^2 * lat ε (y-z)^2 * lat ε y^2 := by
  obtain ⟨g,hg,he⟩ := T.rows
  have h : g = lat ε := by
    refine (cubes_unique T.step hg).trans ((cubes_unique T.step (cubes_rect T.step)).symm.trans ?_)
    funext z
    exact lat_eq ε z
  subst h
  subst E
  exact ⟨rfl,rfl,rfl,rfl⟩

variable [NeZero (2*m)]

theorem gap_origin (T : CubicTorus G E m label ε) :
    Rectangular.periodic (N := 2*m) (M := 2*m) (L := 2*m) ε 0 - E.γ = gap (N := 2*m) ε 0 := by
  rw [(lat_rows T).1,← lat_eq]
  unfold gap
  congr 2
  simp [Rectangular.lift,Rectangular.axis]

/-- The residual of the constant prescription. -/
def resid (m : ℕ) [NeZero (2*m)] (ε κ β : ℝ) : ℝ := β + 6*κ*gap (N := 2*m) ε 0 -
  48*κ^2*(ε^3 * ∑ x : Rectangular.Cell (2*m) (2*m) (2*m), Rectangular.periodic ε x^3 -
    ε^3 * ∑' z, lat ε z^3)

theorem res_eq (T : CubicTorus G E m label ε) (hp : 1 ≤ ((2*m:ℕ):ℝ)*ε) {κ : ℝ} (β : ℝ) (hκ : 0 < κ) (i : Fin k) :
    (cubicLaw G T.free.prob E β hκ).res i = resid m ε κ β := by
  have hc : (cubicLaw G T.free.prob E β hκ).res i =
      β + 6*κ*(G.C i i - E.γ) + 48*κ^2*(E.j - ∑ j, G.w j*G.C i j^3) := by
    change G.adjusted (collect fun _ => ⟨E.γ,E.j,E.h,E.tri⟩) (fun _ => κ) (fun _ => β) i +
      G.correction (fun _ => κ) i = _
    rw [Collars.Grid.correction_eq]
    simp only [Collars.Grid.adjusted,Collars.Grid.delta,Collars.Grid.rows,Collars.Grid.cube,
      collect,sub_self,zero_mul,mul_zero,Finset.sum_const_zero,add_zero,one_mul]
  rw [hc,row_sum T hp (fun x => x^3),covariance T hp,sub_self,gap_origin T,(lat_rows T).2.1]
  unfold resid
  ring

/-! The limit kernel on the box. -/

def thetaPos (H s x : ℝ) : ℝ := (∑' j : ℤ, ENNReal.ofReal (Flat.gauss s (x + j*H))).toReal

theorem gauss_nonneg {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 ≤ Flat.gauss s x := by
  let e (i : ℕ) : ℝ := ((i:ℝ)+1)⁻¹
  have he (i) : 0 < e i := by unfold e; positivity
  have h0 : Tendsto e atTop (𝓝 0) := by
    simpa only [e,one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hm : Tendsto (fun i => ((⌊x/e i⌋:ℤ):ℝ)*e i) atTop (𝓝 x) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h0)
    have h1 := (le_div_iff₀ (he i)).mp (Int.floor_le (x/e i))
    have h2 := (div_lt_iff₀ (he i)).mp (Int.lt_floor_add_one (x/e i))
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [he i]
  exact ge_of_tendsto (Flat.heat_limit hs (Eventually.of_forall he) h0 hm)
    (Eventually.of_forall fun i => LineWalk.nonneg (he i) hs.le _)

theorem theta_pos {H s : ℝ} (hs : 0 < s) (x : ℝ) : thetaPos H s x = theta H s x := by
  unfold thetaPos theta
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun j => ENNReal.toReal_ofReal (gauss_nonneg hs _)

theorem gauss_measurable : Measurable fun q : ℝ × ℝ => Flat.gauss q.1 q.2 := by
  unfold Flat.gauss
  refine Measurable.const_mul ?_ _
  have h : StronglyMeasurable (fun r : (ℝ × ℝ) × ℝ => cos (r.1.2*r.2) * exp (-(r.1.1*r.2^2))) :=
    (by fun_prop : Continuous fun r : (ℝ × ℝ) × ℝ => cos (r.1.2*r.2) * exp (-(r.1.1*r.2^2))).stronglyMeasurable
  exact h.integral_prod_right.measurable

theorem theta_measurable (H : ℝ) : Measurable fun q : ℝ × ℝ => thetaPos H q.1 q.2 := by
  unfold thetaPos
  refine (Measurable.tsum fun j => ?_).ennreal_toReal
  exact (gauss_measurable.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (q.1,q.2 + j*H))).ennreal_ofReal

attribute [local irreducible] thetaPos

def boxKernel (H t : ℝ) (p : Space × Space) : ℝ :=
  let f := fun d : Fin 3 => thetaPos H t (p.1 d - p.2 d)
  f 0 * (f 1 * f 2)

theorem boxKernel_measurable (H : ℝ) : Measurable fun x : (Space × Space) × ℝ => boxKernel H x.2 x.1 := by
  have h (d : Fin 3) : Measurable fun x : (Space × Space) × ℝ => thetaPos H x.2 (x.1.1 d - x.1.2 d) := by
    have h1 : Measurable fun x : (Space × Space) × ℝ => x.1.1 d :=
      (by fun_prop : Measurable fun z : Space => z d).comp (measurable_fst.comp measurable_fst)
    have h2 : Measurable fun x : (Space × Space) × ℝ => x.1.2 d :=
      (by fun_prop : Measurable fun z : Space => z d).comp (measurable_snd.comp measurable_fst)
    have h3 : Measurable fun x : (Space × Space) × ℝ => (x.2,x.1.1 d - x.1.2 d) :=
      measurable_snd.prodMk (h1.sub h2)
    have h4 := (theta_measurable H).comp h3
    simpa only [Function.comp_def] using h4
  have h' := (h 0).mul ((h 1).mul (h 2))
  unfold boxKernel
  dsimp only
  exact h'

/-! The grid of one torus. -/

def torusCells (T : CubicTorus G E m label ε) {H : ℝ} (hs : ((2*m:ℕ):ℝ)*ε = H) :
    Charts.Cells (volume.restrict (box H)) (mesh G label ε) where
  site z := label.symm (pick (2*m) ε z)
  density _ := 1
  measurable i := by
    have he : {z | label.symm (pick (2*m) ε z) = i} = {z | pick (2*m) ε z = label i} := by
      ext z; simp [Equiv.symm_apply_eq]
    rw [he]; exact pick_measurable _ _ _
  mass i := by
    have he : {z | label.symm (pick (2*m) ε z) = i} = {z | pick (2*m) ε z = label i} := by
      ext z; simp [Equiv.symm_apply_eq]
    rw [he,pick_volume T.step hs (Dvd.intro m rfl),one_mul]
    exact T.volume i

def onMesh (T : CubicTorus G E m label ε) {H : ℝ} (hH : 1 ≤ H) (hs : ((2*m:ℕ):ℝ)*ε = H)
    {κ d b : ℝ} (β : ℝ) (hκ : 0 < κ) (hb : 0 < b) (h₁ : b ≤ κ) (h₂ : κ ≤ d)
    (h₃ : |2*resid m ε κ β| ≤ d) (h₄ : H^3 ≤ d) :
    (cubicLaw G T.free.prob E β hκ).OnMesh (volume.restrict (box H)) d (4*16*512) b where
  data := data T (by rw [hs]; exact hH) hb h₁ h₂ h₃ (by rw [hs]; exact h₄)
  cells := torusCells T hs
  reference := by
    have hp : 1 ≤ ((2*m:ℕ):ℝ)*ε := by rw [hs]; exact hH
    have hC := (match_free T.free (data T hp hb h₁ h₂ h₃ (by rw [hs]; exact h₄)) rfl (fun _ _ _ => rfl)).2
    have hr : (cubicLaw G T.free.prob E β hκ).res = fun _ => 2*resid m ε κ β/2 := by
      funext i; rw [res_eq T hp β hκ i]; ring
    unfold Law.graph
    rw [hr]
    unfold Collars.Grid.graph Physical.Data.graph Charts.Mesh.scale
    congr 1
  gaussian := (match_free T.free (data T (by rw [hs]; exact hH) hb h₁ h₂ h₃ (by rw [hs]; exact h₄)) rfl
    (fun _ _ _ => rfl)).1

end Dyadic

/-- A sequence of cubic tori of one side with constant coefficients which converge. -/
structure CubicRun (H κ β : ℝ) where
  n : ℕ → ℕ
  m : ℕ → ℕ
  ε : ℕ → ℝ
  G : ∀ i, Collars.Grid (Fin (n i))
  E : ℕ → Reference
  label : ∀ i, Fin (n i) ≃ Collars.Site (2*m i)
  T : ∀ i, CubicTorus (G i) (E i) (m i) (label i) (ε i)
  side : ∀ i, ((2*m i:ℕ):ℝ)*ε i = H
  limit : Tendsto ε atTop (𝓝 0)
  k : ℕ → ℝ
  r : ℕ → ℝ
  pos : ∀ i, 0 < k i
  coupling : Tendsto k atTop (𝓝 κ)
  mass : Tendsto r atTop (𝓝 β)

namespace CubicRun
open Dyadic
variable {H κ β : ℝ} (R : CubicRun H κ β)

def law (i : ℕ) : Law := cubicLaw (R.G i) (R.T i).free.prob (R.E i) (R.r i) (R.pos i)

theorem nonzero (i : ℕ) : NeZero (2*R.m i) := Dyadic.nonzero (R.T i)

theorem refining : Refining H (fun i => 2*R.m i) R.ε :=
  ⟨fun i => ⟨by have := (R.T i).two; omega,(R.T i).step,R.side i⟩,R.limit⟩

attribute [local instance] CubicRun.nonzero

/-- The common limit of the residuals. -/
theorem resid_limit (hH : 1 ≤ H) (κ β : ℝ) : ∃ ρ : ℝ, ∀ R : CubicRun H κ β,
    Tendsto (fun i => resid (R.m i) (R.ε i) (R.k i) (R.r i)) atTop (𝓝 ρ) := by
  obtain ⟨c₃,c₄,h⟩ := rows_limit hH
  refine ⟨β + 6*κ*gapLimit H 0 - 48*κ^2*c₃,fun R => ?_⟩
  have h₁ := corner_point hH R.refining
  have h₂ := (h R.refining).1
  exact (R.mass.add ((R.coupling.const_mul 6).mul h₁)).sub (((R.coupling.pow 2).const_mul 48).mul h₂)

theorem bounds (hκ : 0 < κ) {u : ℕ → ℝ} {ρ : ℝ} (hu : Tendsto u atTop (𝓝 ρ)) :
    ∃ d b : ℝ, 0 < b ∧ ∀ i, b ≤ R.k i ∧ R.k i ≤ d ∧ |2*u i| ≤ d := by
  obtain ⟨d₁,h₁⟩ := R.coupling.bddAbove_range
  obtain ⟨d₂,h₂⟩ := (hu.const_mul 2).abs.bddAbove_range
  obtain ⟨d₃,h₃⟩ := (R.coupling.inv₀ hκ.ne').bddAbove_range
  have e₁ (i) : R.k i ≤ d₁ := h₁ ⟨i,rfl⟩
  have e₂ (i) : |2*u i| ≤ d₂ := h₂ ⟨i,rfl⟩
  have e₃ (i) : (R.k i)⁻¹ ≤ d₃ := h₃ ⟨i,rfl⟩
  have hd : 0 < d₃ := (inv_pos.mpr (R.pos 0)).trans_le (e₃ 0)
  exact ⟨max d₁ d₂,d₃⁻¹,inv_pos.mpr hd,fun i => ⟨inv_le_of_inv_le₀ (R.pos i) (e₃ i),
    (e₁ i).trans (le_max_left _ _),(e₂ i).trans (le_max_right _ _)⟩⟩

def flow (t : ℝ) (i : ℕ) (p : Space × Space) : ℝ :=
  ((torusCells (R.T i) (R.side i)).embedded t).val p

theorem flow_eq (hH : 1 ≤ H) (t : ℝ) (i : ℕ) (p : Space × Space) : R.flow t i p =
    TimeWalk.heat (R.ε i) t (pick (2*R.m i) (R.ε i) p.2 0) (pick (2*R.m i) (R.ε i) p.1 0) *
    (TimeWalk.heat (R.ε i) t (pick (2*R.m i) (R.ε i) p.2 1) (pick (2*R.m i) (R.ε i) p.1 1) *
      TimeWalk.heat (R.ε i) t (pick (2*R.m i) (R.ε i) p.2 2) (pick (2*R.m i) (R.ε i) p.1 2)) := by
  have hp : 1 ≤ ((2*R.m i:ℕ):ℝ)*R.ε i := by rw [R.side i]; exact hH
  have hq (z : Space) : place (R.label i) ((R.label i).symm (pick (2*R.m i) (R.ε i) z)) =
      (cubesCell (2*R.m i)).symm (pick (2*R.m i) (R.ε i) z) := by
    rw [place,Equiv.trans_apply,Equiv.apply_symm_apply]
  change √1 * (mesh (R.G i) (R.label i) (R.ε i)).kernel t
    ((R.label i).symm (pick (2*R.m i) (R.ε i) p.1)) ((R.label i).symm (pick (2*R.m i) (R.ε i) p.2)) * √1 = _
  rw [Real.sqrt_one,one_mul,mul_one,(heat (R.T i) hp).1,hq,hq]
  rfl

theorem flow_bound (hH : 1 ≤ H) {t : ℝ} (ht : 0 < t) (i : ℕ) (p : Space × Space) :
    |R.flow t i p| ≤ 4*16*512*(1 + t^(-(3:ℝ)/2)) := by
  have hp : 1 ≤ ((2*R.m i:ℕ):ℝ)*R.ε i := by rw [R.side i]; exact hH
  have hh := box_heat (N := 2*R.m i) (by have := (R.T i).two; omega) (R.T i).step hp
  have he : R.flow t i p = Rectangular.kernel (R.ε i) t
      ((cubesCell (2*R.m i)).symm (pick (2*R.m i) (R.ε i) p.2))
      ((cubesCell (2*R.m i)).symm (pick (2*R.m i) (R.ε i) p.1)) := R.flow_eq hH t i p
  rw [he,abs_of_nonneg (hh.nonneg t ht.le _ _)]
  exact hh.heat_bound t ht _ _

theorem axis_limit (hH : 1 ≤ H) {t : ℝ} (ht : 0 < t) {x y : Space} (d : Fin 3)
    (hx : |x d| < H/2) (hy : |y d| < H/2)
    (a : Tendsto (fun i => ((pick (2*R.m i) (R.ε i) x d).valMinAbs:ℝ)*R.ε i) atTop (𝓝 (x d)))
    (b : Tendsto (fun i => ((pick (2*R.m i) (R.ε i) y d).valMinAbs:ℝ)*R.ε i) atTop (𝓝 (y d))) :
    Tendsto (fun i => TimeWalk.heat (R.ε i) t (pick (2*R.m i) (R.ε i) y d)
      (pick (2*R.m i) (R.ε i) x d)) atTop (𝓝 (thetaPos H t (x d - y d))) := by
  rw [theta_pos ht]
  have hm : Tendsto (fun i => (((pick (2*R.m i) (R.ε i) x d).valMinAbs -
      (pick (2*R.m i) (R.ε i) y d).valMinAbs : ℤ):ℝ)*R.ε i) atTop (𝓝 (x d - y d)) :=
    (a.sub b).congr fun i => by push_cast; ring
  have h := circle_limit (H := H) (zero_lt_one.trans_le hH) ((abs_sub _ _).trans (by linarith)) ht
    (N := fun i => 2*R.m i) (fun i => (R.T i).step) R.limit R.side hm
  refine h.congr fun i => ?_
  rw [LineWalk.shift (R.T i).step t (pick (2*R.m i) (R.ε i) y d),Int.cast_sub,ZMod.coe_valMinAbs,
    ZMod.coe_valMinAbs]

theorem flow_limit (hH : 1 ≤ H) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ p ∂(volume.restrict (box H)).prod (volume.restrict (box H)),
      Tendsto (fun i => R.flow t i p) atTop (𝓝 (boxKernel H t p)) := by
  let ν := volume.restrict (box H)
  have hc := (inside_ae (H := H)).and
    (centers (H := H) (N := fun i => 2*R.m i) (fun i => (R.T i).step) R.side R.limit)
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hc
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hc
  filter_upwards [h₁,h₂] with p a b
  have hd (d : Fin 3) := R.axis_limit hH ht (x := p.1) (y := p.2) d (a.1 d) (b.1 d) (a.2 d) (b.2 d)
  exact ((hd 0).mul ((hd 1).mul (hd 2))).congr fun i => (R.flow_eq hH t i p).symm

/-- Heat kernels of the tori on the box. -/
theorem heat_strong (hH : 1 ≤ H) {t : ℝ} (ht : 0 < t) (hf : IsFiniteMeasure (volume.restrict (box H))) :
    Charts.Strong ((volume.restrict (box H)).prod (volume.restrict (box H))) 2
      (R.flow t) (boxKernel H t) := by
  have hm (i) : Measurable (R.flow t i) := ((torusCells (R.T i) (R.side i)).embedded t).meas
  exact Charts.Converges.bounded_strong ⟨hm,tendstoInMeasure_of_tendsto_ae
    (fun i => (hm i).aestronglyMeasurable) (R.flow_limit hH ht)⟩ (R.flow_bound hH ht)

theorem constant_converges {μ : Measure Space} [IsFiniteMeasure μ] {u : ℕ → ℝ} {c : ℝ}
    (hu : Tendsto u atTop (𝓝 c)) : Charts.Converges μ (fun i _ => u i) (fun _ => c) :=
  ⟨fun _ => measurable_const,tendstoInMeasure_of_tendsto_ae
    (fun _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => hu)⟩

/-- Any two sequences of cubic tori of one side with the same limiting coefficients are matched. -/
theorem matched (hH : 1 ≤ H) (hκ : 0 < κ) (R S : CubicRun H κ β) : Law.Matched R.law S.law := by
  obtain ⟨ρ,hρ⟩ := resid_limit hH κ β
  obtain ⟨d₁,b₁,hb₁,h₁⟩ := R.bounds hκ (hρ R)
  obtain ⟨d₂,b₂,hb₂,h₂⟩ := S.bounds hκ (hρ S)
  let d := max (max d₁ d₂) (H^3)
  let b := min b₁ b₂
  have hb : 0 < b := lt_min hb₁ hb₂
  have hf : IsFiniteMeasure (volume.restrict (box H)) := box_finite (zero_le_one.trans hH)
  have e₁ : d₁ ≤ d := (le_max_left _ _).trans (le_max_left _ _)
  have e₂ : d₂ ≤ d := (le_max_right _ _).trans (le_max_left _ _)
  have e₃ : H^3 ≤ d := le_max_right _ _
  let X (i) := onMesh (R.T i) hH (R.side i) (R.r i) (R.pos i) hb
    ((min_le_left _ _).trans (h₁ i).1) ((h₁ i).2.1.trans e₁) ((h₁ i).2.2.trans e₁) e₃
  let Y (i) := onMesh (S.T i) hH (S.side i) (S.r i) (S.pos i) hb
    ((min_le_right _ _).trans (h₂ i).1) ((h₂ i).2.1.trans e₂) ((h₂ i).2.2.trans e₂) e₃
  have half {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 ρ)) : Tendsto (fun i => 2*u i/2) atTop (𝓝 ρ) :=
    hu.congr fun i => by ring
  exact ⟨{
    space := Space
    ν := volume.restrict (box H)
    finite := hf
    d := d
    a := 4*16*512
    b := b
    first := X
    second := Y
    P := boxKernel H
    lam := fun _ => κ
    m := fun _ => ρ
    measurable_k := measurable_const
    measurable_m := measurable_const
    left := {
      heat := {
        D := 1
        pos := zero_le_one
        lower := fun _ _ => by change (1:ℝ) ≤ 1*1; norm_num
        upper := fun _ _ => by change √(1:ℝ) ≤ 1; norm_num
        densities := fun _ => tendsto_const_nhds
        meas := boxKernel_measurable H
        heat := fun t ht => R.heat_strong hH ht hf }
      coupling := constant_converges R.coupling
      residual := constant_converges (half (hρ R)) }
    right := {
      heat := {
        D := 1
        pos := zero_le_one
        lower := fun _ _ => by change (1:ℝ) ≤ 1*1; norm_num
        upper := fun _ _ => by change √(1:ℝ) ≤ 1; norm_num
        densities := fun _ => tendsto_const_nhds
        meas := boxKernel_measurable H
        heat := fun t ht => S.heat_strong hH ht hf }
      coupling := constant_converges S.coupling
      residual := constant_converges (half (hρ S)) } }⟩

end CubicRun
end Ordered.Profile.Built
end
