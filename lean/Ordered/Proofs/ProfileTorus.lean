-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileGeometry
public import Ordered.Proofs.ProfileTransport

/-!
# Using one cubic grid for dilation, reflections and sampling

The common vacuum limit on the torus now follows from free approximation data.
-/

@[expose] public section
noncomputable section

namespace Ordered.Profile

open Filter Topology MeasureTheory Set

open Ordered.Collars Ordered.Curvature Ordered.Pressure

variable {R H lam mu b x : ℝ}

/-- Data of a single dyadic torus. The lattice integral is the large
torus in the p=1 dilation. The origin of the coordinates is its center. -/
structure Torus (D : Dilation H 1) where
  m : ℕ
  nz : NeZero (2*m)
  label : Fin D.n ≃ Site (2*m)
  ε : ℝ
  positive : 0 < ε
  size : ((2*m : ℕ):ℝ) * ε = H
  pos : Site (2*m) → Space
  prob : IsProbabilityMeasure D.big.μ

namespace Torus

attribute [local instance] nz
variable {D : Dilation H 1} (T : Torus D)

def integral (lam mu : ℝ) (a : Site (2*T.m) → ℝ) :=
  D.big.localPressure D.E.rows (fun i => lam*a (T.label i))
    (fun i => dFlat lam mu (a (T.label i))/2)

def profile (R : ℝ) (hb : 0 < b) (x : ℝ) (v : Bool) (i : Site (2*T.m)) :=
  radial R hb x v ‖T.pos i‖

/-- Three half-spin integral identities are sufficient. The two pieces
use the same boundary map, including every crossing bond. -/
structure CutIdentity (a l r : ℝ) where
  Ω : Type
  measurable : MeasurableSpace Ω
  μ : Measure Ω
  sigma : SigmaFinite μ
  n : ℕ
  boundary : Ω → Fin n → ℝ
  f : Ω → ℝ
  g : Ω → ℝ
  hq : Measurable boundary
  hf : Measurable f
  hg : Measurable g
  original : Bond.partition μ boundary f g = Real.exp a
  left : Bond.partition μ boundary f f = Real.exp l
  right : Bond.partition μ boundary g g = Real.exp r

def CutIdentity.split {a l r : ℝ} (I : CutIdentity a l r) : Bond.Split a l r := by
  let := I.measurable
  let := I.sigma
  exact Bond.Split.of_partition I.μ I.boundary I.f I.g I.hq I.hf I.hg I.original I.left I.right

def Cuts (lam mu : ℝ) := ∀ a : Site (2*T.m) → ℝ, (∀ i, a i ∈ ratios) → ∀ d k,
  CutIdentity (T.integral lam mu a)
    (T.integral lam mu (a ∘ Site.left T.m d k))
    (T.integral lam mu (a ∘ Site.right T.m d k))

def makeTest (hr : 0 < R) (hb : 0 < b) (hx : x ∈ Icc (1:ℝ) 5)
    (cut : T.Cuts lam mu) (v : Bool) : Test T.m (T.integral lam mu) where
  c := T.profile R hb x v
  parameter _ := radial_mem hr hb hx v _
  cut a d k := (cut (fun i => a i) (fun i => by
    obtain ⟨j,hj⟩ := (a i).property
    rw [← hj]
    exact radial_mem hr hb hx v _) d k).split

def mesh (hr : 0 < R) (hb : 0 < b) (hx : x ∈ Icc (1:ℝ) 5) (cut : T.Cuts lam mu) : Mesh H :=
  ⟨2*T.m,T.nz,T.m,rfl,T.ε,T.positive,T.size,T.integral lam mu,
   T.makeTest hr hb hx cut false,T.makeTest hr hb hx cut true⟩

theorem homogeneous_eq (hr : 0 < R) (hb : 0 < b) (hx : x ∈ Icc (1:ℝ) 5)
    (cut : T.Cuts lam mu) (q : ℝ) :
    (T.mesh hr hb hx cut).pressure q = D.normalized lam mu q (dFlat lam mu q/2) := by
  unfold Mesh.pressure homogeneous Dilation.normalized Dilation.large
  rw [sub_div]
  simp only [mesh,integral,Grid.homogeneousLog,mul_one]

/-- The finite-mesh Wick prescription at a constant parameter. -/
def constant (D : Dilation H 1) (h : IsProbabilityMeasure D.big.μ)
    (mu : ℝ) (hl : 0 < lam) {q : ℝ} (hq : q ∈ ratios) : Law where
  n := D.n
  G := D.big
  probability := h
  rows _ := ⟨D.E.γ,D.E.j,D.E.h,D.E.tri⟩
  k _ := lam*q
  b _ := dFlat lam mu q/2
  pos _ := mul_pos hl ((by norm_num : (0:ℝ)<1/5).trans_le hq.1)

def ref (D : Dilation H 1) : LocalRows := ⟨D.E.γ,D.E.j,D.E.h,D.E.tri⟩

/-- Only finite combinations of rows of the periodic and lattice references. -/
def rowSum (D : Dilation H 1) (j : Fin 4) :=
  ∑ i, D.big.w i * channel (ref D) (graphRows D.big.w D.big.C i) 1 1 j

def power (lam mu q : ℝ) : Fin 4 → ℝ :=
  ![lam*q,dFlat lam mu q/2,(lam*q)^2,(lam*q)^3]

theorem shift_constant (D : Dilation H 1) (h : IsProbabilityMeasure D.big.μ)
    (mu : ℝ) (hl : 0 < lam) {q : ℝ} (hq : q ∈ ratios) :
    (constant D h mu hl hq).shift = ∑ j, power lam mu q j * rowSum D j := by
  rw [← shift_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold partialShift constant rowSum
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases j <;> simp [ref,channel,power] <;> ring

theorem power_cont (lam mu : ℝ) (j : Fin 4) :
    ContinuousOn (fun q => power lam mu q j) ratios := by
  have hp : ∀ a ∈ ratios, a ≠ (0:ℝ) := fun _ ha =>
    ((by norm_num : (0:ℝ)<1/5).trans_le ha.1).ne'
  fin_cases j <;> simp [power,dFlat] <;> fun_prop (disch := exact hp)

end Torus
/-- Restrict the p=1 approximation to the dyadic meshes in use. -/
def cubeGrid (L : Lattices lam mu) (hH : 0 < H) := (L.approximation H hH 1 one_pos).D

attribute [local instance] Torus.nz

/-- The uniformity inputs are common free mesh limits for a
constant and a converging parameter, and convergence of four integrated
row combinations. No pressure estimate for a varying test is required. -/
structure Cubes (L : Lattices lam mu) (hH : 0 < H) where
  index : ℕ → ℕ
  refine : Tendsto index atTop atTop
  T : ∀ i, Torus (cubeGrid L hH (index i))
  step : Tendsto (fun i => (T i).ε) atTop (𝓝 0)
  cuts : ∀ i, (T i).Cuts lam mu
  hl : 0 < lam
  row : ∀ j, ∃ s, Tendsto (fun i => Torus.rowSum (cubeGrid L hH (index i)) j) atTop (𝓝 s)
  scale : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ q : ℕ → ℝ, ∀ hq : ∀ i, q i ∈ ratios,
    ∀ a : ℝ, ∀ ha : a ∈ ratios, Tendsto q atTop (𝓝 a) →
      Law.Matched (fun i => Torus.constant _ (T (φ i)).prob mu hl (hq i))
        (fun i => Torus.constant _ (T (φ i)).prob mu hl ha)
  cells : ∀ i, Cells (volume.restrict (box H)) (Site (2*(T i).m)) (T i).ε
  centers : ∀ᵐ z ∂volume.restrict (box H),
    Tendsto (fun i => (T i).pos ((cells i).pick z)) atTop (𝓝 z)

namespace Cubes

variable {L : Lattices lam mu} {hH : 0 < H} (P : Cubes L hH)

def D (i : ℕ) := cubeGrid L hH (P.index i)

def W (hr : 0 < R) (hb : 0 < b) {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) (i : ℕ) :=
  (P.T i).mesh hr hb (ha i) (P.cuts i)

theorem fixed_parameter {q : ℝ} (hq : q ∈ ratios) :
    Tendsto (fun i => (P.D i).normalized lam mu q (dFlat lam mu q/2))
      atTop (𝓝 (L.P H q)) :=
  ((L.approximation H hH 1 one_pos).limit q ((by norm_num : (0:ℝ)<1/5).trans_le hq.1)
    (fun _ => dFlat lam mu q/2) tendsto_const_nhds).comp P.refine

theorem varying_parameter (T₀ : ScaleEvolution.Calculus) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (q : ℕ → ℝ) (hq : ∀ i, q i ∈ ratios) (a : ℝ) (ha : a ∈ ratios)
    (ht : Tendsto q atTop (𝓝 a)) :
    Tendsto (fun i => (P.D (φ i)).normalized lam mu (q i) (dFlat lam mu (q i)/2))
      atTop (𝓝 (L.P H a)) := by
  let X := fun i => Torus.constant (P.D (φ i)) (P.T (φ i)).prob mu P.hl (hq i)
  let Y := fun i => Torus.constant (P.D (φ i)) (P.T (φ i)).prob mu P.hl ha
  obtain ⟨m,hm,hm'⟩ := (P.scale φ hφ q hq a ha ht).common_limit T₀
  have hc : Tendsto (fun i => (X i).common - (Y i).common) atTop (𝓝 0) := by
    simpa only [sub_self] using! hm.sub hm'
  have hu : Tendsto q atTop (𝓝[ratios] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hq⟩
  choose s hs using P.row
  have hd (j : Fin 4) := (hs j).comp hφ.tendsto_atTop
  have hx := tendsto_finsetSum Finset.univ (fun j _ =>
    ((Torus.power_cont lam mu j _ ha).tendsto.comp hu).mul (hd j))
  have hy := tendsto_finsetSum Finset.univ (fun j _ =>
    (hd j).const_mul (Torus.power lam mu a j))
  have hshift : Tendsto (fun i => (X i).shift - (Y i).shift) atTop (𝓝 0) := by
    have hdiff := hx.sub hy
    rw [sub_self] at hdiff
    refine hdiff.congr fun i => ?_
    exact congrArg₂ (· - ·)
      (Torus.shift_constant (P.D (φ i)) (P.T (φ i)).prob mu P.hl (hq i)).symm
      (Torus.shift_constant (P.D (φ i)) (P.T (φ i)).prob mu P.hl ha).symm
  have hlog : Tendsto (fun i => (X i).localLog - (Y i).localLog) atTop (𝓝 0) := by
    rw [← add_zero (0:ℝ)]
    refine (hc.add hshift).congr (fun i => ?_)
    linarith [(X i).difference,(Y i).difference]
  have hf := (P.fixed_parameter ha).comp hφ.tendsto_atTop
  have h := (hlog.div_const (H^3)).add hf
  rw [zero_div,zero_add] at h
  refine h.congr fun i => ?_
  change ((P.D (φ i)).big.homogeneousLog (P.D (φ i)).E (lam * q i) (dFlat lam mu (q i)/2) -
    (P.D (φ i)).big.homogeneousLog (P.D (φ i)).E (lam * a) (dFlat lam mu a/2)) / H^3 +
    (P.D (φ i)).normalized lam mu a (dFlat lam mu a/2) = _
  unfold Dilation.normalized Dilation.large
  ring

theorem uniform (T₀ : ScaleEvolution.Calculus) (h : 2 ≤ H) (hr : 0 < R) (hb : 0 < b) {a : ℕ → ℝ}
    (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) :
    TendstoUniformlyOn (fun i => (P.W hr hb ha i).pressure) (L.flat.P H) atTop ratios := by
  apply fixed_uniform h L.flat (P.W hr hb ha)
  intro φ hφ q hq y hy ht
  exact (P.varying_parameter T₀ φ hφ q hq y hy ht).congr fun i =>
    ((P.T (φ i)).homogeneous_eq hr hb (ha (φ i)) (P.cuts (φ i)) (q i)).symm

theorem profile_limit (hr : 0 < R) (hb : 0 < b) {a : ℕ → ℝ}
    (hx : x ∈ Icc (1:ℝ) 5) (ht : Tendsto a atTop (𝓝 x)) (v : Bool) :
    ∀ᵐ z ∂volume.restrict (box H), radial R hb x v ‖z‖ ∈ ratios ∧
      Tendsto (fun i => (P.T i).profile R hb (a i) v ((P.cells i).pick z))
        atTop (𝓝 (radial R hb x v ‖z‖)) := by
  filter_upwards [P.centers] with z hz
  refine ⟨radial_mem hr hb hx _ _,?_⟩
  have hs := ((arc_cont R v).tendsto _).comp (((clock_cont R).tendsto _).comp hz.norm)
  have hp := ((continuous_profile R).tendsto _).comp hs
  have hχ := ((ramp R hb).continuous.tendsto _).comp hs
  exact (hp.add (hχ.mul (ht.sub hp))).div hp (Real.exp_pos _).ne'

def sampling (hr : 0 < R) (hb : 0 < b) (hside : 16*R ≤ H) {a : ℕ → ℝ}
    (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) (hx : x ∈ Icc (1:ℝ) 5)
    (ht : Tendsto a atTop (𝓝 x)) : Sampling (ramp R hb) x (P.W hr hb ha) where
  Ω := Space
  measurable := inferInstance
  ν := volume.restrict (box H)
  finite := box_finite hH.le
  cells := P.cells
  a z := radial R hb x false ‖z‖
  b z := radial R hb x true ‖z‖
  left := P.profile_limit hr hb hx ht false
  right := P.profile_limit hr hb hx ht true
  jacobian := jacobian hr hb hx (box_contains hr hside)

end Cubes

end Ordered.Profile
