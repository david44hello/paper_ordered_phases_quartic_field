-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsWalk
public import Ordered.Proofs.ChartsSmooth
public import Ordered.Proofs.ChartsRows

/-!
# Linked finite data for the two actions
Both scale covariances
are the graph inverses and both reference subtractions use the corresponding
infinite walks. Profile-independent pieces of the two brackets are separated.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory

namespace Ordered.Charts

/-- The unmodified mesh, winding of its edges and representatives of the
second vertices. The concrete ring instance is `Physical.ringModel`. -/
structure RingModel (ι : Type*) where
  base : Mesh ι
  valid : base.Valid
  f : ι → ℝ
  pos : ∀ i, 0 < f i
  wind : ι → ι → ℤ
  offset : ι → ι → ℤ
  same : ∀ i, offset i i = 0

def Physical.ringModel (P : Physical) (F : Factor P) (n m N : ℕ)
    [NeZero m] [NeZero N] : RingModel (ZMod N × Latitude.Sites n m) where
  base := P.ring n m N
  valid := P.ring_valid n m N
  f i := F.f (P.instant i.1)
  pos _ := F.positive _
  wind := TimeLift.edges
  offset := TimeLift.edges
  same i := TimeLift.self i.1

namespace RingModel

variable {ι : Type*} [Fintype ι] (R : RingModel ι)

def mesh := R.base.change R.f
omit [Fintype ι] in
theorem ok : R.mesh.Valid := R.valid.change R.pos
def line := R.valid.reference R.wind R.offset
def C := R.ok.C
def K (i j : ι) := R.line.F i j 0 / Real.sqrt (R.f i * R.f j)
def KT := R.valid.KT R.f
def V := R.base.pot R.f
def diag (i : ι) := R.C i i - R.K i i
def images (i : ι) := (R.line.periodic i i - R.line.F i i 0) / R.f i
def cubes (i : ι) := R.line.cube R.base i - R.mesh.row R.C 1 i

theorem KT_symm (i j : ι) : R.KT j i = R.KT i j := by
  unfold KT Mesh.Valid.KT
  rw [R.valid.C_symm i j, mul_comm (R.f j)]

theorem K_diag (i : ι) : R.K i i = R.line.F i i 0 / R.f i := by
  rw [K, ← sq, Real.sqrt_sq (R.pos i).le]

theorem line_diag (i : ι) :
    R.line.F i i 0 = (R.valid.cover R.wind).prob (i,0) (i,0) / R.base.w i := by
  simp [line, Mesh.Valid.reference, Mesh.Valid.image, R.same]

theorem diag_eq (i : ι) :
    R.diag i = (∑ j, R.mesh.w j * R.C i j * ((R.V j - 1) * R.KT j i)) + R.images i := by
  rw [diag, K_diag]
  exact Physical.diagonal_split R.valid R.pos (R.valid.periodized R.wind R.offset) i

def omitted (i : ι) := ∑ j, R.base.w j *
  ∑' n : ℤ, if n = 0 then 0 else R.line.F i j n ^ 3

def ratio (i j : ι) := (Real.sqrt (R.f i) / Real.sqrt (R.f j))^3

def transport (i : ι) := ∑ j, R.mesh.w j * (R.ratio i j - 1) * R.K i j ^ 3

lemma convert_cube (i j : ι) :
    R.base.w j * R.line.F i j 0 ^ 3 = R.mesh.w j * R.ratio i j * R.K i j ^ 3 := by
  simp only [mesh, Mesh.change, ratio, K, Real.sqrt_mul (R.pos i).le]
  have hi := Real.sqrt_pos.mpr (R.pos i)
  have hj := Real.sqrt_pos.mpr (R.pos j)
  field_simp
  rw [show Real.sqrt (R.f j) ^ 6 = R.f j ^ 3 by
    rw [show 6 = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (R.pos j).le]]

theorem cubes_eq (i : ι) :
    R.cubes i = R.omitted i + R.transport i + (R.mesh.row R.K 1 i - R.mesh.row R.C 1 i) := by
  have he : R.line.cube R.base i = R.omitted i + R.transport i + R.mesh.row R.K 1 i := by
    simp only [Line.cube, omitted, transport, Mesh.row, Pi.one_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hs : Summable (fun n => R.line.F i j n ^ 3) := R.valid.line_summable ..
    rw [hs.tsum_eq_add_tsum_ite 0, mul_add, R.convert_cube]
    ring
  rw [cubes, he]
  ring

variable (P : Physical) (a : ι → ℝ)

def k := P.quartic R.f a
def deltaRow := R.mesh.increment R.C (R.k P a)
def e := P.ringRem R.base R.f a R.line R.C

theorem e_eq (i : ι) :
    R.e P a i = P.ringE (a i) (R.f i) (R.V i) (R.diag i)
      (Physical.bracket (R.k P a i) (R.cubes i) (R.deltaRow P a i)) := by
  unfold e Physical.ringRem
  rw [diag, K_diag, Mesh.split_bracket]
  rfl

theorem action (x : ι → ℝ) :
    let I := R.mesh.interaction R.C (R.k P a) (R.e P a) R.ok.C_symm
    R.base.action (fun i => P.lam * a i) (P.lineMass R.base a R.line)
      (Mesh.liftField R.f x) = R.mesh.action 0 1 x + I x - I 0 :=
  P.transformed_Wick R.valid R.pos a R.line x

end RingModel

/-- The second mesh has the same prescribed lattice spacing as its reference. -/
structure CubicModel (ι : Type*) where
  mesh : Mesh ι
  valid : mesh.Valid
  h : ℝ
  hpos : 0 < h
  f : ι → ℝ
  pos : ∀ i, 0 < f i

def Net.cubicModel {X : Type*} [MetricSpace X] {h : ℝ} {seed : Set X} (N : Net h seed)
    {vol area : Set X → ℝ} (hh : 0 < h) (hv : ∀ i ∈ N.centers, 0 < vol (N.cell i))
    (ha : ∀ s, 0 ≤ area s) {P : Physical} (F : Factor P) (t : X → ℝ) : CubicModel N.centers where
  mesh := N.mesh vol area
  valid := N.valid_mesh hv ha
  h := h
  hpos := hh
  f i := F.f (t i)
  pos _ := F.positive _

namespace CubicModel

variable {ι : Type*} [Fintype ι] (H : CubicModel ι)

def lattice := Cubic.reference H.hpos
def C := H.valid.C
def diag (i : ι) := H.C i i - H.lattice.E 0
def cubes (i : ι) := H.lattice.cube - H.mesh.row H.C 1 i

/-- For any common local ball, only a local difference of cubes and
a difference of exterior tails remain. -/
def far (E₀ C₀ : ι → ι → ℝ) (i : ι) :=
  (H.lattice.cube - H.mesh.row E₀ 1 i) - (H.mesh.row H.C 1 i - H.mesh.row C₀ 1 i)

theorem cubes_eq (E₀ C₀ : ι → ι → ℝ) (i : ι) :
    H.cubes i = H.far E₀ C₀ i + (H.mesh.row E₀ 1 i - H.mesh.row C₀ 1 i) := by
  unfold cubes far
  ring

variable (P : Physical) (a : ι → ℝ)

def k := P.quartic H.f a
def deltaRow := H.mesh.increment H.C (H.k P a)
def e := P.cubicRem H.mesh H.f a H.C H.lattice

theorem e_eq (i : ι) :
    H.e P a i = P.cubicE (a i) (H.f i) (H.diag i)
      (Physical.bracket (H.k P a i) (H.cubes i) (H.deltaRow P a i)) := by
  unfold e Physical.cubicRem
  rw [Mesh.split_bracket]
  rfl

theorem action (x : ι → ℝ) :
    let I := H.mesh.interaction H.C (H.k P a) (H.e P a) H.valid.C_symm
    H.mesh.action (H.k P a) (fun i => P.cubicMass H.lattice (a i / H.f i)) x =
      H.mesh.action 0 1 x + I x - I 0 := by
  dsimp only
  rw [← funext (P.cubic_mass H.mesh H.f a H.C H.lattice)]
  exact H.mesh.scale_action _ _ _ H.valid.C_symm x

/-- The test profile can change on A while all exterior bare masses
stay at their original values, for any base remainder e₀. -/
theorem prescribe (A : Set ι) [DecidablePred (· ∈ A)] (a₀ e₀ : ι → ℝ)
    (he : ∀ i ∉ A, a i = a₀ i) (x : ι → ℝ) :
    let k₀ := H.k P a₀
    let r := H.mesh.glue H.C k₀ e₀ A (H.k P a) (H.e P a)
    let I := H.mesh.interaction H.C (H.k P a) r H.valid.C_symm
    H.mesh.action (H.k P a) (A.piecewise (fun i => P.cubicMass H.lattice (a i / H.f i))
      (H.mesh.bare H.C k₀ e₀)) x = H.mesh.action 0 1 x + I x - I 0 := by
  dsimp only
  unfold k
  rw [← funext (P.glued_mass H.mesh H.f a H.C H.lattice A a₀ e₀ he)]
  exact H.mesh.scale_action _ _ _ H.valid.C_symm x

end CubicModel

end Ordered.Charts
