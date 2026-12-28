-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Extremal
public import Ordered.Proofs.SurfaceKernel
public import Ordered.Proofs.SurfaceGeometry

/-! Conditional distributions of a finite block with its nearest exterior layer.
Uses the reindexing argument from the author's earlier library, QuarticField.BlockChart
(Copyright (C) Dave Goel 2026--now. Apache-2.0). -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Surface

open LatticeGibbs.Quartic
open Split
open Ordered.Comparison

variable {n s : ℕ} {p : Parameters} {B D : Finset Site}
  {I : Type} [Fintype I] {J : I → I → ℝ} {h : I → ℝ}

def quad (p : Parameters) (n : ℕ) (I : Type) : I → ℝ := fun _ => diagonal p n
def quart (p : Parameters) (n : ℕ) (I : Type) : I → ℝ := fun _ => p.coupling * mesh n ^ 3
def full (p : Parameters) (n : ℕ) (J : I → I → ℝ) (h : I → ℝ) :=
  gibbsMeasure J h (quad p n I) (quart p n I)
def bonds (n : ℕ) (B : Finset Site) (i j : ↥B) := interaction n adj i.val j.val
def field (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) (i : ↥B) :=
  mesh n ^ 3 * p.field + ∑ j : ↥(exteriorSites B), interaction n adj i.val j.val * η j
def bulk (p : Parameters) (n : ℕ) (I : Type) : I → ℝ := fun _ => mesh n ^ 3 * p.field
def clip (n : ℕ) (I : Type) := {φ : I → ℝ | ∀ i, |φ i| ≤ (mesh n)⁻¹}
def cut (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) :=
  normalized (pinned p n B η).toMeasure (cutEvent n B)

omit [Fintype I] in
theorem clip_meas (n : ℕ) (I : Type) [Fintype I] : MeasurableSet (clip n I) := by
  simp only [clip,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).abs measurable_const

omit [Fintype I] in
theorem qp (p : Parameters) (n : ℕ) (i : I) : 0 < quart p n I i :=
  mul_pos p.positive (pow_pos (mesh_pos n) _)

theorem full_prob (p : Parameters) (n : ℕ) (J : I → I → ℝ) (h : I → ℝ) :
    IsProbabilityMeasure (full p n J h) :=
  isProbabilityMeasure_gibbsMeasure _ _ _ _ (qp p n)

theorem clip_pos (p : Parameters) (n : ℕ) (J : I → I → ℝ) (h : I → ℝ) :
    0 < full p n J h (clip n I) := by
  refine pos_of_ne_zero fun hz => ?_
  unfold full gibbsMeasure at hz
  rw [withDensity_apply_eq_zero (measurable_density _ _ _ _)] at hz
  have hpos := Metric.isOpen_ball.measure_pos (volume : Measure (I → ℝ))
    ((Metric.nonempty_ball (x := (0 : I → ℝ))).mpr (inv_pos.mpr (mesh_pos n)))
  refine hpos.ne' (measure_mono_null ?_ hz)
  intro φ hφ
  refine ⟨(ENNReal.ofReal_pos.mpr (density_pos _ _ _ _ (qp p n) φ)).ne', ?_⟩
  intro j
  rw [Metric.mem_ball,dist_zero_right] at hφ
  exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm φ j).trans hφ.le)

theorem cut_prob (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) :
    IsProbabilityMeasure (cut p n B η) :=
  normalized_prob (pinned p n B η).toMeasure (clip_pos p n (bonds n B) (field p n B η))

theorem symmetric {R : Type} [Ring R] (n : ℕ) (i j : Fin 3 → R) :
    interaction n adj i j = interaction n adj j i := by
  unfold interaction
  rw [show adj i j ↔ adj j i from ⟨adj_symm,adj_symm⟩]

/-- The injection of exterior neighbours, and the exact internal bonds
and incoming fields of the restricted finite graph. -/
structure Chart (p : Parameters) (n : ℕ) (B : Finset Site)
    (J : I → I → ℝ) (h : I → ℝ) where
  A : I → Prop
  e : ↥B ≃ In A
  layer : ↥(exteriorSites B) ↪ Out A
  edges : ∀ i j, J (e i).val (e j).val = bonds n B i j
  incoming : ∀ y i, source A J h y (e i) = field p n B (y ∘ layer) i

namespace Chart

variable (d : Chart p n B J h)

def read (φ : I → ℝ) (i : ↥B) := φ (d.e i).val

theorem measurable : Measurable d.read := Measurable.of_eval fun i => measurable_pi_apply (d.e i).val

def given (F : (↥B → ℝ) → ℝ) :=
  conditional d.A J h (quad p n I) (quart p n I) (clip n (In d.A)) (F ∘ d.read)

theorem transport (F : (↥B → ℝ) → ℝ) (y : Out d.A → ℝ) :
    d.given F y = ∫ φ, F φ ∂cut p n B (y ∘ d.layer) := by
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) d.e
  have hT (x : ↥B → ℝ) (i) : T x (d.e i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) d.e x i
  have he (x) : T x ∈ clip n (In d.A) ↔ x ∈ cutEvent n B := by
    constructor
    · intro hx i
      simpa only [hT] using hx (d.e i)
    · intro hx j
      obtain ⟨i,rfl⟩ := d.e.surjective j
      simpa only [hT] using hx i
  have eq (x) : d.read (Split.join d.A (T x) y) = x := by
    funext i
    rw [read, join_left, hT]
  refine Reindex.cut d.e (J := bonds n B) (K := Jl d.A J)
    (h := field p n B (y ∘ d.layer)) (g := source d.A J h y)
    (r := quad p n ↥B) (l := quart p n ↥B)
    (s := left d.A (quad p n I)) (m := left d.A (quart p n I))
    d.edges (d.incoming y) (fun _ => rfl) (fun _ => rfl) (qp p n)
    (cut_measurable _ _) (clip_meas _ _) he
    (F := fun x => F (d.read (Split.join d.A x y))) (G := F) (fun x => congrArg F (eq x))

theorem extend {η : Pins B} (ha : admissible n η) :
    ∃ y ∈ clip n (Out d.A), y ∘ d.layer = η := by
  refine ⟨Function.extend d.layer η (fun _ => 0), ?_, ?_⟩
  · intro j
    by_cases hj : ∃ i, d.layer i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [d.layer.injective.extend_apply]
      exact ha i
    · rw [Function.extend_apply' _ _ _ hj,abs_zero]
      exact (inv_pos.mpr (mesh_pos n)).le
  · funext i
    exact d.layer.injective.extend_apply _ _ i

end Chart


-- Shifted box identities adapted from QuarticField.Shifted in the author's earlier library
-- (Copyright (C) Dave Goel 2026--now. Apache-2.0).
namespace Box

variable {d : Site}

theorem adjacent {x y : Site} : adj x y ↔ adj (x+d) (y+d) := by
  unfold adj
  simp only [Pi.add_apply]
  refine exists_congr fun i => and_congr ?_ ?_
  · omega
  · simp

/-- The translated free set and all of its neighbors are free in D. -/
structure Room (B D : Finset Site) (d : Site) : Prop where
  free : ∀ i ∈ B, i + d ∈ D
  layer : ∀ j ∈ exteriorSites B, j + d ∈ D

def inside (B : Finset Site) (d : Site) (i : ↥D) := i.val - d ∈ B

variable (r : Room B D d)
include r in
theorem all_neighbors (i : ↥B) (v : Site) (ha : adj (i.val + d) v) : v ∈ D := by
  have hadj : adj i.val (v-d) := (adjacent (d := d)).mpr (by rwa [sub_add_cancel])
  by_cases hv : v-d ∈ B
  · simpa using r.free _ hv
  · simpa using r.layer _ (boundary i.property hv hadj)

def sites (r : Room B D d) : ↥B ≃ In (inside (D := D) B d) where
  toFun i := ⟨⟨i.val+d,r.free _ i.property⟩,by simp [inside]⟩
  invFun j := ⟨j.val.val - d,j.property⟩
  left_inv i := Subtype.ext (add_sub_cancel_right i.val d)
  right_inv j := Subtype.ext (Subtype.ext (sub_add_cancel j.val.val d))


def layer (r : Room B D d) : ↥(exteriorSites B) ↪ Out (inside (D := D) B d) where
  toFun j := ⟨⟨j.val+d,r.layer _ j.property⟩,by simpa [inside] using (Finset.mem_sdiff.mp j.property).2⟩
  inj' _ _ he := Subtype.ext (add_right_cancel (congrArg (fun k => k.val.val) he))

theorem bond (n : ℕ) (x y d : Site) :
    interaction n adj (x+d) (y+d) = interaction n adj x y := by
  unfold interaction
  rw [← adjacent]

theorem vanishes (n : ℕ) (i : ↥B)
    (j : Out (inside (D := D) B d)) (hj : j ∉ Set.range (layer r)) :
    bonds n D (sites r i).val j.val = 0 := by
  have ha : ¬adj (i.val+d) j.val.val := by
    intro hh
    have he : adj i.val (j.val.val-d) := (adjacent (d := d)).mpr (by rwa [sub_add_cancel])
    exact hj ⟨⟨_,boundary i.property j.property he⟩,
      Subtype.ext (Subtype.ext (sub_add_cancel j.val.val d))⟩
  exact ite_eq_right ha

theorem incoming (p : Parameters) (n : ℕ) (η : Pins D)
    (y : Out (inside (D := D) B d) → ℝ) (i : ↥B) :
    Split.source (inside B d) (bonds n D) (field p n D η) y (sites r i) =
      field p n B (fun j => y (layer r j)) i := by
  have none (j : ↥(exteriorSites D)) :
      interaction n adj (sites r i).val.val j.val * η j = 0 := by
    have ha : ¬adj (i.val+d) j.val := fun h =>
      (Finset.mem_sdiff.mp j.property).2 (all_neighbors r i j.val h)
    exact mul_eq_zero.mpr (.inl (ite_eq_right ha))
  unfold Split.source field
  rw [Finset.sum_eq_zero (fun j _ => none j), add_zero]
  congr 1
  symm
  exact Fintype.sum_of_injective (layer r) (layer r).injective _ _
    (fun j hj => by rw [vanishes r n i j hj,zero_mul])
    (fun j => congrArg (· * y (layer r j)) (bond n i.val j.val d).symm)

def chart (p : Parameters) (n : ℕ) (η : Pins D) (r : Room B D d) :
    Chart p n B (bonds n D) (field p n D η) where
  A := inside B d
  e := sites r
  layer := layer r
  edges i j := bond n i.val j.val d
  incoming := incoming r p n η

end Box

namespace Periodic

def Fits (n s : ℕ) (B : Finset Site) : Prop :=
  ∀ x ∈ B ∪ exteriorSites B, ‖point n x‖ < (side s : ℝ)/2

def inside (n s : ℕ) (B : Finset Site) (u : Torus n s) :=
  u ∈ Set.range (fun i : ↥B => residue n s i.val)

variable (r : Fits n s B)

theorem edge {x y : Site} (he : adj x y) : adj (residue n s x) (residue n s y) := by
  obtain ⟨i,hi,ho⟩ := he
  exact ⟨i, by rcases hi with he|he <;> simp [residue,he],
    fun j hj => by simp [residue,ho j hj]⟩

theorem lift_edge {x : Site} {i : Torus n s} (he : adj (residue n s x) i) :
    ∃ y, adj x y ∧ residue n s y = i := by
  obtain ⟨k,hk,hr⟩ := he
  obtain ⟨a,ha,h⟩ : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ i k = residue n s x k + (a : ZMod _) := by
    rcases hk with hk|hk
    · exact ⟨1,.inl rfl,by simpa using hk⟩
    · exact ⟨-1,.inr rfl,by simpa [sub_eq_add_neg] using hk⟩
  refine ⟨Function.update x k (x k + a),⟨k,?_,fun m hm => by simp [hm]⟩,?_⟩
  · rcases ha with ha|ha <;> simp [ha,sub_eq_add_neg]
  funext m
  by_cases hm : m = k
  · subst m; simp [h,residue]
  · simp [hm,hr m hm,residue]

include r in
theorem bond (i : ↥B) (z : Site) (hz : z ∈ B ∪ exteriorSites B) :
    interaction n adj (residue n s i.val) (residue n s z) = interaction n adj i.val z := by
  have h : adj (residue n s i.val) (residue n s z) ↔ adj i.val z := by
    refine ⟨fun he => ?_,edge⟩
    obtain ⟨y,hy,he⟩ := lift_edge he
    have hm : y ∈ B ∪ exteriorSites B := by
      by_cases h : y ∈ B
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (boundary i.property h hy)
    rwa [← residue_inj (r _ hm) (r _ hz) he]
  simp only [interaction,h]

def sites (r : Fits n s B) : ↥B ≃ In (inside n s B) :=
  Equiv.ofInjective (fun i : ↥B => residue n s i.val) (fun i j he =>
    Subtype.ext (residue_inj (r _ (Finset.mem_union_left _ i.property))
      (r _ (Finset.mem_union_left _ j.property)) he))

def layer (r : Fits n s B) : ↥(exteriorSites B) ↪ Out (inside n s B) where
  toFun j := ⟨residue n s j.val, by
    rintro ⟨i,hi⟩
    have he := residue_inj (r _ (Finset.mem_union_left _ i.property))
      (r _ (Finset.mem_union_right _ j.property)) hi
    exact (Finset.mem_sdiff.mp j.property).2 (he ▸ i.property)⟩
  inj' i j he := Subtype.ext (residue_inj (r _ (Finset.mem_union_right _ i.property))
    (r _ (Finset.mem_union_right _ j.property)) (congrArg Subtype.val he))

theorem incoming (p : Parameters) (y : Out (inside n s B) → ℝ) (i : ↥B) :
    source (inside n s B) (interaction n adj) (bulk p n _) y (sites r i) =
      field p n B (y ∘ layer r) i := by
  unfold source field bulk
  congr 1
  symm
  change _ = ∑ j, interaction n adj (residue n s i.val) j.val * y j
  refine Fintype.sum_of_injective _ (layer r).injective _ _ ?_ ?_
  · intro j hj
    have ha : ¬adj (residue n s i.val) j.val := by
      intro ha
      obtain ⟨z,hz,he⟩ := lift_edge ha
      have hn : z ∉ B := fun h => j.property ⟨⟨z,h⟩,he⟩
      exact hj ⟨⟨z,boundary i.property hn hz⟩,Subtype.ext he⟩
    exact mul_eq_zero.mpr (.inl (ite_eq_right ha))
  · intro j
    exact congrArg (· * y (layer r j)) (bond r i j.val (Finset.mem_union_right _ j.property)).symm

def chart (p : Parameters) (r : Fits n s B) :
    Chart p n B (interaction n adj) (bulk p n (Torus n s)) where
  A := inside n s B
  e := sites r
  layer := layer r
  edges i j := bond r i j.val (Finset.mem_union_left _ j.property)
  incoming := incoming r p

end Periodic

end Ordered.Surface
end
