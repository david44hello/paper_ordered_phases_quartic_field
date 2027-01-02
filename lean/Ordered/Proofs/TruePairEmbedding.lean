-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairObservation

/-! Orthonormal cell embeddings in the common real Hilbert space.
The physical test is represented by its finite-volume samples. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
open Ordered.TruePair.Block
namespace Projection
open scoped RealInnerProductSpace

variable {I V Ω : Type} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {w : I → ℝ} {e : I → V}

/-- For normalized indicator functions of the cells these are the
ordinary cell averages. -/
def project (w : I → ℝ) (e : I → V) : V →ₗ[ℝ] (I → ℝ) where
  toFun f i := ⟪e i,f⟫ / Real.sqrt (w i)
  map_add' x y := by funext i; rw [inner_add_right,add_div]; rfl
  map_smul' c x := by
    funext i
    rw [inner_smul_right]
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_div_assoc]

def embed (w : I → ℝ) (e : I → V) (f : I → ℝ) :=
  ∑ i, (Real.sqrt (w i) * f i) • e i

lemma contraction (hw : ∀ i, 0 < w i) (he : Orthonormal ℝ e) (f : V) :
    square w (project w e f) ≤ ‖f‖^2 := by
  refine le_trans (le_of_eq ?_) (he.sum_inner_products_le (s := Finset.univ) f)
  refine Finset.sum_congr rfl fun i _ => ?_
  change w i * (⟪e i,f⟫ / Real.sqrt (w i))^2 = _
  rw [div_pow,Real.sq_sqrt (hw i).le,mul_div_cancel₀ _ (hw i).ne',Real.norm_eq_abs,sq_abs]

lemma inverse (hw : ∀ i, 0 < w i) (he : Orthonormal ℝ e) (f : I → ℝ) :
    project w e (embed w e f) = f := by
  funext i
  change ⟪e i,embed w e f⟫ / Real.sqrt (w i) = _
  rw [embed,he.inner_right_sum _ (Finset.mem_univ i),mul_div_cancel_left₀ _
    (Real.sqrt_pos.mpr (hw i)).ne']

lemma smooth_embedded [CompleteSpace V] {g : Model I} {q : ℝ} {p : Heat g}
    (b : Block.Path g) (he : HeatEquation p) (hq : 1 ≤ q)
    (hE : Orthonormal ℝ e) (f : I → ℝ)
    (v : ℝ → V) {M : ℝ} (hc : ContinuousOn v (Ioi 0)) (hM : ∀ t, 0 < t → ‖v t‖ ≤ M)
    (hk : ∀ t, 0 < t → v t = Real.exp (-t) • embed g.w e (Block.act g (p.H t) f))
    (Φ : Ω → I → ℝ) (W : ℝ → Ω → I → ℝ) (ω : Ω) :
    let k := ∫ t in Ioi (0:ℝ), Real.exp (-(q*t)) • v t
    smear g.w f (b.X Φ W q ω) =
      g.linearField (project g.w e) Φ (q • k) ω + g.linearField (project g.w e) (W q) k ω := by
  have ht (t) (h : 0 < t) : project g.w e (v t) =
      Real.exp (-t) • Block.act g (p.H t) (project g.w e (embed g.w e f)) := by
    rw [hk t h,map_smul,inverse g.volume hE,inverse g.volume hE]
  simpa only [inverse g.volume hE] using
    smooth b he hq (project g.w e) (contraction g.volume hE) (embed g.w e f)
      v hc hM ht Φ W ω

variable {p : Parameters} {n : ℕ} {D : Finset Site} {J : Kernel I}
  {ref : Scale.Graph I} (a : Cubic p n D J ref)

def node (i : ↥D) := a.grid.node i.val

lemma injective : Function.Injective (node a) :=
  fun _ _ h => a.grid.sites.injective (Subtype.ext h)

/-- A test supported on the physical annulus is zero on the rest of the
graph. The window is deliberately larger than its support. -/
def sample (c : E) (f : Test) : I → ℝ :=
  Function.extend (node a) (fun i => f (point n i.val + Ordered.coord c)) (fun _ => 0)

lemma read (c : E) (f : Test) (x : I → ℝ) :
    Ordered.act (LinearIsometryEquiv.refl ℝ E) c (a.graph.smears.lift x) f =
      smear ref.w (sample a c f) x := by
  rw [a.volume_eval]
  refine Fintype.sum_of_injective (node a) (injective a) _ _ ?_ ?_
  · intro i hi
    change ref.w i * sample a c f i * x i = 0
    simp only [sample,Function.extend_apply' _ _ _ hi,mul_zero,zero_mul]
  · intro i
    rw [sample,(injective a).extend_apply]
    rfl

lemma read_embedded (c : E) (f : Test) (hE : Orthonormal ℝ e)
    (hw : ∀ i, 0 < ref.w i) (x : I → ℝ) :
    Ordered.act (LinearIsometryEquiv.refl ℝ E) c (a.graph.smears.lift x) f =
      smear ref.w (project ref.w e (embed ref.w e (sample a c f))) x := by
  rw [inverse hw hE,read]

end Projection
end Ordered.TruePair
end
