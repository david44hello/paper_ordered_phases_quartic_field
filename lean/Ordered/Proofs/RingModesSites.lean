-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesSampling
public import Ordered.Proofs.RingModesCovariance

/-!
# Finite Gaussian sites on the normalized volume labels
The actual finite
Wick action, kernel and line counterterms at every angular cutoff.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Finset Thermal MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Model

variable {n N : ℕ} {R b : ℝ} (P : Model n R b) (g : Grid b R) [NeZero N]

def location (g : Grid b R) (N : ℕ) [NeZero N] (c : Cell n g.m N) : Point g n N :=
  (ZMod.finEquiv N c.1,c.2)

include P in
theorem measurable_samples {Y : Type} [MeasurableSpace Y] (f : Cell n g.m N → Y → ℝ)
    (hf : ∀ c, Measurable (f c)) :
    Measurable (fun p : Y × Labels n b => f (label g N p.2) p.1) := by
  let S : Cell n g.m N → Set (Y × Labels n b) := fun c => Prod.snd ⁻¹' cellSet g c
  have he : (fun p : Y × Labels n b => f (label g N p.2) p.1) =
      fun p => ∑ c, (S c).indicator (fun z => f c z.1) p := by
    funext p
    rw [sum_eq_single_of_mem (label g N p.2) (mem_univ _)]
    · rw [Set.indicator_of_mem (show p ∈ S (label g N p.2) from rfl)]
    · intro c _ hc
      exact Set.indicator_of_notMem (show p ∉ S c from Ne.symm hc) _
  rw [he]
  exact Finset.measurable_fun_sum _ fun c _ =>
    ((hf c).comp measurable_fst).indicator ((P.cellSet_meas g c).preimage measurable_snd)

def localValue (N : ℕ) [NeZero N] (l : ℕ) (c : Cell n g.m N) (x : Field g n N) :=
  site ((P.S g).L c.2) ((P.cutSlice g l).v c.2) ((P.S g).J c.2) ((P.S g).d c.2)
    (P.truncated g l (location g N c) x)

theorem local_meas (l : ℕ) (c : Cell n g.m N) :
    Measurable (P.localValue g N l c) := by
  have hm := P.continuous_truncated g l (location g N c)
  unfold localValue site wick₄ wick₂
  fun_prop

theorem scale_site (a L v J d x : ℝ) :
    site (a*L) v J (a*d) x = a * site L v J d x := by
  unfold site quadratic
  ring

def sites (N : ℕ) [NeZero N] (s : ℝ) (l : ℕ) :
    GaussianSites (Labels n b) (P.interaction g N) where
  φ x t := P.truncated g l (location g N (label g N t)) x
  L t := s * P.data.vol * P.L t.1
  v t := P.M.gridVariance g l (probe R t.1)
  J t := P.M.gridJ g (probe R) (weight R) P.L t.1
  d t := s * P.data.vol * P.d t.1
  K t u := P.cov g l (location g N (label g N t)) (location g N (label g N u))
  field_meas := P.measurable_samples g (fun c => P.truncated g l (location g N c))
    (fun c => (P.continuous_truncated g l _).measurable)
  site_meas := by
    simp only [scale_site]
    exact measurable_const.mul (P.measurable_samples g (P.localValue g N l) (P.local_meas g l))
  projections _ y a := P.projections g l (fun i => location g N (label g N (y i))) a

theorem onGrid {s : ℝ} (hs : 0 < s) (he : N*g.e = s*b) (hN : 2 ≤ N) (l : ℕ) :
    (P.scaled s hs).OnGrid P.M g (s*b) l (P.sites g N s l) where
  L _ := rfl
  d _ := rfl
  v _ := rfl
  J _ := rfl
  K x y := by
    have ht (z : Labels n b) :
        Cube.cell g.e ((P.scaled s hs).time z) =
          (location g N (label g N z)).1.val * g.e := by
      change Cube.cell g.e (s*z.2.1.val) = (ZMod.finEquiv N (label g N z).1).val * g.e
      rw [fin_val]
      exact Sample.time_cell (NeZero.pos N) hs g.he he z.2.1
    have ha (z : Labels n b) :
        Cube.cell (2*π/g.m) ((P.scaled s hs).angle z) =
          (location g N (label g N z)).2.2.val * (2*π/g.m) := by
      have hm : (0:ℝ) < g.m := Nat.cast_pos.mpr g.hm
      have h := Sample.time_cell g.hm one_pos
        (by positivity : 0 < 2*π/g.m) (b := 2*π) (by field_simp) z.2.2
      rw [one_mul] at h
      exact h
    change P.cov g l (location g N (label g N x)) (location g N (label g N y)) = _
    rw [P.cov_grid g hN, ht,ht,ha,ha,he]
    rfl

theorem grid_action {s : ℝ} (hs : 0 < s) (he : N*g.e = s*b) (l : ℕ)
    (z : (P.interaction g N).Ω) :
    (P.sites g N s l).action P.labels z = (P.interaction g N).cut l z := by
  have hfun : (P.sites g N s l).action P.labels z =
      ∫ x, (P.scaled s hs).vol * P.localValue g N l (label g N x) z ∂P.labels := by
    apply integral_congr_ae
    filter_upwards with t
    exact scale_site _ _ _ _ _ _
  rw [hfun, P.quadrature g (fun c => (P.scaled s hs).vol * P.localValue g N l c z)]
  change _ = (P.cutSlice g l).wickAction g.e (P.cutField g l (N := N) z)
  rw [Fintype.sum_prod_type, Slice.wickAction]
  apply sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc, P.scaled_mass g hs he, mul_assoc]
  rfl

theorem first_grid (hN : 2 ≤ N) (he : N * g.e = b) (l : ℕ) :
    P.data.OnGrid P.M g b l (P.sites g N 1 l) := by
  simpa only [P.scaled_one, one_mul] using
    P.onGrid g one_pos (he.trans (one_mul b).symm) hN l

theorem second_grid (hN : 2 ≤ N) (he : N * g.e = 2*b) (l : ℕ) :
    P.data.double.OnGrid P.M g (2*b) l (P.sites g N 2 l) :=
  P.onGrid g two_pos he hN l

end Model

end Ordered.RingModes
