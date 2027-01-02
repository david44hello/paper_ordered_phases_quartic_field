-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsCost
public import Ordered.Proofs.ScaleHeat

/-!
# Localized dyadic estimates for the collar diagrams

Sections 20, 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

open Ordered.Scale

namespace Grid

variable {ι : Type} [Fintype ι] {G : Grid ι} {A d : ℝ} {k : ι → ℝ}

/-- The heat window r²/4 < t ≤ r² (the first extends to infinity).
The row bounds are local and do not involve the volume. -/
structure Windows (G : Grid ι) (d : ℝ) where
  H : ℕ → ι → ι → ℝ
  coef : 0 ≤ d
  positive : ∀ n i j, 0 ≤ H n i j
  sym : ∀ n i j, H n j i = H n i j
  sum : ∀ i j, HasSum (fun n => H n i j) (G.C i j)
  sup : ∀ n i j, H n i j ≤ d / radius n
  row : ∀ n i, single G.w (H n i) ≤ d * radius n^2

namespace Windows

variable (P : Windows G d)

def power (p n : ℕ) (i j : ι) := powerSlice p (fun m => P.H m i j) n

theorem power_sum (p : ℕ) (hp : 0 < p) (i j : ι) :
    HasSum (fun n => P.power p n i j) (G.C i j ^ p) :=
  powerSlice_sum (fun n => P.positive n i j) (P.sum i j) hp

theorem power_nonneg (p n : ℕ) (i j : ι) : 0 ≤ P.power p n i j :=
  powerSlice_nonneg (fun m => P.positive m i j) p n

theorem power_bound (p n : ℕ) (i j : ι) :
    P.power p n i j ≤ p * (2 * d / radius n) ^ (p-1) * P.H n i j :=
  powerSlice_le P.coef (fun m => P.positive m i j) (fun m => P.sup m i j) p n

theorem scaled_pair {p n : ℕ} {f : ι → ι → ℝ} (hf : ∀ i j, 0 ≤ f i j) :
    pair G.w (fun i j => f i j * P.power p n i j) ≤
      p * (2*d/radius n)^(p-1) * pair G.w (fun i j => f i j * P.H n i j) := by
  rw [← Scale.pair_mul]
  refine pair_mono G.weight fun i j => ?_
  rw [mul_left_comm _ (f i j)]
  exact mul_le_mul_of_nonneg_left (P.power_bound p n i j) (hf i j)

private theorem radius_sum : HasSum radius 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
  · rfl
  · norm_num

/-- A Dirichlet estimate for one heat window. -/
def Energy (k : ι → ℝ) (A : ℝ) : Prop :=
  ∀ n, pair G.w (fun i j => (k i-k j)^2 * P.H n i j) ≤ d*A*radius n^4

theorem fourth_cost (he : P.Energy k A) : |G.fourth k| ≤ (64*d^4)*A := by
  have hd := P.coef
  have hn : 0 ≤ G.fourth k := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (G.weight i) (G.weight j)) (mul_nonneg (sq_nonneg _)
      (Even.pow_nonneg (by decide : Even 4) _))
  rw [abs_of_nonneg hn]
  have hs : HasSum (fun n => pair G.w (fun i j => (k i-k j)^2 * P.power 4 n i j))
      (G.fourth k) := hasSum_pair fun i j => (P.power_sum 4 (by decide) i j).mul_left _
  refine le_trans (hasSum_le ?_ hs (radius_sum.mul_left (32*d^4*A))) (by ring_nf; exact le_rfl)
  intro n
  have hr := radius_pos n
  refine (P.scaled_pair (p := 4) (n := n) (f := fun i j => (k i-k j)^2)
    (fun i j => sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (he n) (by positivity :
    0 ≤ (4 : ℕ) * (2*d/radius n)^(4-1 : ℕ))).trans_eq ?_
  norm_num
  field_simp
  ring

theorem cube_cost {f : ι → ι → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    (he : ∀ n, pair G.w (fun i j => f i j * P.H n i j) ≤ d*A*radius n^3) :
    pair G.w (fun i j => f i j * |G.C i j^3|) ≤ (24*d^3)*A := by
  have hd := P.coef
  have hc (i j) : 0 ≤ G.C i j :=
    (P.positive 0 i j).trans (le_hasSum (P.sum i j) 0 (fun n _ => P.positive n i j))
  simp only [abs_of_nonneg (pow_nonneg (hc _ _) 3)]
  have hs : HasSum (fun n => pair G.w (fun i j => f i j * P.power 3 n i j))
      (pair G.w (fun i j => f i j * G.C i j^3)) :=
    hasSum_pair fun i j => (P.power_sum 3 (by decide) i j).mul_left _
  refine le_trans (hasSum_le ?_ hs (radius_sum.mul_left (12*d^3*A))) (by ring_nf; exact le_rfl)
  intro n
  have hr := radius_pos n
  refine (P.scaled_pair (p := 3) (n := n) hf).trans ?_
  refine (mul_le_mul_of_nonneg_left (he n) (by positivity :
    0 ≤ (3 : ℕ) * (2*d/radius n)^(3-1 : ℕ))).trans_eq ?_
  norm_num
  field_simp
  ring

theorem variation_cost
    (he : ∀ n, pair G.w (fun i j => |k i-k j| * P.H n i j) ≤ d*A*radius n^3) :
    G.variation k ≤ (24*d^3)*A :=
  P.cube_cost (f := fun i j => |k i-k j|) (fun _ _ => abs_nonneg _) he

/-- Collapse the two copies of the covariance row into a squared ℓ²
distance before applying the cube bound. -/
def distance (G : Grid ι) (j l : ι) :=
  single G.w fun i => (G.C i j-G.C i l)^2

theorem increment_cost
    (he : ∀ n, pair G.w (fun i j => |k i| * distance G i j * P.H n i j) ≤ d*A*radius n^3) :
    G.increment k ≤ (24*d^3)*A := by
  have hd (i j) : 0 ≤ distance G i j :=
    Finset.sum_nonneg fun l _ => mul_nonneg (G.weight l) (sq_nonneg _)
  refine le_trans (le_of_eq ?_) (P.cube_cost (f := fun i j => |k i| * distance G i j)
    (fun i j => mul_nonneg (abs_nonneg _) (hd i j)) he)
  unfold increment
  rw [← triple_cycle,← triple_cycle]
  unfold triple pair distance single
  simp only [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => by ring

end Windows
end Grid
namespace Grid.Windows

variable {ι : Type} [Fintype ι] {G : Grid ι} {A d : ℝ} {k : ι → ℝ} (P : Windows G d)

include P in
theorem square_cost (i : ι) : G.squareRow i ≤ 8*d^2 := by
  have hd := P.coef
  have hs : HasSum (fun n => single G.w (P.power 2 n i)) (G.squareRow i) :=
    hasSum_sum fun j _ => (P.power_sum 2 (by decide) i j).mul_left _
  refine le_trans (hasSum_le ?_ hs (radius_sum.mul_left (4*d^2))) (by linarith)
  intro n
  have hr := radius_pos n
  calc
    _ ≤ 4*d/radius n * single G.w (P.H n i) := by
      unfold single
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm _ (G.w j)]
      apply mul_le_mul_of_nonneg_left _ (G.weight j)
      refine (P.power_bound 2 n i j).trans_eq ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (P.row n i) (by positivity :
        0 ≤ 4*d/radius n)).trans_eq ?_
      field_simp

def triangleTerm (k : ι → ℝ) (n m r : ℕ) :=
  triple G.w fun i j l => (G.graph k (fun _ => 0)).lambdaChange i j l *
    (P.power 2 n i j * P.power 2 m j l * P.power 2 r l i)

theorem triangle_sum :
    HasSum (fun a : ℕ × ℕ × ℕ => P.triangleTerm k a.1 a.2.1 a.2.2) (G.triangleError k) := by
  apply hasSum_triple
  intro i j l
  exact (Graph.SquareSlices.sum_product (X := P.power 2) (P.power_sum 2 (by decide))
    (P.power_nonneg 2) i j l).mul_left _

theorem cycle (k : ι → ℝ) (n m r : ℕ) :
    P.triangleTerm k n m r = P.triangleTerm k m r n := by
  unfold triangleTerm
  conv_rhs => rw [← triple_cycle]
  apply triple_congr
  intro i j l
  simp only [Graph.lambdaChange]
  ring

def branch (k : ι → ℝ) (n : ℕ) (i j : ι) := (k i-k j)^2 * P.H n i j

def factor (d r s t : ℝ) := 2*d * (4*d/r) * (4*d/s) * (4*d^2/t^2)

theorem tree (hk : ∀ i, |k i| ≤ d) (n m r : ℕ) (i j l : ι) :
    |(G.graph k (fun _ => 0)).lambdaChange i j l *
      (P.power 2 n i j * P.power 2 m j l * P.power 2 r l i)| ≤
      factor d (radius n) (radius m) (radius r) *
      (P.branch k n i j * P.H m j l + P.H n i j * P.branch k m j l) := by
  have hd := P.coef
  have hl : |(G.graph k (fun _ => 0)).lambdaChange i j l| ≤
      2*d*((k i-k j)^2 + (k j-k l)^2) := by
    have hsum : |k i+k j+k l| ≤ 3*d := by
      linarith [abs_add_le (k i+k j) (k l), abs_add_le (k i) (k j), hk i, hk j, hk l]
    have hs : (k i-k j)^2+(k j-k l)^2+(k l-k i)^2 ≤ 4*((k i-k j)^2+(k j-k l)^2) := by
      linarith [sq_nonneg (k i-2*k j+k l), sq_nonneg (k i-k j), sq_nonneg (k j-k l)]
    simp only [graph,Graph.lambdaChange]
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<6),
      abs_of_nonneg (by positivity : 0 ≤ (k i-k j)^2+(k j-k l)^2+(k l-k i)^2)]
    refine (mul_le_mul (div_le_div_of_nonneg_right hsum (by norm_num : (0:ℝ) ≤ 6))
      hs (by positivity) (by positivity)).trans_eq ?_
    ring
  have hs (u : ℕ) (v w : ι) : P.power 2 u v w ≤ 4*d/radius u * P.H u v w := by
    refine (P.power_bound 2 u v w).trans_eq ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hr := radius_pos r
  have ht : P.power 2 r l i ≤ 4*d^2/radius r^2 := by
    refine (hs r l i).trans ((mul_le_mul_of_nonneg_left (P.sup r l i) (by positivity)).trans_eq ?_)
    ring
  have hp := P.power_nonneg 2
  rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (hp n i j) (hp m j l)) (hp r l i))]
  have ht' := mul_le_mul (hs n i j) (hs m j l) (hp m j l) ((hp n i j).trans (hs n i j))
  refine (mul_le_mul hl (mul_le_mul ht' ht (hp r l i)
    ((mul_nonneg (hp n i j) (hp m j l)).trans ht'))
    (mul_nonneg (mul_nonneg (hp n i j) (hp m j l)) (hp r l i)) (by positivity)).trans_eq ?_
  unfold branch factor
  ring

private theorem scale_factor {r s t : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ d)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hr' : r ≤ t) (hs' : s ≤ t) (ht' : t ≤ 1) :
    factor d r s t * (d*A*r^4 * (d*s^2) + d*A*s^4 * (d*r^2)) ≤
    (256*d^7*A) * (r*s/t) := by
  have h : r^2 + s^2 ≤ 2*t := by nlinarith
  unfold factor
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ d^7 * A)]

theorem largest (ha : 0 ≤ A) (hk : ∀ i, |k i| ≤ d) (he : P.Energy k A) (n m r : ℕ)
    (hn : radius n ≤ radius r) (hm : radius m ≤ radius r) :
    |P.triangleTerm k n m r| ≤ 256*d^7*A * (geom n * (geom m * geom r)) := by
  have hd := P.coef
  have hr := radius_pos n
  have hs := radius_pos m
  have ht := radius_pos r
  have hf : 0 ≤ factor d (radius n) (radius m) (radius r) := by unfold factor; positivity
  refine (triple_abs_le G.weight (P.tree hk n m r)).trans ?_
  rw [triple_mul,triple_add]
  refine le_trans ?_ ((scale_factor ha hd hr hs ht hn hm (radius_le_one r)).trans
    (mul_le_mul_of_nonneg_left (tree_scales n m r hn hm) (by positivity)))
  have hb (u i j) : 0 ≤ P.branch k u i j := mul_nonneg (sq_nonneg _) (P.positive _ _ _)
  have hcol (j) : single G.w (fun i => P.H n i j) ≤ d * radius n^2 := by
    simpa only [P.sym n j] using P.row n j
  apply mul_le_mul_of_nonneg_left _ hf
  exact add_le_add ((tree_row_bound G.weight (hb n) (P.row m)).trans
    (mul_le_mul_of_nonneg_right (he n) (by positivity)))
    ((tree_col_bound G.weight hcol (hb m)).trans
    (mul_le_mul_of_nonneg_right (he m) (by positivity)))

private theorem sum_abs_bound {α : Type} {f g : α → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (h : ∀ i, |f i| ≤ g i) : |a| ≤ b :=
  abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (h i)).1) hg.neg hf,
    hasSum_le (fun i => (abs_le.mp (h i)).2) hf hg⟩

theorem triangle_cost (ha : 0 ≤ A) (hk : ∀ i, |k i| ≤ d) (he : P.Energy k A) :
    |G.triangleError k| ≤ 32000*d^7*A := by
  have h (n m r : ℕ) :
      |P.triangleTerm k n m r| ≤ 256*d^7*A*(geom n*(geom m*geom r)) := by
    rcases le_total (radius n) (radius m) with hn | hm
    · rcases le_total (radius m) (radius r) with hm | hr
      · exact P.largest ha hk he n m r (hn.trans hm) hm
      · rw [P.cycle,P.cycle k m]
        exact (P.largest ha hk he r n m hr hn).trans_eq (by ring)
    · rcases le_total (radius n) (radius r) with hn | hr
      · exact P.largest ha hk he n m r hn (hm.trans hn)
      · rw [P.cycle]
        exact (P.largest ha hk he m r n hm hr).trans_eq (by ring)
  have hg : HasSum geom 5 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num) using 1
    · rfl
    · norm_num
  have hg₂ := hg.mul hg (geom_sum.mul_of_nonneg geom_sum (fun n => (geom_pos n).le)
    (fun n => (geom_pos n).le))
  have hb := (hg.mul hg₂ geom_triple_sum).mul_left (256*d^7*A)
  refine (sum_abs_bound (P.triangle_sum (k := k)) hb
    (fun a => h a.1 a.2.1 a.2.2)).trans_eq ?_
  ring

end Grid.Windows

namespace Grid.Windows

variable {ι : Type} [Fintype ι] {G : Grid ι} {A d : ℝ} {k l b e : ι → ℝ} {K : Rows ι}
    (P : Windows G d)

/-- The pointwise time-walk first moment controls the local correction
uniformly, independently of the strip volume. -/
theorem correction_bound (i : ι) (hk : |k i| ≤ d)
    (hm : ∀ n, single G.w (fun j => |k i - k j| * P.H n i j) ≤ d * radius n ^ 3) :
    |G.correction k i| ≤ 48*d*(24*d^3) := by
  have hd := P.coef
  have hc (j) : 0 ≤ G.C i j :=
    (P.positive 0 i j).trans (le_hasSum (P.sum i j) 0 (fun n _ => P.positive n i j))
  rw [Grid.correction_eq,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<48)]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) ?_ (abs_nonneg _)
    (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg (G.weight _),abs_of_nonneg (pow_nonneg (hc _) 3)]
  have hs : HasSum (fun n => single G.w (fun j => |k i - k j| * P.power 3 n i j))
      (∑ j, G.w j * (|k i-k j| * G.C i j^3)) :=
    hasSum_sum fun j _ => ((P.power_sum 3 (by decide) i j).mul_left _).mul_left _
  refine le_trans (hasSum_le ?_ hs (radius_sum.mul_left (12*d^3))) (by linarith)
  intro n
  have hr := radius_pos n
  refine le_trans (b := 3*(2*d/radius n)^2 *
      single G.w (fun j => |k i-k j| * P.H n i j)) ?_ ?_
  · unfold single
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp only
    rw [mul_left_comm (3*(2*d/radius n)^2) (G.w j),
      mul_left_comm (3*(2*d/radius n)^2) |k i-k j|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by simpa only [Nat.cast_ofNat,Nat.reduceSub] using P.power_bound 3 n i j)
        (abs_nonneg _)) (G.weight j)
  · refine (mul_le_mul_of_nonneg_left (hm n) (by positivity :
      0 ≤ 3*(2*d/radius n)^2)).trans_eq ?_
    field_simp
    ring

theorem adjusted_bound (i : ι) (hk : |k i| ≤ d) (hb : |b i| ≤ d)
    (hδ : |G.delta K i| ≤ d) (hj : |K.j i - G.rows.j i| ≤ d) :
    |G.adjusted K k b i| ≤ d + 6*d^2 + 48*d^3 := by
  have hd := (abs_nonneg _).trans hk
  unfold adjusted
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6),
    abs_of_pos (by norm_num : (0:ℝ)<48)]
  linarith only [hb,mul_le_mul hk hδ (abs_nonneg _) hd,
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hk 2) hj (abs_nonneg _) (sq_nonneg _)]

/-- Area-localized scalar estimates on the heat windows. These correspond
to a Dirichlet estimate, integrated translation, time-walk first moment,
covariance row increments and the line image estimates, respectively.
No estimates on fourth, cubic or triangle singular sums are assumed. -/
structure Inputs (K : Rows ι) (k b l e : ι → ℝ) (A : ℝ) : Prop where
  one : 1 ≤ d
  area : 0 ≤ A
  test : ∀ i, |k i| ≤ d
  base : ∀ i, |l i| ≤ d
  btest : ∀ i, |b i| ≤ d
  bbase : ∀ i, |e i| ≤ d
  energy₁ : P.Energy k A
  energy₂ : P.Energy l A
  translation₁ : ∀ n, pair G.w (fun i j => |k i-k j| * P.H n i j) ≤ d*A*radius n^3
  translation₂ : ∀ n, pair G.w (fun i j => |l i-l j| * P.H n i j) ≤ d*A*radius n^3
  first : ∀ i n, single G.w (fun j => |l i-l j| * P.H n i j) ≤ d * radius n^3
  increments : ∀ n, pair G.w (fun i j => |(k-l) i| * distance G i j * P.H n i j) ≤ d*A*radius n^3
  diagonal : ∀ i, |G.delta K i| ≤ d
  cube : ∀ i, |K.j i - G.rows.j i| ≤ d
  strips : ∃ ρ : ι → ℝ, (∀ i, 0 ≤ ρ i) ∧ (∀ i, ρ i < 1 → k i = l i ∧ b i = e i) ∧
    single G.w ρ ≤ d*A ∧ single G.w (fun i => ρ i * G.images K i) ≤ d*A

/-- Construct all free-kernel hypotheses of Grid.collar. The enlargement
of d comes solely from summing the scales and estimating polynomials. -/
theorem heat (I : P.Inputs K k b l e A) {c : ℝ} (hc : 32000*d^7 ≤ c) :
    G.Heat K k b l e A c := by
  have hd := I.one
  have hd₁ : d ≤ d^7 := le_self_pow₀ hd (by decide)
  have hd₂ : d^2 ≤ d^7 := pow_le_pow_right₀ hd (by decide)
  have hd₃ : d^3 ≤ d^7 := pow_le_pow_right₀ hd (by decide)
  have hd₄ : d^4 ≤ d^7 := pow_le_pow_right₀ hd (by decide)
  have hdc : d ≤ c := by linarith
  have hdc' := mul_le_mul_of_nonneg_right hdc I.area
  have ht := mul_le_mul_of_nonneg_right hc I.area
  have hf := mul_le_mul_of_nonneg_right (show 64*d^4 ≤ c by linarith) I.area
  have hx := mul_le_mul_of_nonneg_right (show 24*d^3 ≤ c by linarith) I.area
  have adj₁ (i) := adjusted_bound i (I.test i) (I.btest i) (I.diagonal i) (I.cube i)
  have adj₂ (i) := adjusted_bound i (I.base i) (I.bbase i) (I.diagonal i) (I.cube i)
  obtain ⟨ρ,hρ,hstrip,hm,hi⟩ := I.strips
  refine ⟨I.area,P.coef.trans hdc, fun i => (I.test i).trans hdc,
    fun i => (I.base i).trans hdc,fun i => (I.btest i).trans hdc,fun i => (I.bbase i).trans hdc,
    ?_,fun i => (P.square_cost i).trans (by linarith),
    ⟨ρ,hρ,hstrip,hm.trans hdc',hi.trans hdc'⟩,
    fun i => (adj₁ i).trans (by linarith), fun i => (adj₂ i).trans (by linarith),
    (P.variation_cost I.translation₁).trans hx, (P.variation_cost I.translation₂).trans hx,
    (P.fourth_cost I.energy₁).trans hf,(P.fourth_cost I.energy₂).trans hf,
    (P.triangle_cost I.area I.test I.energy₁).trans ht,
    (P.triangle_cost I.area I.base I.energy₂).trans ht,(P.increment_cost I.increments).trans hx⟩
  intro i
  unfold residual
  refine (abs_add_le _ _).trans ?_
  linarith [adj₂ i,P.correction_bound i (I.base i) (I.first i)]

end Grid.Windows

end Ordered.Collars
