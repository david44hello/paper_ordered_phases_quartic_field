-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesContinuous
public import Ordered.Proofs.RingModesBridge

/-!
# Assembly of the continuum site fields
Independent scalar
oscillators give the full covariance, action and cutoff coupling data
for the two-period limit.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Finset Thermal MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace Oscillators

variable {n : ℕ} {R b s : ℝ} {P : Model n R b} (Z : Oscillators P (s*b))

def mode (k : Channel n) (z : Z.Ω) (t : Labels n b) :=
  P.coeff k t * Z.X k z (s * P.data.time t)

def field (l : ℕ) (z : Z.Ω) (t : Labels n b) :=
  ∑ k ∈ support n l, Z.mode k z t

theorem time_meas (P : Model n R b) (s : ℝ) :
    Measurable (fun t : Labels n b => s * P.data.time t) :=
  measurable_const.mul (measurable_subtypeVal.comp measurable_snd.fst)

theorem mode_joint (k : Channel n) : Measurable (Function.uncurry (Z.mode k)) :=
  ((P.measurable_coeff k).comp measurable_snd).mul
    ((Z.joint k).comp (measurable_fst.prodMk ((time_meas P s).comp measurable_snd)))

theorem curried {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (f : U → V → ℝ) (hf : Measurable (Function.uncurry f)) : Measurable f := by
  apply Measurable.of_eval
  intro t
  have h : Measurable (fun z : U => (z,t)) := measurable_id.prodMk measurable_const
  exact hf.comp h

theorem mode_meas (k : Channel n) : Measurable (Z.mode k) :=
  curried _ (Z.mode_joint k)

theorem field_meas (l : ℕ) : Measurable (Function.uncurry (Z.field l)) :=
  Finset.measurable_fun_sum _ fun k _ => Z.mode_joint k

theorem mode_independent : iIndepFun Z.mode Z.μ := by
  let f := fun (k : Channel n) (u : ℝ → ℝ) (t : Labels n b) => P.coeff k t * u (s * P.data.time t)
  have hm : ∀ k, Measurable (f k) := fun _ =>
    Measurable.of_eval fun _ => by unfold f; fun_prop
  exact Z.independent.comp f hm

def covariance (l : ℕ) (x y : Labels n b) :=
  P.M.contCov (s*b) l (s*P.data.time x - s*P.data.time y)
    (P.data.angle x - P.data.angle y) (P.data.x x.1) (P.data.x y.1)

theorem projections (hs : 0 < s) (l r : ℕ) (x : Fin r → Labels n b) (u : Fin r → ℝ) :
    ∃ v : ℝ≥0, (v:ℝ) = ∑ i, ∑ j, u i * u j * covariance (P := P) (s := s) l (x i) (x j) ∧
      HasLaw (fun z => ∑ i, u i * Z.field l z (x i)) (gaussianReal 0 v) Z.μ := by
  let Y := fun k z => ∑ i, u i * Z.mode k z (x i)
  let T := fun i => s * P.data.time (x i)
  let q := fun k => ∑ i, ∑ j, (u i * P.coeff k (x i)) * (u j * P.coeff k (x j)) *
    P.scalar (s*b) k (T i) (T j)
  let h := fun (a : Labels n b → ℝ) => ∑ i, u i * a (x i)
  have mh : Measurable h := by unfold h; fun_prop
  have hY : iIndepFun Y Z.μ := Z.mode_independent.comp (fun _ => h) (fun _ => mh)
  have hm (k) : Measurable (Y k) := mh.comp (Z.mode_meas k)
  have ht (i) : T i ∈ Set.Icc 0 (s*b) := by
    obtain ⟨h1,h2⟩ := P.time_range (x i)
    exact ⟨mul_nonneg hs.le h1, mul_le_mul_of_nonneg_left h2.le hs.le⟩
  have hl (k) : ∃ v : ℝ≥0, (v:ℝ) = q k ∧ HasLaw (Y k) (gaussianReal 0 v) Z.μ := by
    simpa only [Y,q,mode,T,mul_assoc] using Z.law k r T ht (fun i => u i * P.coeff k (x i))
  obtain ⟨v,hv,hL⟩ := sum_normals (support n l) Y q hY hl hm
  refine ⟨v,?_,?_⟩
  · rw [hv]
    simp only [covariance, ← P.cont_cov, q, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold T; ring
  · have he : (fun z => ∑ i, u i * Z.field l z (x i)) = (fun z => ∑ k ∈ support n l, Y k z) := by
      funext z
      simp only [field,mul_sum,Y]
      rw [sum_comm]
    rw [he]
    exact hL

def polynomial (l : ℕ) (z : Z.Ω) (t : Labels n b) :=
  site (s * P.data.vol * P.L t.1) (P.M.contVariance l (probe R t.1))
    (P.M.contJ (probe R) (weight R) P.L t.1) (s * P.data.vol * P.d t.1) (Z.field l z t)

theorem polynomial_meas (l : ℕ) : Measurable (Function.uncurry (Z.polynomial l)) := by
  have hl : Measurable (fun p : Z.Ω × Labels n b => s * P.data.vol * P.L p.2.1) :=
    (measurable_of_countable (fun i => s * P.data.vol * P.L i)).comp measurable_snd.fst
  have hv : Measurable (fun p : Z.Ω × Labels n b => P.M.contVariance l (probe R p.2.1)) :=
    (measurable_of_countable (fun i => P.M.contVariance l (probe R i))).comp measurable_snd.fst
  have hj : Measurable (fun p : Z.Ω × Labels n b =>
      P.M.contJ (probe R) (weight R) P.L p.2.1) :=
    (measurable_of_countable (P.M.contJ (probe R) (weight R) P.L)).comp measurable_snd.fst
  have hd : Measurable (fun p : Z.Ω × Labels n b => s * P.data.vol * P.d p.2.1) :=
    (measurable_of_countable (fun i => s * P.data.vol * P.d i)).comp measurable_snd.fst
  have hf : Measurable (fun p : Z.Ω × Labels n b => Z.field l p.1 p.2) := Z.field_meas l
  unfold Function.uncurry polynomial site quadratic wick₄ wick₂
  fun_prop

def cut (l : ℕ) (z : Z.Ω) := ∫ t, Z.polynomial l z t ∂P.labels

theorem cut_meas (l : ℕ) : StronglyMeasurable (Z.cut l) :=
  (Z.polynomial_meas l).stronglyMeasurable.integral_prod_right

def interaction : Interaction where
  Ω := Z.Ω
  μ := Z.μ
  V z := limUnder atTop (fun l => Z.cut l z)
  cut := Z.cut
  measurable := (StronglyMeasurable.limUnder (l := atTop) Z.cut_meas).measurable
  cut_measurable l := (Z.cut_meas l).measurable

def sites (hs : 0 < s) (l : ℕ) : GaussianSites (Labels n b) Z.interaction where
  φ := Z.field l
  L t := s * P.data.vol * P.L t.1
  v t := P.M.contVariance l (probe R t.1)
  J t := P.M.contJ (probe R) (weight R) P.L t.1
  d t := s * P.data.vol * P.d t.1
  K := covariance (P := P) (s := s) l
  field_meas := Z.field_meas l
  site_meas := Z.polynomial_meas l
  projections := Z.projections hs l

def blocks (hs : 0 < s) : GaussianSites.Blocks (Channel n) (Z.sites hs) where
  modes := Z.mode
  support := support n
  mono := support_mono n
  meas := Z.mode_meas
  independent := Z.mode_independent
  sum _ _ := ae_of_all _ fun _ => rfl

/-- The convergence of the cutoff values a.e. follows from the existing
finite tail theorem when the hypercontractive inputs are applied. -/
def circle (hs : 0 < s) : CircleData (P.scaled s hs) P.M P.labels (s*b) where
  Y := Z.interaction
  sites := Z.sites hs
  data _ := ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  action _ := ae_of_all _ fun _ => rfl
  increments _ _ _ h := (Z.blocks hs).increment h
  value := ae_of_all _ fun _ => rfl

end Oscillators

end Ordered.RingModes
