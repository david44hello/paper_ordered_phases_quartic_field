-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsModes
public import Ordered.Proofs.FreeIntervalsImage

/-! §22. Evaluating two rotated smears, including the equal-time
reflected pair. The modes on the two sides have opposite angular signs. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings LineOperator

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}
open scoped Real
variable {I D : Type} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
  [CompactSpace D] [Nonempty D] (σ : Measure D) [IsFiniteMeasure σ]

/-- A finite collection of real smears on a common compact angular set. -/
structure Chart (E I D : Type) [TopologicalSpace D] where
  θ : C(D,ℝ)
  inside : ∀ x, θ x ∈ Ioo 0 π
  ring : I → E
  f : I → C(D,ℂ)

namespace Chart
variable (A : Chart E I D)

def smears (P : Rings E) (t : I → ℝ) : Smears P I D where
  angle := A.θ
  inside := A.inside
  ring := A.ring
  time := t
  shift _ := 0
  compatible i j := ⟨fun _ => rfl,fun h => by
    rw [sub_zero,abs_zero]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) P.positive⟩
  f := A.f

def angular (b : Bool) (x : D) : ℝ := if b then -A.θ x else A.θ x

def mode (b : Bool) (i : I) (k : ℤ) :=
  ∫ x, A.f i x * wave k (-A.angular b x : ℝ) ∂σ

def offset (b c : Bool) (p : D × D) := A.angular b p.1 - A.angular c p.2
def amp (i j : I) (p : D × D) := conj (A.f i p.1) * A.f j p.2

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace D] [BorelSpace D] [CompactSpace D] [Nonempty D] in
theorem offset_cont (b c : Bool) : Continuous (A.offset b c) := by
  unfold offset angular
  split_ifs <;> fun_prop

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [BorelSpace D] [CompactSpace D] [Nonempty D] in
theorem fourier (b c : Bool) (i j : I) (k : ℤ) :
    (∫ p, A.amp i j p * wave k (A.offset b c p) ∂σ.prod σ) =
      conj (A.mode σ b i k) * A.mode σ c j k := by
  rw [mode,mode,← integral_conj,← integral_prod_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have he : wave k (A.offset b c p) =
      conj (wave k (-A.angular b p.1 : ℝ)) * wave k (-A.angular c p.2 : ℝ) := by
    simp only [offset,wave,← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,
      map_intCast,map_neg,Complex.conj_I,Complex.ofReal_sub,Complex.ofReal_neg]
    congr 1
    ring
  dsimp only
  rw [he,amp,map_mul]
  ring

variable {A} {i j : I} {u v : H μ} {b c : Bool}

omit [Nonempty D] in
theorem rotated (gu : Packet S u (A.ring i) (A.mode σ b i))
    (gv : Packet S v (A.ring j) (A.mode σ c j)) (F : Flow S ν)
    {t s : ℝ} (ht : t ≠ s) (r q : ℝ) :
    ⟪F.pull t (rotateOp S.J r u),F.pull s (rotateOp S.J q v)⟫_ℂ =
      ∫ p, A.amp i j p * series (P.coeff (A.ring i) (A.ring j) (t-s))
        (↑(A.offset b c p - (r-q) : ℝ)) ∂σ.prod σ := by
  rw [gu.rotated_inner gv]
  have hi : Integrable (A.amp i j) (σ.prod σ) :=
    Continuous.integrable_of_hasCompactSupport (by unfold amp; fun_prop) (.of_compactSpace _)
  have he := average_eq (P.coeff_decay (A.ring i) (A.ring j) (sub_ne_zero.mpr ht))
    hi (A.offset_cont b c).measurable
    (z := (q-r : ℝ)) (by rw [Complex.ofReal_im,abs_zero]
                         exact div_pos (abs_pos.mpr (sub_ne_zero.mpr ht)) P.positive)
  have ha : averaged (σ.prod σ) (A.amp i j) (A.offset b c)
      (P.coeff (A.ring i) (A.ring j) (t-s)) =
      fun k => conj (A.mode σ b i k) * A.mode σ c j k *
        P.coeff (A.ring i) (A.ring j) (t-s) k := by
    funext k
    rw [averaged,A.fourier σ]
  rw [ha] at he
  refine he.symm.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
  dsimp only
  rw [← Complex.ofReal_add,show A.offset b c p + (q-r) = A.offset b c p - (r-q) by ring]

omit [Nonempty D] in
theorem rotated_reflected (gu : Packet S u (A.ring i) (A.mode σ true i))
    (gv : Packet S v (A.ring j) (A.mode σ false j)) (F : Flow S ν)
    {t s : ℝ} (ht : t ≠ s) (r q : ℝ) :
    ⟪F.pull t (rotateOp S.J r u),F.pull s (rotateOp S.J q v)⟫_ℂ =
      ∫ p, A.amp i j p * series (P.coeff (A.ring i) (A.ring j) (t-s))
        (↑(A.θ p.1 + A.θ p.2 + (r-q) : ℝ)) ∂σ.prod σ := by
  rw [rotated σ gu gv F ht]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  dsimp only
  rw [show A.offset true false p - (r-q) = -(A.θ p.1 + A.θ p.2 + (r-q)) by
    simp [offset,angular]; ring,series_even]

/-- Obtain the image kernel at zero time separation as the limit from the
ordinary line, using only the known L² continuity of the unrotated path. -/
theorem equal_reflected (gu : Packet S u (A.ring i) (A.mode σ true i))
    (gv : Packet S v (A.ring j) (A.mode σ false j)) (F : Flow S ν)
    (t : I → ℝ) (ht : t i = t j) :
    ⟪u,v⟫_ℂ = (A.smears P t).covariance σ i j := by
  let d := A.smears P t
  have hl : Tendsto (fun a => ⟪F.pull a u,F.pull 0 v⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪u,v⟫_ℂ) := by
    simpa using (((F.continuous_pull u).inner (𝕜 := ℂ)
      (continuous_const : Continuous (fun _ : ℝ => F.pull 0 v))).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have hlim := average_limit σ d i j
  have he : (fun a => ⟪F.pull a u,F.pull 0 v⟫_ℂ) =ᶠ[𝓝[>] 0] fun a =>
      ∫ p, d.amp i j p * series (P.coeff (d.ring i) (d.ring j) a) (d.longitude p)
        ∂σ.prod σ := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have h := rotated_reflected σ gu gv F (ne_of_gt (show 0 < a from ha)) 0 0
    simpa only [rotate_zero,sub_zero,add_zero] using! h
  refine (tendsto_nhds_unique (hl.congr' he) hlim).trans ?_
  change _ = ∫ p, d.integrand i j p ∂σ.prod σ
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp only [d,Smears.integrand,Smears.point,Smears.amp,Smears.longitude,smears,ht,
    sub_self,location,Complex.ofReal_zero,zero_mul,add_zero,Complex.conj_ofReal,
    Complex.ofReal_add]
  ring

end Chart

end Ordered.MeridianApprox.FreeIntervals
end
