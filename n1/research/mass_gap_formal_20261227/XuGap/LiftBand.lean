import XuGap.LiftFlow
import XuGap.CompactProduct

/-!
# A sequence of unit output intervals above an input in [0,1]
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

structure LowerTransfer (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m : ℕ) (C : ℝ) where
  nonneg : 0 ≤ C
  flow : ℕ → X →L[ℂ] X
  band : ∀ j, inTransferBand (flow j) j
  block : ℕ → ℝ → X
  point : ∀ j t, ‖block j t‖ ≤ C * (1+(j:ℝ))^m
  derivative : ∀ j t, HasDerivAt (block j) (flow j (block j t)) t

variable {m : ℕ} {C : ℝ} (T : LowerTransfer X m C)

def LowerTransfer.part (f : TimeTest) (j : ℕ) (t : ℝ) : X :=
  ∫ s, f s • T.block j (s+t)

def liftCost (C : ℝ) (m : ℕ) (f : TimeTest) :=
  3^(m+3) * weightIntegral (volume : Measure ℝ) * C * blockTest volume (1:ℝ) (m+3) f

theorem liftCost_nonneg (hc : 0 ≤ C) (m : ℕ) (f : TimeTest) : 0 ≤ liftCost C m f :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (weightIntegral_nonneg _)) hc) (apply_nonneg _ _)

omit [CompleteSpace X] in
theorem inTransferBand.lower {A : X →L[ℂ] X} {j : ℕ} (ha : inTransferBand A j) (v : X) :
    ((j : ℝ)-1) * ‖v‖ ≤ ‖A v‖ := by
  have h := ((A - (j * Complex.I) • (1 : X →L[ℂ] X)).le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg _) ha)
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, norm_sub_rev] at h
  have k := norm_sub_norm_le ((j * Complex.I) • v) (A v)
  rw [norm_smul,norm_mul,Complex.norm_natCast,Complex.norm_I,mul_one] at k
  linarith

omit [CompleteSpace X] in
theorem LowerTransfer.cont (j : ℕ) (t : ℝ) : Continuous (fun s => T.block j (s+t)) :=
  (continuous_iff_continuousAt.mpr fun u => (T.derivative j u).continuousAt).comp
    (continuous_id.add continuous_const)

omit [CompleteSpace X] in
theorem LowerTransfer.integrable (f : TimeTest) (j : ℕ) (t : ℝ) :
    Integrable (fun s => f s • T.block j (s+t)) :=
  smear_integrable volume f (T.cont j t) (fun s => T.point j (s+t))

theorem LowerTransfer.moment (f : TimeTest) (j : ℕ) (t : ℝ) :
    (1+(j:ℝ)) * ‖T.part f j t‖ ≤ liftCost C m f * (1/(1+(j:ℝ))^2) := by
  let N := m+3
  let U (s : ℝ) := T.block j (s+t)
  have hm (s) : ‖U s‖ ≤ C * (1+(j:ℝ))^m := T.point j (s+t)
  have hd (s) : HasLineDerivAt ℝ U (T.flow j (U s)) s 1 := by
    have a := (T.derivative j (s+t)).hasFDerivAt.hasLineDerivAt 1
    simpa only [HasLineDerivAt,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply,one_smul,U, add_right_comm s _ t] using a
  have h :
      (1+(j:ℝ))^N * ‖T.part f j t‖ ≤
        3^N * (weightIntegral (volume : Measure ℝ) * blockTest volume (1:ℝ) N f *
         (C * (1+(j:ℝ))^m)) := by
    have k := T.nonneg
    have hw := weightIntegral_nonneg (volume : Measure ℝ)
    let g := ((SchwartzMap.pderivCLM ℂ (1:ℝ))^N) f
    have test : blockTest volume (1:ℝ) N f = smearTest volume f + smearTest volume g := rfl
    rcases le_total (j:ℝ) 2 with hj | hj
    · have h₁ : (1+(j:ℝ))^N ≤ 3^N := by gcongr; linarith
      have h₂ : smearTest volume f ≤ blockTest volume (1:ℝ) N f := by
        rw [test]; exact le_add_of_nonneg_right (apply_nonneg _ _)
      refine (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans ?_
      exact mul_le_mul_of_nonneg_left ((convolution_L1 volume f f.integrable hm).trans
        (mul_le_mul_of_nonneg_right ((schwartz_L1 volume f).trans
          (mul_le_mul_of_nonneg_left h₂ hw)) (by positivity))) (by positivity)
    · have h₁ : (1+(j:ℝ))^N ≤ (3*((j:ℝ)-1))^N := by gcongr; linarith
      have h₂ : smearTest volume g ≤ blockTest volume (1:ℝ) N f := by
        rw [test]; exact le_add_of_nonneg_left (apply_nonneg _ _)
      have h₃ := schwartz_transfer volume f (T.flow j) (by linarith : 0 ≤ (j:ℝ)-1)
        (T.band j).lower (T.cont j t) hm hd N
      rw [mul_pow] at h₁
      refine (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_right
        ((schwartz_L1 volume g).trans (mul_le_mul_of_nonneg_left h₂ hw)) (by positivity)))
        (by positivity)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+(j:ℝ))^m)
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · rw [show N = m+3 from rfl, pow_add (1+(j:ℝ)) m 3]; ring
  · unfold liftCost N; ring

#print axioms XuGap.liftCost_nonneg
#print axioms XuGap.inTransferBand.lower
#print axioms XuGap.LowerTransfer.cont
#print axioms XuGap.LowerTransfer.integrable
#print axioms XuGap.LowerTransfer.moment

end XuGap
