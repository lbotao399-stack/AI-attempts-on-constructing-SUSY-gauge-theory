import LogBound
import SchwartzTranslationContinuity

/-! Normalized physical cell average of the actual translated connected
logarithm. The side-16 boxes move with each position, preserving their
shape and all unweighted jets, so the bound is uniform over the entire
cell with exact normalized mean constant 1. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology SchwartzMap BigOperators
open MeasureTheory Set
open Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent
open Step17Prep.Log Step17Prep.Jet Step17Prep.TranslationAverage
open Step17Prep.JointDensity Step17Prep.JointRealization Step17Prep.JointUniform
namespace Step17Prep.CorrectedUniform

/-- Actual translation parameter continuity of old canonical product
source, not a new covariance assumption. -/
theorem oldHierarchy_translate_continuous (S : Hierarchy) (w : List Letter) :
    Continuous (fun x : Coordinates=>translatedCoeff (wordEval S) x w) := by
  simp only [translatedCoeff,pullback,product_wordEval_translate]
  exact (S (arity w) (labels w)).continuous.comp
    ((translateTest_continuous (profile w)).comp (PiLp.continuous_toLp 2 (fun _ : Fin 4=>ℝ)))

theorem oldHierarchy_log_integrable (S : Hierarchy) (a0 : ℝ) (w : List Letter) :
    IntegrableOn (fun x=>translatedCoeff (actualLog grade (wordEval S)) x w) (cell a0) := by
  have hc : ContinuousOn (fun x=>translatedCoeff (actualLog grade (wordEval S)) x w) (cell a0) := by
    simp_rw [translatedLog]
    exact log_continuousOn (cell a0) grade (translatedCoeff (wordEval S))
      (fun t=>(oldHierarchy_translate_continuous S t).continuousOn) w
  exact hc.integrableOn_compact (cell_compact a0)

/-- Mean norm bound with precisely the original cellAverage and integral,
and genuine integrability on the cell. -/
theorem meanLog_bound {Z : Coeff Letter} (h : UniformTranslatedProductBound Z)
    (a0 : ℝ) (ha0 : 0<a0) (N : ℕ) (w : List Letter) (hw : w.length≤N)
    (hb : BoxWord w)
    (hi : IntegrableOn (fun x=>translatedCoeff (actualLog grade Z) x w) (cell a0)) :
    ‖cellAverage a0 (fun x=>translatedCoeff (actualLog grade Z) x w)‖≤
    logConstant N (rankConstant h N)*weight (jetWeight (rankOrder h N)) w := by
  have hh := cellAverage_diff a0 ha0 (fun x=>translatedCoeff (actualLog grade Z) x w)
    (fun _=>0) (logConstant N (rankConstant h N)*weight (jetWeight (rankOrder h N)) w)
    hi (by simp) (fun x hx=>by simpa using translatedLog_bound h N w hw hb x)
  simpa [cellAverage] using hh

theorem connectedDelta_zero (a0 : ℝ) (Z : Coeff Letter) : connectedCellDelta a0 Z []=0 := by
  simp [connectedCellDelta,translatedCoeff,pullback,actualLog_zero,cellAverage]

/-- Both signed terms are regular because they are K and PK of the same
already-subtracted old source. No individual divergence estimate on C or
PC is asserted. -/
theorem delta_boxBound {Z : Coeff Letter} (h : UniformTranslatedProductBound Z)
    (a0 : ℝ) (ha0 : 0<a0) (N : ℕ) (w : List Letter) (hw : w.length≤N)
    (hb : BoxWord w)
    (hi : IntegrableOn (fun x=>translatedCoeff (actualLog grade Z) x w) (cell a0)) :
    ‖connectedCellDelta a0 Z w‖≤
    (2*logConstant N (rankConstant h N))*weight (jetWeight (rankOrder h N)) w := by
  unfold connectedCellDelta
  calc
    _ ≤ ‖cellAverage a0 (fun x=>translatedCoeff (actualLog grade Z) x w)‖+
      ‖actualLog grade Z w‖ := norm_sub_le _ _
    _ ≤ logConstant N (rankConstant h N)*weight (jetWeight (rankOrder h N)) w+
      logConstant N (rankConstant h N)*weight (jetWeight (rankOrder h N)) w :=
      add_le_add (meanLog_bound h a0 ha0 N w hw hb hi) (boxLog_bound h N w hw hb)
    _ = _ := by ring

theorem restrictedDelta_bound {Z : Coeff Letter} (h : UniformTranslatedProductBound Z)
    (a0 : ℝ) (ha0 : 0<a0) (N : ℕ)
    (hi : ∀ w,BoxWord w→IntegrableOn (fun x=>translatedCoeff (actualLog grade Z) x w) (cell a0)) :
    ProfileBound (jetWeight (rankOrder h N)) N (2*logConstant N (rankConstant h N))
      (boxRestrict (connectedCellDelta a0 Z)) := by
  intro w hw
  by_cases hb : BoxWord w
  · rw [boxRestrict_at _ _ hb]
    exact delta_boxBound h a0 ha0 N w hw hb (hi w hb)
  · rw [boxRestrict_zero _ _ hb,norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (logConstant_nonneg _ _ (rankConstant_nonneg h N)))
      (weight_jet_nonneg _ _)

/-- The rank-bounded constant of the exact correction, after replacing the
separate scalar extraction by its finite connected difference PK-K. -/
def correctedConstant (N : ℕ) (C : ℝ) : ℝ :=
  (2:ℝ)^N*(∑ n ∈ Finset.range (N+1),((2:ℝ)^N*(2*logConstant N C))^n)*C

theorem correctedConstant_nonneg (N : ℕ) (C : ℝ) (hC : 0≤C) :
    0≤correctedConstant N C := by
  unfold correctedConstant
  have := logConstant_nonneg N C hC
  positivity

theorem restrictedCorrection_bound {Z : Coeff Letter} (h : UniformTranslatedProductBound Z)
    (a0 : ℝ) (ha0 : 0<a0) (N : ℕ)
    (hi : ∀ w,BoxWord w→IntegrableOn (fun x=>translatedCoeff (actualLog grade Z) x w) (cell a0)) :
    ProfileBound (jetWeight (rankOrder h N)) N (correctedConstant N (rankConstant h N))
      (boxRestrict (connectedCorrected a0 Z)) := by
  unfold connectedCorrected
  rw [←boxRestrict_conv,←boxRestrict_exp]
  exact correction_profileBound (jetWeight _) (jetWeight_nonneg _) N _ _
    (mul_nonneg (by norm_num) (logConstant_nonneg _ _ (rankConstant_nonneg h N)))
    (rankConstant_nonneg h N) _ _ (by rw [boxRestrict_nil,connectedDelta_zero])
    (restrictedDelta_bound h a0 ha0 N hi) (boxRestrict_profileBound h N)

/-- Uniform physical estimate for the literal correction from the old
uniform translated product estimate (and actual log integrability). -/
def correctedUniformBound {Z : Coeff Letter} (h : UniformTranslatedProductBound Z)
    (a0 : ℝ) (ha0 : 0<a0)
    (hi : ∀ w,BoxWord w→IntegrableOn (fun x=>translatedCoeff (actualLog grade Z) x w) (cell a0)) :
    UniformTranslatedProductBound (connectedCorrected a0 Z) where
  order k _ := rankOrder h k
  constant k _ := correctedConstant k (rankConstant h k)
  nonneg k _ := correctedConstant_nonneg k _ (rankConstant_nonneg h k)
  bound k a v f hf := by
    have hb := boxWord_labelList a f v hf
    have hh := restrictedCorrection_bound h a0 ha0 k hi (labelList a f)
      (by simp [labelList])
    rwa [boxRestrict_at _ _ hb,weight_labelList] at hh

/-- No new integrability premise is needed when the old source is the
genuine continuous canonical hierarchy. -/
def correctedHierarchyUniformBound (S : Hierarchy) (a0 : ℝ) (ha0 : 0<a0)
    (h : UniformTranslatedProductBound (wordEval S)) :
    UniformTranslatedProductBound (actualCorrectedCoeff S a0) :=
  correctedUniformBound h a0 ha0 (fun w _=>oldHierarchy_log_integrable S a0 w)

/-- The exact previous joint global control is now obtained from physical
uniform translated product bounds on the OLD source, without an extra
global hypothesis on corrected F. True corrected multilinearity/local
compact bounds are still explicit here. -/
def correctedUniformControl (S : Hierarchy) (a0 : ℝ) (ha0 : 0<a0)
    (h : UniformTranslatedProductBound (wordEval S))
    (hF : ProfileLinear (actualCorrectedCoeff S a0))
    (hB : SourceLocalBounds (actualCorrectedCoeff S a0)) :
    UniformCompactControl (actualCorrectedCoeff S a0) hF hB :=
  uniformControl _ hF hB (correctedHierarchyUniformBound S a0 ha0 h)

/-- The same full arbitrary-joint positivity consumer now requires the
uniform translated product estimate only on the canonical OLD source. -/
theorem correctedJointPSD_of_oldUniform (S : Hierarchy) (axis : Fin 4) (u a0 : ℝ)
    (ha0 : 0<a0) (s : CompactAveragedZTwoStage a0 (wordEval S))
    (h : UniformTranslatedProductBound (wordEval S))
    (hF : ProfileLinear (actualCorrectedCoeff S a0))
    (hB : SourceLocalBounds (actualCorrectedCoeff S a0))
    (hpos : YM.Analysis.NNKernel (halfGram S actualJointTensor targetLabelReflection axis u))
    (hdiag : ∀ p n v w,compactWord (v++w) → v≠[] → w≠[] → DisjointProfiles v w→
      (s.finite p n).delta (v++w)=0)
    (hreflect : ∀ p n w,compactWord w →
      (s.finite p n).delta (reflectList (reflectLetter axis u) w)=star ((s.finite p n).delta w)) :
    YM.Analysis.NNKernel (halfGram (realizedHierarchy (actualCorrectedCoeff S a0) hF hB
      (correctedUniformControl S a0 ha0 h hF hB)) actualJointTensor targetLabelReflection axis u) :=
  constructedConnectedJointPSD S axis u a0 ha0 s hF hB
    (correctedUniformControl S a0 ha0 h hF hB) hpos hdiag hreflect

end Step17Prep.CorrectedUniform
