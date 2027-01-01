import OriginalActualPhysicalFlatSymbolEntry851
import ActualOldNativeSignedAffineCoordinates432
import ActualOldPhysicalCompactCostBorelCore432
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Analysis.CStarAlgebra.Classes

/-! Actual finite canonical gauge coefficient in registeredOrdinaryInput
is continuous: exact physical Fourier constants on all bounded lifted
paths and true compact SU2 adjoint transports. Moving raw signed fields
are Borel; no measurable arbitrary coefficient argument. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators Matrix
noncomputable section

theorem actualOldNativeAdjColorContinuous432(a b:Fin 3):
    Continuous (fun U:SU2=>adjColor U a b):=by
  have hf:Continuous (fundamental:SU2→Mat2):=by
    unfold fundamental XuGap.ActualSU2HaarU01.mat
    exact continuous_subtype_val.comp continuous_subtype_val
  have hm:Continuous (fun U:SU2=>colorBasis a*fundamental U*colorBasis b*star (fundamental U)):=
    (((continuous_const.mul hf).mul continuous_const).mul hf.star)
  unfold adjColor traceReal Matrix.trace
  apply continuous_const.mul
  apply Complex.continuous_re.comp
  apply continuous_finset_sum
  intro i _
  exact (continuous_apply i).comp ((continuous_apply i).comp hm)

variable {n:ℕ}[NeZero n]
theorem actualOldNativeGaugePathContinuous432(x:Site n)(p:List Step):
    Continuous (fun U:Config n=>signedTransport U x p):=
  actualOldCompactPathContinuous432 x p

theorem actualOldNativeCurvatureColorContinuous432(a:Fin 3):
    Continuous (fun U:SU2=>curvature U a):=by
  have hf:Continuous (fundamental:SU2→Mat2):=by
    unfold fundamental XuGap.ActualSU2HaarU01.mat
    exact continuous_subtype_val.comp continuous_subtype_val
  have hm:Continuous (fun U:SU2=>colorBasis a*fundamental U):=continuous_const.mul hf
  unfold curvature colorCoeff traceReal Matrix.trace
  apply continuous_const.mul
  apply Complex.continuous_re.comp
  apply continuous_finset_sum
  intro i _
  exact (continuous_apply i).comp ((continuous_apply i).comp hm)

theorem actualOldNativeSignedFieldContinuousBorel432(h:ActualOldNativeAffineChannel432):
    Measurable (fun U:Config n=>actualOldNativeAffineSignedField432 U h):=by
  apply measurable_pi_iff.mpr
  intro e
  by_cases he:h.2 e.2=true
  · simpa [actualOldNativeAffineSignedField432,he] using
      (measurable_pi_apply (actualOldNativeAffineSignedStored432 h e):
        Measurable fun U:Config n=>U (actualOldNativeAffineSignedStored432 h e))
  · simp only [actualOldNativeAffineSignedField432,if_neg he]
    exact (measurable_pi_apply (actualOldNativeAffineSignedStored432 h e):
        Measurable fun U:Config n=>U (actualOldNativeAffineSignedStored432 h e)).inv

theorem actualOldNativeGaugeTransportEntryContinuous432(x:Site n)(p:List Step)(a b:Fin 3):
    Continuous (fun U:Config n=>gaugeTransportEntry U x p a b):=
  (actualOldNativeAdjColorContinuous432 a b).comp (actualOldNativeGaugePathContinuous432 x p)

theorem actualOldNativeCanonicalGaugeCoefficientContinuous432 {A B:Type}
    (F:FlatSymbol A B)(R:ℕ)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3):
    Continuous (fun U:Config n=>actualCanonicalGaugeCoefficient F U R x y a b ca cb):=by
  unfold actualCanonicalGaugeCoefficient
  apply continuous_finset_sum
  intro u _
  dsimp only
  by_cases h:(canonicalRoute (boundedLiftVector R u)).length≤R ∧
      endSigned x (canonicalRoute (boundedLiftVector R u))=y
  · simp only [if_pos h]
    exact continuous_const.mul (actualOldNativeGaugeTransportEntryContinuous432 x _ ca cb)
  · simp only [if_neg h]
    exact continuous_const

theorem actualOldNativeSignedCanonicalGaugeCoefficientBorel432 {A B:Type}
    (F:FlatSymbol A B)(R:ℕ)(h:ActualOldNativeAffineChannel432)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3):
    Measurable (fun U:Config n=>actualCanonicalGaugeCoefficient F
      (actualOldNativeAffineSignedField432 U h) R x y a b ca cb):=by
  exact (actualOldNativeCanonicalGaugeCoefficientContinuous432 F R x y a b ca cb).measurable.comp
    (actualOldNativeSignedFieldContinuousBorel432 h)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCurvatureColorContinuous432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalGaugeCoefficientContinuous432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCanonicalGaugeCoefficientBorel432
