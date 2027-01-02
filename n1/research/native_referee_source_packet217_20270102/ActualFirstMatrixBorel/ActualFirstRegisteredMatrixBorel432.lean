import ActualFirstPhysicalRowMatrixRegistrationReentry432
import Mathlib.Analysis.CStarAlgebra.Classes
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
  ActualNativeCurvatureChord851 ActualNativeSignedRootedPredictor851
  ActualNativeSignedPathStokes948 ActualNativeCanonicalLiftPath851 ActualPhysicalFlatSymbolEntry851
  ActualSixPhysicalRows851 ActualGeneratedSeedGeometry851
open MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
theorem actualFirstAdjColorContinuous432(a b:Fin 3):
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
theorem actualFirstSignedTransportMeasurable432(x:Site n)(p:List Step):
    Measurable (fun U:Config n=>signedTransport U x p):=by
  induction p generalizing x with
  | nil=>exact measurable_const
  | cons s p ih=>
    have hs:Measurable (fun U:Config n=>stepUnit U x s):=by
      cases s with
      | inl j=>exact measurable_pi_apply (x,j)
      | inr j=>exact (measurable_pi_apply (retreat x j,j)).inv
    exact hs.mul (ih (stepEnd x s))

variable {m:ℕ}[NeZero m]
theorem actualFirstGaugeTransportBorel432(x:Site n)(p:List Step)(a b:Fin 3):
    Measurable (fun U:Config n=>gaugeTransportEntry U x p a b):=
  (actualFirstAdjColorContinuous432 a b).measurable.comp (actualFirstSignedTransportMeasurable432 x p)

theorem actualFirstPrescribedGaugeCoeffBorel432 {A B:Type}
    (F:FlatSymbol A B)(z:LiftVector)(R:ℕ)(x:Site n)(p:List Step)
    (a:A)(b:B)(ca cb:Fin 3):
    Measurable (fun U:Config n=>actualPrescribedGaugePathCoefficient F z U R x p a b ca cb):=by
  classical
  by_cases h:p.length≤R
  · simp only [actualPrescribedGaugePathCoefficient,if_pos h]
    exact measurable_const.mul (actualFirstGaugeTransportBorel432 x p ca cb)
  · simp [actualPrescribedGaugePathCoefficient,h,measurable_const]

theorem actualFirstCanonicalGaugeCoeffBorel432 {A B:Type}
    (F:FlatSymbol A B)(R:ℕ)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3):
    Measurable (fun U:Config n=>actualCanonicalGaugeCoefficient F U R x y a b ca cb):=by
  classical
  unfold actualCanonicalGaugeCoefficient
  apply Finset.measurable_fun_sum _
  intro u _
  dsimp only
  by_cases h:(canonicalRoute (boundedLiftVector R u)).length≤R ∧
      endSigned x (canonicalRoute (boundedLiftVector R u))=y
  · simp only [h,if_true]
    exact measurable_const.mul (actualFirstGaugeTransportBorel432 x _ ca cb)
  · simp only [h,if_false]
    exact measurable_const

theorem actualFirstRegisteredOutEllBorel432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(R:ℕ)(a b:RegisteredFace m×Fin 3):
    Measurable (fun V:Config m=>registeredOutEll S step c V R a b):=
  actualFirstCanonicalGaugeCoeffBorel432 _ _ _ _ _ _ _ _

theorem actualFirstRegisteredMnBorel432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(R:ℕ)(a:BC (RegisteredBond m))(b:CC (RegisteredFace m)):
    Measurable (fun V:Config m=>registeredMn S step c V R a b):=
  actualFirstCanonicalGaugeCoeffBorel432 _ _ _ _ _ _ _ _

theorem actualFirstRegisteredNBorel432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(R:ℕ)(a:RegisteredComplement m)(b:CC (RegisteredFace m)):
    Measurable (fun V:Config m=>registeredN S step c V R a b):=
  actualFirstCanonicalGaugeCoeffBorel432 _ _ _ _ _ _ _ _
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
variable (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(R:ℕ)

theorem actualFirstRegisteredMfBorel432 (x:Site (N*2).val)(y:Site M.val)
    (a b:HistDoubledTwo)(ca cb:Fin 3):
    Measurable (fun Ubar:Config (N*2).val=>registeredFirstMf N M h s step cutFine cutN Ubar R x y a b ca cb):=by
  classical
  unfold registeredFirstMf
  apply Finset.measurable_fun_sum _
  intro u _
  dsimp only
  split
  · unfold actualFirstMfPhysicalPath
    exact actualFirstPrescribedGaugeCoeffBorel432 _ _ _ _ _ _ _ _ _
  · exact measurable_const

theorem actualFirstRegisteredNhBorel432 (x:Site N.val)(y:Site M.val)
    (a:HistComplement)(b:HistDoubledTwo)(ca cb:Fin 3):
    Measurable (fun Ubar:Config (N*2).val=>registeredFirstNh N M h s step cutFine cutN Ubar R x y a b ca cb):=by
  classical
  unfold registeredFirstNh
  apply Finset.measurable_fun_sum _
  intro u _
  dsimp only
  split
  · unfold actualFirstNhPhysicalPath
    exact actualFirstPrescribedGaugeCoeffBorel432 _ _ _ _ _ _ _ _ _
  · exact measurable_const

#print axioms actualFirstRegisteredMfBorel432
#print axioms actualFirstRegisteredNhBorel432
#print axioms actualFirstRegisteredOutEllBorel432
#print axioms actualFirstRegisteredMnBorel432
#print axioms actualFirstRegisteredNBorel432
end
end Step17Source.Occupied.HardTwo

