import ActualOldNativeCurvatureJetDeltaRebound432
import ActualOldNativePathJetFlatRebound432
/-! Actual old positive/inverse stored path at V=1: all color
components reduce to the same signed occurrence count times
the Kronecker delta. This is the literal flat DF producer. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]
def actualOldNativeFlatPathOccurrence432 (e:Link n)(x:Site n)(p:List Step):ℝ:=
  match p with
  | []=>0
  | .inl j::q=>(if (x,j)=e then 1 else 0)+actualOldNativeFlatPathOccurrence432 e (advance x j) q
  | .inr j::q=>-(if (retreat x j,j)=e then 1 else 0)+actualOldNativeFlatPathOccurrence432 e (retreat x j) q
theorem actualOldNativeFlatCurvatureColorScalarPath432(e:Link n)(c d:Fin 3)(x:Site n)(p:List Step):
    colorCoeff (actualOldMatrixAdditivePath432 (oneStoredColor e c) x p) d=
      (if d=c then 1 else 0)*actualOldNativeFlatPathOccurrence432 e x p:=by
  have hzero (a:Fin 3):colorCoeff (0:Mat2) a=0:=by simp [colorCoeff,traceReal]
  have hneg (A:Mat2):colorCoeff (-A) d= - colorCoeff A d:=by
    have h:=colorCoeff_add A (-A) d
    rw [add_neg_cancel,hzero d] at h
    linarith
  induction p generalizing x with
  | nil=>simp [actualOldMatrixAdditivePath432,actualOldNativeFlatPathOccurrence432,hzero]
  | cons s p ih=>
    rw [actualOldMatrixAdditivePath432,colorCoeff_add]
    cases s with
    | inl j=>
      rw [actualOldNativeFlatPathOccurrence432]
      simp only [actualOldMatrixAdditiveRead432,stepEnd,ih,oneStoredColor]
      by_cases he:(x,j)=e <;> by_cases hc:d=c <;>
        simp [he,hc,colorCoeff_basis,hzero]
    | inr j=>
      rw [actualOldNativeFlatPathOccurrence432]
      simp only [actualOldMatrixAdditiveRead432,stepEnd,ih,oneStoredColor,hneg]
      by_cases he:(retreat x j,j)=e <;> by_cases hc:d=c <;>
        simp [he,hc,colorCoeff_basis,hzero]
theorem actualOldNativeFlatCurvatureColorScalar432
    (x:Site n)(μ ν:Fin 4)(e:Link n)(c d:Fin 3):
    actualNativeCurvatureJet (fun _=>1) x μ ν e c d =
       (if d=c then 1 else 0)*
          actualOldNativeFlatPathOccurrence432 e x (nativeSelectedFaceRoute μ ν):=by
  unfold actualNativeCurvatureJet
  rw [actualOldPathJetFlatOne432]
  exact actualOldNativeFlatCurvatureColorScalarPath432 e c d _ _
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFlatCurvatureColorScalarPath432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFlatCurvatureColorScalar432
