import OriginalActualNativeCanonicalLiftPath851
namespace XuGap.ActualPhysicalFlatSymbolEntry851
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948 ActualNativeCanonicalLiftPath851 ActualNativePathEdit948
variable {n:ℕ}[NeZero n]
def reverseGaugeRoute : List Step→List Step
  | []=>[]
  | s::p=>reverseGaugeRoute p++[reverseStep s]

theorem actualGaugeRouteEndAppend (x:Site n)(p q:List Step):
    endSigned x (p++q)=endSigned (endSigned x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [endSigned,ih]

theorem actualGaugeReverseEnd (x:Site n)(p:List Step):
    endSigned (endSigned x p) (reverseGaugeRoute p)=x:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [endSigned,reverseGaugeRoute,actualGaugeRouteEndAppend]
    rw [ih]
    exact cancel_end x s
end XuGap.ActualPhysicalFlatSymbolEntry851
#print axioms XuGap.ActualPhysicalFlatSymbolEntry851.actualGaugeReverseEnd
