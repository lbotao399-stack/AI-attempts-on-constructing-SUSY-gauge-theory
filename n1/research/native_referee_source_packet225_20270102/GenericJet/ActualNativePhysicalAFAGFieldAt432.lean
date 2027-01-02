import ActualNativePhysicalAFAGEvaluated432
import ActualNativePathFieldEvaluation432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
variable {n m:ℕ}[NeZero n][NeZero m]{Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
local notation "F" => ActualOldNativeSpinSite432 n
local notation "G" => ActualOldNativeSpinSite432 m

theorem actualNativeAFFieldAt432(S:ActualCountableColorPath F G Read)(f:ActualNativePathField432 S X)(z:ℂ)(x:X):
    actualNativePathFieldAt432 (actualOldNativeColorAF432 S z) (actualNativeAFField432 S f z) x=
      actualOldNativeColorAF432 (actualNativePathFieldAt432 S f x) z:=by
  change actualNativePathWithCoeff432 (actualOldNativeColorAF432 S z) (fun i j p=>actualNativeAFField432 S f z i j p x)=
    actualNativePathWithCoeff432 (actualOldNativeColorAF432 S z) (fun i j=>match i with
      | .inl p=>fun _=>if p.val=j then 1 else 0
      | .inr q=>fun path=>Complex.exp (z/2) • (f j q.val path x)ᴴ)
  apply congrArg (actualNativePathWithCoeff432 (actualOldNativeColorAF432 S z))
  funext i j p
  cases i <;> rfl

theorem actualNativeAGFieldAt432(S:ActualCountableColorPath F G Read)(f:ActualNativePathField432 S X)(z:ℂ)(x:X):
    actualNativePathFieldAt432 (actualOldNativeColorAG432 S z) (actualNativeAGField432 S f z) x=
      actualOldNativeColorAG432 (actualNativePathFieldAt432 S f x) z:=by
  change actualNativePathWithCoeff432 (actualOldNativeColorAG432 S z) (fun i j p=>actualNativeAGField432 S f z i j p x)=
    actualNativePathWithCoeff432 (actualOldNativeColorAG432 S z) (fun i j=>match i with
      | .inl p=>fun path=>Complex.exp (z/2) • f p.val j path x
      | .inr q=>fun _=>if q.val=j then 1 else 0)
  apply congrArg (actualNativePathWithCoeff432 (actualOldNativeColorAG432 S z))
  funext i j p
  cases i <;> rfl
#print axioms actualNativeAFFieldAt432
#print axioms actualNativeAGFieldAt432
end
end Step17Source.Occupied.Marked
