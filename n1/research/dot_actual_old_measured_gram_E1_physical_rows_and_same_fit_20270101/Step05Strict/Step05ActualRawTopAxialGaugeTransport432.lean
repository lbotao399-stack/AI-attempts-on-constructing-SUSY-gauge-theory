import Step05ActualRawTopAxialSwapFactors432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948

variable {n:ℕ}[NeZero n]

/-- Actual physical local axial gauge is a pointwise group
change on the same raw field, extend its genuine tree frame
arbitrarily outside the whole inspected hull. No change of law. -/
def rawTopAxialGauge432(U:Config n)(g:Site n→SU2):Config n:=
  fun e=>g e.1*U e*(g (advance e.1 e.2))⁻¹

theorem rawTopAxialStep432(U:Config n)(g:Site n→SU2)(x:Site n)(s:Step):
    stepUnit (rawTopAxialGauge432 U g) x s=
      g x*stepUnit U x s*(g (stepEnd x s))⁻¹:=by
  rcases s with i|i
  · rfl
  · simp only [stepUnit,rawTopAxialGauge432,stepEnd,advance_retreat]
    group

theorem rawTopAxialTransport432(U:Config n)(g:Site n→SU2)(x:Site n)(p:List Step):
    signedTransport (rawTopAxialGauge432 U g) x p=
      g x*signedTransport U x p*(g (endSigned x p))⁻¹:=by
  induction p generalizing x with
  | nil=>simp [signedTransport,endSigned]
  | cons s p ih=>
    simp only [signedTransport,endSigned,rawTopAxialStep432,ih]
    group

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopAxialStep432
#print axioms Step17Source.Occupied.Marked.rawTopAxialTransport432
