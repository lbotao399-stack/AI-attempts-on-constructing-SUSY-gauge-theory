import ActualOldRegisteredStructuralZero432

/-! Literal original all-color M_n support of a selected mismatch
row, defined by retained canonical endpoint/lift before any data.
No numeric nonzero test, no all-to-all substitute. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def actualExplicitFreshPredictorPotentialJan02
    (step:ActualOrdinaryHistoryStep)(R:ℕ)(q:RegisteredFace m):Finset (RegisteredBond m):=by
  classical
  exact Finset.univ.filter (fun b=>actualOldSameLevelPossible432 (R/step.L) b.1 q.1)

theorem actualExplicitFreshPredictorPotentialZeroJan02
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U Ubar:Config n)(W:Config m)(Q:RegisteredBond m→SU2)(R:ℕ)
    (q:RegisteredFace m)(b:RegisteredBond m)(a:Fin 3)(i:Fin 2)(d:Fin 3)
    (hb:b∉actualExplicitFreshPredictorPotentialJan02 step R q):
    (registeredOrdinaryInput S step row v U Ubar W Q R).M (.inr (b,a)) (q,i,d)=0:=by
  classical
  apply actualOldRegisteredMStructuralZero432 S step row v U Ubar W Q R
  simpa [actualOldMStructural432,actualExplicitFreshPredictorPotentialJan02] using hb

end
end Step17Source.Occupied.Marked
