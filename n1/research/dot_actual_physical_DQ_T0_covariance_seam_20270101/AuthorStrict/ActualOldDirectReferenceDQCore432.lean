import ActualOldDirectProtectedGermGauge432

/-! Literal original B7ActualOldDirectReferenceDQ432 numeric
definitions, exact single-grid split. Full B7 module must import
this core rather than redeclare. No hard2/MID strike. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

abbrev ActualOldDirectCol432:=Link N.val×Fin 3

def actualOldDirectFrameInput432 (q:ActualOldDirectCol432 N):ActualFrameInput N.val:=
  fun e=>if e=q then 1 else 0

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

def actualOldDirectReferencePredictorMatrix432
    (Ubar:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J):Mat2:=
  actualFirstProtectedNormalizedMean432
    (actualFirstProtectedConnectorMean432 Ubar D.rootL D.rootR D.lift D.σL D.σR
      0 D.zL D.zR D.r0 L J D.axis D.member)

def actualOldDirectReferencePredictorGerm432
    (Ubar:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (q:ActualOldDirectCol432 N)(t:ℝ):Mat2:=
  let b:=actualOldDirectFrameInput432 N q
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let vL:=actualFirstReferenceFrameVelocity432 N Ubar WL D.zL b
  let vR:=actualFirstReferenceFrameVelocity432 N Ubar WR D.zR b
  actualFirstProtectedNormalizedMean432
    (actualFirstProtectedConnectorMean432 Ubar D.rootL D.rootR D.lift D.σL D.σR
      (t • b) (D.zL+t • vL) (D.zR+t • vR) D.r0 L J D.axis D.member)

def actualOldDirectReferenceDQValue432
    (Ubar:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (a:Fin 3)(q:ActualOldDirectCol432 N):ℝ:=
  colorCoeff
    (deriv (actualOldDirectReferencePredictorGerm432 N Ubar D q) 0*
      star (actualOldDirectReferencePredictorMatrix432 N Ubar D)) a

theorem actualOldDirectReferenceGermEq432(Ubar:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(q:ActualOldDirectCol432 N):
    actualOldDirectReferencePredictorGerm432 N Ubar D q=
      actualOldDirectProtectedGerm432 N Ubar D (actualOldDirectFrameInput432 N q):=rfl

theorem actualOldDirectReferenceGermAtZero432(Ubar:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(q:ActualOldDirectCol432 N):
    actualOldDirectReferencePredictorGerm432 N Ubar D q 0=
      actualOldDirectReferencePredictorMatrix432 N Ubar D:=by
  simp [actualOldDirectReferencePredictorGerm432,actualOldDirectReferencePredictorMatrix432]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldDirectReferenceGermEq432
