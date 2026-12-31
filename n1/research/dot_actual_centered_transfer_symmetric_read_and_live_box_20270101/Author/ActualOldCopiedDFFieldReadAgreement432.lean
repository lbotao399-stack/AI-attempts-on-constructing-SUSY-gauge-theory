import ActualOldRegisteredAffineStructuralReads432
import ActualOldCopiedDQFieldReadAgreement432

/-! Actual finite stored signed dF field dependence and direct
physical left-color pullback. Exact physical q is not a new
signed chart variable. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

theorem actualOldNativePathJetFieldReads432(U V:Config n)(A:Link n→Mat2)(x:Site n)(p:List Step)(k:ℕ)
    (h:∀e∈routeStoredLinks x p,U e=V e):
    pathJet U A x p k=pathJet V A x p k:=by
  induction p generalizing x k with
  | nil=>rfl
  | cons s p ih=>
    simp only [pathJet]
    apply Finset.sum_congr rfl
    intro j _
    have hstep:stepJet U A x s j=stepJet V A x s j:=by
      cases s with
      | inl i=>simp [stepJet,h (x,i) (by simp [routeStoredLinks,routeStoredLink])]
      | inr i=>simp [stepJet,h (retreat x i,i) (by simp [routeStoredLinks,routeStoredLink])]
    rw [hstep,ih (stepEnd x s) (k-j) (fun e he=>h e (by simp [routeStoredLinks,he]))]

theorem actualOldNativeCurvatureJetFieldReads432(U V:Config n)(x:Site n)(μ ν:Fin 4)(e:Link n)(c d:Fin 3)
    (h:∀l∈routeStoredLinks x (nativeSelectedFaceRoute μ ν),U l=V l):
    actualNativeCurvatureJet U x μ ν e c d=actualNativeCurvatureJet V x μ ν e c d:=by
  unfold actualNativeCurvatureJet
  rw [actualOldNativePathJetFieldReads432 U V (oneStoredColor e c) x (nativeSelectedFaceRoute μ ν) 1 h]

variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualOldPhysicalColumnReadEq432
    (U V:Config N.val)(cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)
    (D D':(Link N.val×Fin 3)→ℝ)(q:Link N.val×Fin 3)
    (hU:U q.1=V q.1)
    (hD:∀d,D (actualOldOrdinarySignedNativeStoredInv432 cut h q.1,d)=
      D' (actualOldOrdinarySignedNativeStoredInv432 cut h q.1,d)):
    actualOldOrdinaryPhysicalColumn432 U cut h D q=
      actualOldOrdinaryPhysicalColumn432 V cut h D' q:=by
  unfold actualOldOrdinaryPhysicalColumn432
  apply Finset.sum_congr rfl
  intro d _
  rw [hD d]
  unfold actualOldOrdinarySignedInputColor432
  rw [hU]

/-- Actual signed dF or dQ support equality receives both:
fixed physical q copied link (negative sign color pullback)
and exact full literal signed route/record read. -/
theorem actualOldPhysicalDFReadEq432(U V Us Vs:Config N.val)(cut:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(f:RegisteredFace N.val)(c:Fin 3)(q:Link N.val×Fin 3)
    (hq:U q.1=V q.1)
    (hface:∀e∈routeStoredLinks f.1 (nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)),
      Us e=Vs e):
    actualOldOrdinaryPhysicalColumn432 U cut h
      (fun j=>actualNativeCurvatureJet Us f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) j.1 j.2 c) q=
    actualOldOrdinaryPhysicalColumn432 V cut h
      (fun j=>actualNativeCurvatureJet Vs f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) j.1 j.2 c) q:=by
  apply actualOldPhysicalColumnReadEq432 U V cut h _ _ q hq
  intro d
  exact actualOldNativeCurvatureJetFieldReads432 Us Vs f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)
    (actualOldOrdinarySignedNativeStoredInv432 cut h q.1) d c hface

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

theorem actualOldPhysicalDQReadEq432(U V Us Vs:Config N.val)(cut:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(c:Fin 3)
    (q:Link N.val×Fin 3)
    (hq:U q.1=V q.1)(hreads:∀e∈actualOldDirectReferenceDQReads432 N D,Us e=Vs e):
    actualOldOrdinaryPhysicalColumn432 U cut h (actualOldDirectReferenceDQValue432 N Us D c) q=
      actualOldOrdinaryPhysicalColumn432 V cut h (actualOldDirectReferenceDQValue432 N Vs D c) q:=by
  apply actualOldPhysicalColumnReadEq432 U V cut h _ _ q hq
  intro d
  exact actualOldDirectReferenceDQFieldReadEq432 N D Us Vs c _ hreads

end
end Step17Source.Occupied.Marked
