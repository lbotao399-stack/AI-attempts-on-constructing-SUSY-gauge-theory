import ActualOldNativeSelectedFineNumericDeltaRebound432
import ActualOldProtectedDQCompleteReadZeroRebound432

/-! Literal exact support of the original identity fine curvature row
and protected direct noise row reads. The support is structural, not
a numerical threshold; no derivative outside the actual route is used. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldNativePathJetOneOutside432
    (U:Config n)(X:Link n→Mat2)(x:Site n)(p:List Step)
    (h:∀e∈routeStoredLinks x p,X e=0):
    pathJet U X x p 1=0:=by
  induction p generalizing x with
  | nil=>simp [pathJet]
  | cons s p ih=>
    rw [actualOldPathJetConsOne432]
    have htail:∀e∈routeStoredLinks (stepEnd x s) p,X e=0:=fun e he=>h e (by simp [routeStoredLinks,he])
    have h0:X (routeStoredLink x s)=0:=h _ (by simp [routeStoredLinks])
    have hs:stepJet U X x s 1=0:=by
      cases s <;> simp [routeStoredLink] at h0 <;> simp [stepJet,h0]
    rw [ih _ htail,hs,mul_zero,zero_mul,zero_add]

theorem actualOldNativeCurvatureJetOutside432
    (U:Config n)(x:Site n)(μ ν:Fin 4)(e:Link n)(c c':Fin 3)
    (h:e∉routeStoredLinks x (nativeSelectedFaceRoute μ ν)):
    actualNativeCurvatureJet U x μ ν e c c'=0:=by
  have hzero:∀l∈routeStoredLinks x (nativeSelectedFaceRoute μ ν),oneStoredColor e c l=0:=by
    intro l hl
    have hne:l≠e:=by intro he;subst l;exact h hl
    simp [oneStoredColor,hne]
  unfold actualNativeCurvatureJet
  rw [actualOldNativePathJetOneOutside432 U _ _ _ hzero]
  simp [colorCoeff,traceReal,Matrix.trace]

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
theorem actualOldNativeFinePhysicalReadOutside432
    (U:Config N.val)(f:RegisteredFace N.val)(q:ActualOldOrdinaryNativeCol432 N)(c:Fin 3)
    (hq:q.1∉actualOldOrdinaryFacePotential432 f):
    actualNativeCurvatureJet U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) q.1 q.2 c=0:=by
  apply actualOldNativeCurvatureJetOutside432
  simpa [actualOldOrdinaryFacePotential432] using hq
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFinePhysicalReadOutside432
#print axioms Step17Source.Occupied.HardTwo.actualOldDirectDQCompleteReadOutside432
