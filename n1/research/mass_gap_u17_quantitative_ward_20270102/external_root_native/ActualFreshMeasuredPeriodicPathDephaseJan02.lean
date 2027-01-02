import ActualFreshPaperAPSameLift432
import ActualOccupiedCountableColourPath432
import Mathlib.Tactic

/-! Source candidate: actual Paper cut phase indexed by TRUE lift,
including every crossed cut in the original definition, both stored
directions. Dephase a numbered matrix path BEFORE folding; exact
compositional identity for actual path products with physical
intermediate endpoint receipt. This is not a proof that an arbitrary
physical primitive equals a periodic primitive. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSameLiftSeam851
  XuGap.ActualNativeSignedPathSeam948 XuGap.ActualNativePathEdit948
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualFreshPaperLiftPhaseJan02(cut x:Paper.Lattice N)(d:LiftVector):ℂ:=
  actualOccupiedPaperAP cut x (canonicalRoute d)

theorem actualFreshPaperAPUnitPhaseJan02(cut x:Paper.Lattice N)(p:List Step):
    actualOccupiedPaperAP cut x p=1∨actualOccupiedPaperAP cut x p= -1:=by
  induction p generalizing x with
  | nil=>left;rfl
  | cons s p ih=>
    rcases ih (actualOccupiedPaperEnd x s) with h|h
    · unfold actualOccupiedPaperAP
      rw [h]
      split <;> simp
    · unfold actualOccupiedPaperAP
      rw [h]
      split <;> simp

theorem actualFreshPaperLiftPhaseSquareJan02(cut x:Paper.Lattice N)(d:LiftVector):
    actualFreshPaperLiftPhaseJan02 cut x d*actualFreshPaperLiftPhaseJan02 cut x d=1:=by
  rcases actualFreshPaperAPUnitPhaseJan02 cut x (canonicalRoute d) with h|h
  · simp [actualFreshPaperLiftPhaseJan02,h]
  · simp [actualFreshPaperLiftPhaseJan02,h]

/-- Genuine physical intermediate endpoint. The canonical route
choose here represents ONLY the AP sign, not the numerical path
or its read list. No replacement of an actual path's lift by its
shortest physical endpoint representative. -/
theorem actualFreshPaperLiftPhaseAddJan02(cut x y:Paper.Lattice N)(d e:LiftVector)
    (hy:actualOccupiedPaperRouteEnd x (canonicalRoute d)=y):
    actualFreshPaperLiftPhaseJan02 cut x (d+e)=
      actualFreshPaperLiftPhaseJan02 cut x d*actualFreshPaperLiftPhaseJan02 cut y e:=by
  unfold actualFreshPaperLiftPhaseJan02
  have hh:SameLift (canonicalRoute (d+e)) (canonicalRoute d++canonicalRoute e):=by
    intro μ
    simp [canonicalRoute_net,signedNet_append]
  rw [actualFreshPaperAPSameLift432 cut x _ _ hh,actualFreshPaperAPAppend432,hy]

variable {I J K Read:Type}
variable (cut:Paper.Lattice N)

/-- Same path type, actual lift, physical read list and weight.
Only the scalar real sign (of square one) is removed. -/
def actualFreshDephasePathBankJan02(siteI:I→Paper.Lattice N)
    (A:ActualCountableColorPath I J Read):ActualCountableColorPath I J Read:=
  { A with coeff:=fun i j p=>
      actualFreshPaperLiftPhaseJan02 cut (siteI i) (A.lift i j p) • A.coeff i j p }

/-- The exact actual numbered multiplication is preserved by
dephasing on a true common physical fine covering coordinate.
The endpoint witness is demanded for the original constituent
labels before summation. -/
theorem actualFreshDephaseMulCoeffJan02
    (siteI:I→Paper.Lattice N)(siteJ:J→Paper.Lattice N)
    (A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (i:I)(k:K)(p:(A.mul B).Path i k)
    (hEndpoint:actualOccupiedPaperRouteEnd (siteI i)
      (canonicalRoute (A.lift i p.1 p.2.1))=siteJ p.1):
    (actualFreshDephasePathBankJan02 cut siteI (A.mul B)).coeff i k p=
      ((actualFreshDephasePathBankJan02 cut siteI A).mul
        (actualFreshDephasePathBankJan02 cut siteJ B)).coeff i k p:=by
  ext c e
  simp only [actualFreshDephasePathBankJan02,ActualCountableColorPath.mul,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  rw [actualFreshPaperLiftPhaseAddJan02 cut (siteI i) (siteJ p.1)
    (A.lift i p.1 p.2.1) (B.lift p.1 k p.2.2) hEndpoint,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- Actual color block entry absolute price unchanged even
for true winding labels with negative phase. -/
theorem actualFreshDephaseEntryNormJan02
    (siteI:I→Paper.Lattice N)(A:ActualCountableColorPath I J Read)
    (i:I)(j:J)(p:A.Path i j)(c e:Fin 3):
    ‖(actualFreshDephasePathBankJan02 cut siteI A).coeff i j p c e‖=
      ‖A.coeff i j p c e‖:=by
  rcases actualFreshPaperAPUnitPhaseJan02 cut (siteI i) (canonicalRoute (A.lift i j p)) with h|h
  · simp [actualFreshDephasePathBankJan02,actualFreshPaperLiftPhaseJan02,h]
  · simp [actualFreshDephasePathBankJan02,actualFreshPaperLiftPhaseJan02,h]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFreshPaperLiftPhaseAddJan02
#print axioms Step17Source.Occupied.Marked.actualFreshDephaseMulCoeffJan02
#print axioms Step17Source.Occupied.Marked.actualFreshDephaseEntryNormJan02
