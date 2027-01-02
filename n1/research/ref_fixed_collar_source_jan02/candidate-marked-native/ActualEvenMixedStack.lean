import ActualEvenMixedRead
import YM.CF.Hype.Rome
set_option autoImplicit false
noncomputable section
namespace YM.CF.Py.SameTag
open YM.CF.Scree.EvenSource YM.CF.Oath.SameTag
open Lattice Wilson Finset RG Scree Haro
open scoped BigOperators Classical
variable {n:Side}
def mixedReadCallback(F:RegBudget n):RegBudget n:=fun i V=>phasePlus (F i V)
lemma mixedReadStack(F:RegBudget n)(S:Finset (Hub n)):
    StackL (mixedReadCallback F) S=StackL F S:=by
  unfold StackL
  exact sum_congr rfl fun i _=>by
    ext x y
    exact neutralProof_mixed_coeff (F i 1) x y
lemma mixedReadCred(F:RegBudget n)(S:Finset (Hub n))(u:Cred F S):
    Cred (mixedReadCallback F) S:=by
  intro k U hu i hi
  change phasePlus (F (moveHub k i) 1)=_
  rw [u k U hu i hi,phasePlus_paint]
end YM.CF.Py.SameTag
