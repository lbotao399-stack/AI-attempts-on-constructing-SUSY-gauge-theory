import ActualOldRatioCompressedComponentTarget432

/-! Literal completeRead in the original branch table is
flatMap over target selected keys. Exact dependency set
(not equality of ordered occurrence lists) is common under
the same actual ratio quotient when every original key's
complete physical query set is its compressed image's set.
All actual repeated numerical labels remain in the signed
factor source. Source only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {V V' C Read:Type}[Fintype V][DecidableEq V][Fintype V'][DecidableEq V']
  [DecidableEq C][DecidableEq Read]
variable (p:V→C)(p':V'→C)(hs:Function.Surjective p)(hs':Function.Surjective p')
variable (target:Finset C)
variable (r:V→List Read)(r':V'→List Read)(rc:C→Finset Read)
variable (hR:∀i,(r i).toFinset=rc(p i))(hR':∀i,(r' i).toFinset=rc(p' i))
variable (keys:List V)(keys':List V')
variable (hk:∀i,i∈keys↔p i∈target)(hk':∀i,i∈keys'↔p' i∈target)

theorem actualOldRatioCompleteReadSetToCompressed432:
    (keys.flatMap r).toFinset=target.biUnion rc:=by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hx⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    exact Finset.mem_biUnion.mpr ⟨p i,(hk i).mp hi,by rw [←hR i];exact List.mem_toFinset.mpr hx⟩
  · intro hx
    obtain ⟨j,hj,hx⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨i,rfl⟩:=hs j
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨i,(hk i).mpr hj,List.mem_toFinset.mp (by rw [hR i];exact hx)⟩)

theorem actualOldRatioCompleteCommonReadSet432:
    (keys.flatMap r).toFinset=(keys'.flatMap r').toFinset:=
  (actualOldRatioCompleteReadSetToCompressed432 p hs target r rc hR keys hk).trans
    (actualOldRatioCompleteReadSetToCompressed432 p' hs' target r' rc hR' keys' hk').symm

end
end Step17Source.Occupied.Marked
