import B7ActualOldTensorPrimitiveCommonPath432
import ActualOldCenteredSlotFiniteWick432

/-! Exact finite physical path operations for whole-site resolution.
Same existing PathMatrix and physical ordered read registry, with
external geometry retaining signed/list type. No numerical equality
under external coordinate change. Source-only. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
  OriginalActualThreeListPhysicalPaths851 OriginalActualThreeListOpenPairPaths851
noncomputable section
variable {I J K X Y Z Read:Type}

structure ActualOldResolvedExternalFiber432
    (A:ActualOldResolvedPath432 I J Read)(l:I→X)(m:J→Y) where
  shape:∀i i' j j',l i=l i'→m j=m j'→A.bank.Path i j≃A.bank.Path i' j'
  sameRead:∀i i' j j' hi hj p,
    A.reads i j p=A.reads i' j' (shape i i' j j' hi hj p)
  sameWeight:∀i i' j j' hi hj p,
    A.bank.weight i j p=A.bank.weight i' j' (shape i i' j j' hi hj p)

namespace ActualOldResolvedExternalFiber432
variable {A B:ActualOldResolvedPath432 I J Read}{l:I→X}{m:J→Y}

def add (a:ActualOldResolvedExternalFiber432 A l m)
    (b:ActualOldResolvedExternalFiber432 B l m):
    ActualOldResolvedExternalFiber432
      ⟨addPath A.bank B.bank,A.reads.add B.reads⟩ l m where
  shape i i' j j' hi hj:=Equiv.sumCongr (a.shape i i' j j' hi hj) (b.shape i i' j j' hi hj)
  sameRead i i' j j' hi hj p:=by
    cases p with
    | inl p=>exact a.sameRead i i' j j' hi hj p
    | inr p=>exact b.sameRead i i' j j' hi hj p
  sameWeight i i' j j' hi hj p:=by
    cases p with
    | inl p=>exact a.sameWeight i i' j j' hi hj p
    | inr p=>exact b.sameWeight i i' j j' hi hj p

def scale (a:ActualOldResolvedExternalFiber432 A l m)(c:ℂ):
    ActualOldResolvedExternalFiber432 ⟨scalePath c A.bank,ActualPathReadRegistry432.scale c A.reads⟩ l m:=
  ⟨a.shape,a.sameRead,a.sameWeight⟩

def transpose (a:ActualOldResolvedExternalFiber432 A l m):
    ActualOldResolvedExternalFiber432 ⟨transposePath A.bank,A.reads.transpose⟩ m l where
  shape i i' j j' hi hj:=a.shape j j' i i' hj hi
  sameRead i i' j j' hi hj p:=a.sameRead j j' i i' hj hi p
  sameWeight i i' j j' hi hj p:=a.sameWeight j j' i i' hj hi p

def adj (a:ActualOldResolvedExternalFiber432 A l m):
    ActualOldResolvedExternalFiber432 ⟨adjPath A.bank,A.reads.adj⟩ m l where
  shape i i' j j' hi hj:=a.shape j j' i i' hj hi
  sameRead i i' j j' hi hj p:=a.sameRead j j' i i' hj hi p
  sameWeight i i' j j' hi hj p:=a.sameWeight j j' i i' hj hi p

def mul [Fintype J]{B:ActualOldResolvedPath432 J K Read}{n:K→Z}
    (a:ActualOldResolvedExternalFiber432 A l m)(b:ActualOldResolvedExternalFiber432 B m n):
    ActualOldResolvedExternalFiber432 ⟨mulPath A.bank B.bank,A.reads.mul B.reads⟩ l n where
  shape i i' k k' hi hk:=Equiv.sigmaCongrRight fun j=>
    Equiv.prodCongr (a.shape i i' j j hi rfl) (b.shape j j k k' rfl hk)
  sameRead i i' k k' hi hk p:=by
    rcases p with ⟨j,p,q⟩
    exact congrArg₂ List.append (a.sameRead i i' j j hi rfl p)
      (b.sameRead j j k k' rfl hk q)
  sameWeight i i' k k' hi hk p:=by
    rcases p with ⟨j,p,q⟩
    exact congrArg₂ HMul.hMul (a.sameWeight i i' j j hi rfl p)
      (b.sameWeight j j k k' rfl hk q)

def zero (l:I→X)(m:J→Y):
    ActualOldResolvedExternalFiber432
      (⟨zeroPath,ActualPathReadRegistry432.zero⟩:ActualOldResolvedPath432 I J Read) l m where
  shape _ _ _ _ _ _:=Equiv.refl _
  sameRead _ _ _ _ _ _ p:=PEmpty.elim p
  sameWeight _ _ _ _ _ _ p:=PEmpty.elim p

def one [Fintype I][DecidableEq I](l:I→X):
    ActualOldResolvedExternalFiber432
      (⟨unitPath,ActualPathReadRegistry432.one⟩:ActualOldResolvedPath432 I I Read) l l where
  shape _ _ _ _ _ _:=Equiv.refl _
  sameRead _ _ _ _ _ _ _:=rfl
  sameWeight _ _ _ _ _ _ _:=rfl

def col {A:ActualOldResolvedPath432 I J Read}{B:ActualOldResolvedPath432 I K Read}
    {l:I→X}{m:J→Y}{n:K→Z}
    (a:ActualOldResolvedExternalFiber432 A l m)(b:ActualOldResolvedExternalFiber432 B l n):
    ActualOldResolvedExternalFiber432 ⟨colPath A.bank B.bank,A.reads.col B.reads⟩ l (Sum.map m n) where
  shape i i' j j' hi hj:=by
    cases j with
    | inl j=>
      cases j' with
      | inl j'=>exact a.shape i i' j j' hi (Sum.inl.inj hj)
      | inr j'=>cases hj
    | inr j=>
      cases j' with
      | inl j'=>cases hj
      | inr j'=>exact b.shape i i' j j' hi (Sum.inr.inj hj)
  sameRead i i' j j' hi hj p:=by
    cases j <;> cases j' <;>
      first | exact a.sameRead _ _ _ _ hi (Sum.inl.inj hj) p
            | exact b.sameRead _ _ _ _ hi (Sum.inr.inj hj) p
            | cases hj
  sameWeight i i' j j' hi hj p:=by
    cases j <;> cases j' <;>
      first | exact a.sameWeight _ _ _ _ hi (Sum.inl.inj hj) p
            | exact b.sameWeight _ _ _ _ hi (Sum.inr.inj hj) p
            | cases hj

def row {A:ActualOldResolvedPath432 J I Read}{B:ActualOldResolvedPath432 K I Read}
    {l:I→X}{m:J→Y}{n:K→Z}
    (a:ActualOldResolvedExternalFiber432 A m l)(b:ActualOldResolvedExternalFiber432 B n l):
    ActualOldResolvedExternalFiber432 ⟨rowPath A.bank B.bank,A.reads.row B.reads⟩ (Sum.map m n) l:=
  ((a.transpose).col (b.transpose)).transpose

def anti {A:ActualOldResolvedPath432 I I Read}{l:I→X}
    (a:ActualOldResolvedExternalFiber432 A l l):
    ActualOldResolvedExternalFiber432 ⟨antiPath A.bank,A.reads.anti⟩ l l:=
  (a.scale (1/2)).add (a.transpose.scale (-1/2))

/-- Original same-list versus mixed continued choice depends on
list tag, which is retained by physical geometry. -/
def continued {A:ActualOldResolvedPath432 I I Read}{l:I→X}
    (a:ActualOldResolvedExternalFiber432 A l l)
    (side:I→OriginalOffcapInheritedThreeListPair948.ActualList)
    (hs:∀i i',l i=l i'→side i=side i'):
    ActualOldResolvedExternalFiber432 ⟨continuedPath side A.bank,ActualPathReadRegistry432.continued side A.reads⟩ l l where
  shape i i' j j' hi hj:=by
    change (chooseSource side A.bank i j).Path i j≃(chooseSource side A.bank i' j').Path i' j'
    by_cases h:side i=side j
    · have h':side i'=side j':=(hs i i' hi).symm.trans (h.trans (hs j j' hj))
      simpa only [chooseSource,if_pos h,if_pos h'] using a.anti.shape i i' j j' hi hj
    · have h':side i'≠side j':=fun he=>h ((hs i i' hi).trans (he.trans (hs j j' hj).symm))
      simpa only [chooseSource,if_neg h,if_neg h'] using a.shape i i' j j' hi hj
  sameRead i i' j j' hi hj p:=by
    classical
    by_cases h:side i=side j
    · have h':side i'=side j':=(hs i i' hi).symm.trans (h.trans (hs j j' hj))
      simpa only [continuedPath,chooseSource,ActualPathReadRegistry432.continued,if_pos h,if_pos h'] using
        a.anti.sameRead i i' j j' hi hj p
    · have h':side i'≠side j':=fun he=>h ((hs i i' hi).trans (he.trans (hs j j' hj).symm))
      simpa only [continuedPath,chooseSource,ActualPathReadRegistry432.continued,if_neg h,if_neg h'] using
        a.sameRead i i' j j' hi hj p
  sameWeight i i' j j' hi hj p:=by
    classical
    by_cases h:side i=side j
    · have h':side i'=side j':=(hs i i' hi).symm.trans (h.trans (hs j j' hj))
      simpa only [continuedPath,chooseSource,if_pos h,if_pos h'] using
        a.anti.sameWeight i i' j j' hi hj p
    · have h':side i'≠side j':=fun he=>h ((hs i i' hi).trans (he.trans (hs j j' hj).symm))
      simpa only [continuedPath,chooseSource,if_neg h,if_neg h'] using
        a.sameWeight i i' j j' hi hj p

end ActualOldResolvedExternalFiber432
end
end Step17Source.Occupied.Marked
