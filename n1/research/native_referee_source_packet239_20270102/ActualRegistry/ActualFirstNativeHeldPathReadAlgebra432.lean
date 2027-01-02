import ActualFirstNativeHeldFixedPathReadEq432
import ActualThreeListAssignmentReadRegistry432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedComponentIntegrated851 OriginalActualCompletePathMatrix948
  OriginalActualThreeListPhysicalPaths851 OriginalActualThreeListOpenPairPaths851
noncomputable section
set_option quotPrecheck false
variable {Z I J K Read:Type}
namespace ActualFirstNativeHeldPathOps432
def readZero432 : ActualOldNativeHeldPathFamily432 Z I J:=
  ⟨zeroPath,fun _=>zeroPath.coef⟩
def readOne432 [Fintype I][DecidableEq I] : ActualOldNativeHeldPathFamily432 Z I I:=
  ⟨unitPath,fun _=>unitPath.coef⟩
def readMul432 [Fintype J](A:ActualOldNativeHeldPathFamily432 Z I J)(B:ActualOldNativeHeldPathFamily432 Z J K):
    ActualOldNativeHeldPathFamily432 Z I K:=
  ⟨mulPath A.shape B.shape,fun z i j p=>A.coeff z i p.1 p.2.1*B.coeff z p.1 j p.2.2⟩
def readTranspose432(A:ActualOldNativeHeldPathFamily432 Z I J):ActualOldNativeHeldPathFamily432 Z J I:=
  ⟨transposePath A.shape,fun z j i p=>A.coeff z i j p⟩
def readAdj432(A:ActualOldNativeHeldPathFamily432 Z I J):ActualOldNativeHeldPathFamily432 Z J I:=
  ⟨adjPath A.shape,fun z j i p=>star (A.coeff z i j p)⟩
def readAdd432(A B:ActualOldNativeHeldPathFamily432 Z I J):ActualOldNativeHeldPathFamily432 Z I J:=
  ⟨addPath A.shape B.shape,fun z i j=>Sum.elim (A.coeff z i j) (B.coeff z i j)⟩
def readScale432(t:ℂ)(A:ActualOldNativeHeldPathFamily432 Z I J):ActualOldNativeHeldPathFamily432 Z I J:=
  ⟨scalePath t A.shape,fun z i j p=>t*A.coeff z i j p⟩
def readCol432(A:ActualOldNativeHeldPathFamily432 Z I J)(B:ActualOldNativeHeldPathFamily432 Z I K):
    ActualOldNativeHeldPathFamily432 Z I (J⊕K) where
  shape:=colPath A.shape B.shape
  coeff z i j:=by cases j with
    | inl j=>exact A.coeff z i j
    | inr k=>exact B.coeff z i k
def readRow432(A:ActualOldNativeHeldPathFamily432 Z J I)(B:ActualOldNativeHeldPathFamily432 Z K I):
    ActualOldNativeHeldPathFamily432 Z (J⊕K) I:=
  readTranspose432 (readCol432 (readTranspose432 A) (readTranspose432 B))
end ActualFirstNativeHeldPathOps432
open ActualFirstNativeHeldPathOps432
namespace ActualFirstNativeHeldPathReadEq432
variable {x y:Z}{agree:Read→Prop}
theorem zero:ActualFirstNativeHeldPathReadEq432
    (readZero432 (Z:=Z) (I:=I) (J:=J)) (ActualPathReadRegistry432.zero (Read:=Read)) x y agree:=
  fun _ _ _ _=>rfl
theorem one [Fintype I][DecidableEq I]:ActualFirstNativeHeldPathReadEq432
    (readOne432 (Z:=Z) (I:=I)) (ActualPathReadRegistry432.one (Read:=Read)) x y agree:=
  fun _ _ _ _=>rfl
theorem mul [Fintype J]{A:ActualOldNativeHeldPathFamily432 Z I J}{B:ActualOldNativeHeldPathFamily432 Z J K}
    {r:ActualPathReadRegistry432 A.shape Read}{s:ActualPathReadRegistry432 B.shape Read}
    (hA:ActualFirstNativeHeldPathReadEq432 A r x y agree)(hB:ActualFirstNativeHeldPathReadEq432 B s x y agree):
    ActualFirstNativeHeldPathReadEq432 (readMul432 A B) (r.mul s) x y agree:=by
  intro i j p hp
  change A.coeff x i p.1 p.2.1*B.coeff x p.1 j p.2.2=A.coeff y i p.1 p.2.1*B.coeff y p.1 j p.2.2
  rw [hA i p.1 p.2.1 (fun t ht=>hp t (List.mem_append_left _ ht)),
      hB p.1 j p.2.2 (fun t ht=>hp t (List.mem_append_right _ ht))]
theorem transpose {A:ActualOldNativeHeldPathFamily432 Z I J}{r:ActualPathReadRegistry432 A.shape Read}
    (h:ActualFirstNativeHeldPathReadEq432 A r x y agree):
    ActualFirstNativeHeldPathReadEq432 (readTranspose432 A) r.transpose x y agree:=fun i j p hp=>h j i p hp
theorem adj {A:ActualOldNativeHeldPathFamily432 Z I J}{r:ActualPathReadRegistry432 A.shape Read}
    (h:ActualFirstNativeHeldPathReadEq432 A r x y agree):
    ActualFirstNativeHeldPathReadEq432 (readAdj432 A) r.adj x y agree:=fun i j p hp=>congrArg star (h j i p hp)
theorem add {A B:ActualOldNativeHeldPathFamily432 Z I J}
    {r:ActualPathReadRegistry432 A.shape Read}{s:ActualPathReadRegistry432 B.shape Read}
    (hA:ActualFirstNativeHeldPathReadEq432 A r x y agree)(hB:ActualFirstNativeHeldPathReadEq432 B s x y agree):
    ActualFirstNativeHeldPathReadEq432 (readAdd432 A B) (r.add s) x y agree:=by
  intro i j p hp
  cases p with
  | inl p=>exact hA i j p hp
  | inr p=>exact hB i j p hp
theorem scale(t:ℂ){A:ActualOldNativeHeldPathFamily432 Z I J}{r:ActualPathReadRegistry432 A.shape Read}
    (h:ActualFirstNativeHeldPathReadEq432 A r x y agree):
    ActualFirstNativeHeldPathReadEq432 (readScale432 t A) (r.scale t) x y agree:=
  fun i j p hp=>congrArg (fun z=>t*z) (h i j p hp)
theorem col {A:ActualOldNativeHeldPathFamily432 Z I J}{B:ActualOldNativeHeldPathFamily432 Z I K}
    {r:ActualPathReadRegistry432 A.shape Read}{s:ActualPathReadRegistry432 B.shape Read}
    (hA:ActualFirstNativeHeldPathReadEq432 A r x y agree)(hB:ActualFirstNativeHeldPathReadEq432 B s x y agree):
    ActualFirstNativeHeldPathReadEq432 (readCol432 A B) (r.col s) x y agree:=by
  intro i j p hp
  cases j with
  | inl j=>exact hA i j p hp
  | inr j=>exact hB i j p hp
theorem row {A:ActualOldNativeHeldPathFamily432 Z J I}{B:ActualOldNativeHeldPathFamily432 Z K I}
    {r:ActualPathReadRegistry432 A.shape Read}{s:ActualPathReadRegistry432 B.shape Read}
    (hA:ActualFirstNativeHeldPathReadEq432 A r x y agree)(hB:ActualFirstNativeHeldPathReadEq432 B s x y agree):
    ActualFirstNativeHeldPathReadEq432 (readRow432 A B) (r.row s) x y agree:=
  ((hA.transpose).col hB.transpose).transpose
end ActualFirstNativeHeldPathReadEq432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualFirstNativeHeldPathReadEq432.mul
#print axioms Step17Source.Occupied.Marked.ActualFirstNativeHeldPathReadEq432.add
#print axioms Step17Source.Occupied.Marked.ActualFirstNativeHeldPathReadEq432.row
