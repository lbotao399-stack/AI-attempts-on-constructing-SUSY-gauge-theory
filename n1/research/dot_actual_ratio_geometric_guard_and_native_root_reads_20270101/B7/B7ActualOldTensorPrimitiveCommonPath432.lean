import B7ActualOldTensorCommonGeometricKeep432
import B7ActualOldHistorySymSharpWickExternalFiber432

/-! Literal common geometric finite primitive: choose a finite
geometric keep per physical endpoint fiber, resolve the exact
actual spin/color tensor entry only after retaining that path.
The original finite color keep is the image under the real path
shape; exact bijection, not a different numerical truncation.
Source-only. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
noncomputable section
variable {I J X Y Read:Type}
variable (A:ActualCountableColorPath I J Read)(l:I→X)(m:J→Y)
variable (a:ActualOldColorPathExternalFiber432 A l m)
variable (rootL:X→I)(rootR:Y→J)
variable (hL:∀x,l (rootL x)=x)(hR:∀y,m (rootR y)=y)
variable (K:∀x y,Finset (A.Path (rootL x) (rootR y)))

def actualOldCommonTensorSourceKeep432(i:I)(j:J):Finset (A.Path i j):=
  (K (l i) (m j)).map
    (actualOldTensorGeometryAt432 A l m a rootL rootR hL hR i j).toEmbedding

def actualOldTensorGeometryKeepEquiv432(i:I)(j:J):
    K (l i) (m j)≃actualOldCommonTensorSourceKeep432 A l m a rootL rootR hL hR K i j where
  toFun p:=⟨actualOldTensorGeometryAt432 A l m a rootL rootR hL hR i j p.val,
    Finset.mem_map.mpr ⟨p.val,p.property,rfl⟩⟩
  invFun q:=⟨(actualOldTensorGeometryAt432 A l m a rootL rootR hL hR i j).symm q.val,by
    rcases Finset.mem_map.mp q.property with ⟨p,hp,he⟩
    simpa [←he] using hp⟩
  left_inv p:=Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv q:=Subtype.ext (Equiv.apply_symm_apply _ _)

def actualOldCommonTensorPathMatrix432:PathMatrix (I×Fin 3) (J×Fin 3) where
  Path i j:=K (l i.1) (m j.1)
  finite _ _:=by classical infer_instance
  coef i j p:=A.coeff i.1 j.1
    (actualOldTensorGeometryAt432 A l m a rootL rootR hL hR i.1 j.1 p.val) i.2 j.2
  weight i j p:=A.weight (rootL (l i.1)) (rootR (m j.1)) p.val
  weight_nonneg i j p:=A.weight_nonneg _ _ p.val

def actualOldCommonTensorPathReads432:
    ActualPathReadRegistry432
      (actualOldCommonTensorPathMatrix432 A l m a rootL rootR hL hR K) Read:=
  fun i j p=>A.reads (rootL (l i.1)) (rootR (m j.1)) p.val

/-- Each literal actual old finite source keep after genuine
shape pullback is the SAME selected path with exact coefficient,
read list and weight. No zero-test or root weight alteration. -/
theorem actualOldCommonTensorPathCoeff432(i:I×Fin 3)(j:J×Fin 3)
    (p:K (l i.1) (m j.1)):
    (actualOldCommonTensorPathMatrix432 A l m a rootL rootR hL hR K).coef i j p=
      (actualFiniteColorPathMatrix432 A
        (actualOldCommonTensorSourceKeep432 A l m a rootL rootR hL hR K)).coef i j
        (actualOldTensorGeometryKeepEquiv432 A l m a rootL rootR hL hR K i.1 j.1 p):=rfl

theorem actualOldCommonTensorPathRead432(i:I×Fin 3)(j:J×Fin 3)
    (p:K (l i.1) (m j.1)):
    actualOldCommonTensorPathReads432 A l m a rootL rootR hL hR K i j p=
      actualFiniteColorPathReads432 A
        (actualOldCommonTensorSourceKeep432 A l m a rootL rootR hL hR K) i j
        (actualOldTensorGeometryKeepEquiv432 A l m a rootL rootR hL hR K i.1 j.1 p):=
  a.sameRead (rootL (l i.1)) i.1 (rootR (m j.1)) j.1 (hL _) (hR _) p.val

theorem actualOldCommonTensorPathWeight432(i:I×Fin 3)(j:J×Fin 3)
    (p:K (l i.1) (m j.1)):
    (actualOldCommonTensorPathMatrix432 A l m a rootL rootR hL hR K).weight i j p=
      (actualFiniteColorPathMatrix432 A
        (actualOldCommonTensorSourceKeep432 A l m a rootL rootR hL hR K)).weight i j
        (actualOldTensorGeometryKeepEquiv432 A l m a rootL rootR hL hR K i.1 j.1 p):=
  a.sameWeight (rootL (l i.1)) i.1 (rootR (m j.1)) j.1 (hL _) (hR _) p.val

end
end Step17Source.Occupied.Marked
