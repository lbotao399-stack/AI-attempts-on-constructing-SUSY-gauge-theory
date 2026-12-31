import ActualCompoundSelectedRowsWindows432
import ActualFirstHeldPhysicalCoordinatesCore432
import Step05ActualFirstCompoundCopy432

/-! Exact first selected Windows/Rows transport Paper physical raw
FineCol to native stored raw Link×color, same site cut. Every inactive
column and every row remains. Construct the held chart with the
original copied Ubar before selecting and evaluating numerical
rows. Native proof replay separately required. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
variable {N M:ℕ+}
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

/-- Exact physical raw cut, no extra shift for a col. -/
def actualFirstFineNativeCol432 (cutF:Paper.Lattice (N*2)):
    FineCol N ≃ Link (N*2).val×Fin 3 where
  toFun q:=(((siteEquiv (N*2) cutF).symm q.1.1,q.1.2),q.2)
  invFun q:=((siteEquiv (N*2) cutF q.1.1,q.1.2),q.2)
  left_inv q:=by rcases q with ⟨⟨x,j⟩,c⟩; simp
  right_inv q:=by rcases q with ⟨⟨x,j⟩,c⟩; simp

variable {I R:Type}[Fintype I][DecidableEq I][Fintype R]

/-- SAME active-index I; each physical actual patch transported by
the literal bijection, including all inactive completion columns. -/
def actualFirstNativeWindows432 (cutF:Paper.Lattice (N*2))
    (w:Windows I (FineCol N)):Windows I (Link (N*2).val×Fin 3) where
  loc:=w.loc.trans (actualFirstFineNativeCol432 cutF).toEmbedding
  active:=w.active.map (actualFirstFineNativeCol432 cutF).toEmbedding
  patch i:=(w.patch i).map (actualFirstFineNativeCol432 cutF).toEmbedding
  center i:=Finset.mem_map.mpr ⟨w.loc i,w.center i,rfl⟩
  live i:=Finset.mem_map.mpr ⟨w.loc i,w.live i,rfl⟩

/-- Raw same weighted row and frozen offset, no new summation. -/
def actualFirstNativeRows432 (cutF:Paper.Lattice (N*2))
    (A:Rows (FineCol N) R):Rows (Link (N*2).val×Fin 3) R where
  L r q:=A.L r ((actualFirstFineNativeCol432 cutF).symm q)
  f:=A.f

theorem actualFirstNativeCoeff432 (cutF:Paper.Lattice (N*2))
    (w:Windows I (FineCol N))(A:Rows (FineCol N) R)(r:R)(q:FineCol N):
    (actualFirstNativeWindows432 cutF w).coeff (actualFirstNativeRows432 cutF A) r
      (actualFirstFineNativeCol432 cutF q)=w.coeff A r q:=by
  classical
  simp [Windows.coeff,actualFirstNativeWindows432,actualFirstNativeRows432]

/-- Exact patch relabeling, not an enlarged patch. -/
def actualFirstPatchNativeEquiv432 (cutF:Paper.Lattice (N*2))
    (w:Windows I (FineCol N))(i:I):
    w.patch i ≃ (actualFirstNativeWindows432 cutF w).patch i where
  toFun q:=⟨actualFirstFineNativeCol432 cutF q,
    Finset.mem_map.mpr ⟨q.val,q.property,rfl⟩⟩
  invFun q:=⟨(actualFirstFineNativeCol432 cutF).symm q,by
    have h:=Finset.mem_map.mp q.property
    rcases h with ⟨x,hx,he⟩
    rw [←he,Equiv.symm_apply_apply]; exact hx⟩
  left_inv q:=Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv q:=Subtype.ext (Equiv.apply_symm_apply _ _)

theorem actualFirstNativeGramEntry432 (cutF:Paper.Lattice (N*2))
    (w:Windows I (FineCol N))(A:Rows (FineCol N) R)(i:I)(q q':w.patch i):
    (actualFirstNativeWindows432 cutF w).gram (actualFirstNativeRows432 cutF A) i
      (actualFirstPatchNativeEquiv432 cutF w i q)
      (actualFirstPatchNativeEquiv432 cutF w i q')=w.gram A i q q':=by
  classical
  simp [Windows.gram,actualFirstPatchNativeEquiv432,actualFirstNativeWindows432,
    actualFirstNativeCoeff432]

theorem actualFirstNativeSourceEntry432 (cutF:Paper.Lattice (N*2))
    (w:Windows I (FineCol N))(A:Rows (FineCol N) R)(i:I)(q:w.patch i):
    (actualFirstNativeWindows432 cutF w).source (actualFirstNativeRows432 cutF A) i
      (actualFirstPatchNativeEquiv432 cutF w i q)=w.source A i q:=by
  classical
  simp [Windows.source,actualFirstNativeRows432,actualFirstPatchNativeEquiv432,
    actualFirstNativeCoeff432]

/-- Physical held-coordinate constructor from the actual selected
Paper-row/window bank. Original producer supplies w,rows on the
same actual nested Ubar (NOT already evaluated at another copied
field); actual frozen group shape and used/unused coordinates retained. -/
def actualFirstNativeHeldFromRegistered432
    (L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(W:Config M.val)
    (w:Windows I (FineCol N))(A:Rows (FineCol N) R)
    (used:Finset I)(UF:Config (N*2).val)(frozen:Link (N*2).val→Bool)
    (unused:I→ℝ)(y:ℝ)(hy:0<y):ActualFirstHeldPhysicalCoordinates N I R:=
  ⟨actualFirstNativeWindows432 cutF w,actualFirstNativeRows432 cutF A,used,
   actualFirstCompoundNativeCopy432 L cutF cutN W,UF,frozen,unused,y,hy,cutF⟩

theorem actualFirstNativeHeldCopyReceipt432
    (L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(W:Config M.val)
    (w:Windows I (FineCol N))(A:Rows (FineCol N) R)
    (used:Finset I)(UF:Config (N*2).val)(frozen:Link (N*2).val→Bool)
    (unused:I→ℝ)(y:ℝ)(hy:0<y):
    ActualFirstHeldCompoundCopyReceipt432 L
      (actualFirstNativeHeldFromRegistered432 L cutF cutN W w A used UF frozen unused y hy)
      cutN W:=rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeGramEntry432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeSourceEntry432
