import ActualOldSharedProtectedSiteGeometryCoreUnified432
import ActualOldNativeSelectedPatchCapsRebound432

/-! Original old same protected site table has ONE common lift
roster across all bonds. Actual D record site/pair route maxima
therefore independent of b, no volume supremum or arbitrary
independent per-bond radius premise. True physical stage period
and minimizing table remain their original receipts. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualRepairCompatiblePair851
noncomputable section
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
def actualOldSharedSiteRadius432:ℕ:=
  L+(Finset.univ.sup (fun x:I=>(canonicalRoute (T.lift x)).length))+
    (Finset.univ.sup (fun p:I×I×FrameOrder=>
      (actualOrderedLiftRoute p.2.2 (T.lift p.2.1-T.lift p.1)).length))+4*(L-1)

theorem actualOldSharedSiteTreeCap432:4*(L-1)≤actualOldSharedSiteRadius432 N M L J T:=by
  unfold actualOldSharedSiteRadius432
  omega

theorem actualOldSharedSiteRecordRadiusEq432(hL:0<L)(hNM:N.val=L*M.val)(b:Link M.val):
    actualOldRecordTreePatchRadius432 (actualFirstSharedSiteBondRecord432 N M L J T hL hNM b)=
      actualOldSharedSiteRadius432 N M L J T:=rfl

theorem actualOldSharedSiteRecordRoots432(hL:0<L)(hNM:N.val=L*M.val):
    (∀b:Link M.val,(actualFirstSharedSiteBondRecord432 N M L J T hL hNM b).rootL=fineCenter L hL hNM b.1)∧
    (∀b:Link M.val,(actualFirstSharedSiteBondRecord432 N M L J T hL hNM b).rootR=fineCenter L hL hNM (advance b.1 b.2)):=by
  constructor <;> intro b <;> rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldSharedSiteRecordRadiusEq432
#print axioms Step17Source.Occupied.Marked.actualOldSharedSiteRecordRoots432
