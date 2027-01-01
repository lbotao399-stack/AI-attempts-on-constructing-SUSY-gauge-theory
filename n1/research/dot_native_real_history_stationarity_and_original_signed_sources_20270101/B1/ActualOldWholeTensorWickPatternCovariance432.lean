import ActualOldLaterSelectedProvenanceDirectRead432
import ActualOldWholeSiteTensorDecorationResolution432

/-! Complete whole geometric tensor pattern: actual exterior
output algebra, scalar ordered contraction product, ordered
open letter product, same postgraph and divisor. Semilinear
map on this actual algebra, not a spin-coordinate permutation.
The literal original tensor kernel/geometry and signed
coordinate expansion equality remain source receipts. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open Step17Source.Occupied.HardTwo
noncomputable section
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Ext"=>OldInheritedExt432 M.val
variable (σ:ℂ→+*ℂ)(Φ:Ext→+*Ext)
variable (hs:∀(c:ℂ)(X:Ext),Φ(c•X)=σ c•Φ X)

/-- Fixed actual original structural pattern. Each pair value
is the actual contraction on its whole geometric block and
each open value is the corresponding degree-one exterior
letter/vector. The real sign is the original matching sign
for the fixed actual tensor ordering. -/
def actualOldWholeTensorWickPatternRead432
    (sgn:ℂ)(pair:List ℂ)(opened:List Ext):Ext:=
  (sgn*pair.prod) • opened.prod

theorem actualOldWholeTensorWickPattern_move432
    (sgn:ℂ)(pair:List ℂ)(opened:List Ext):
    Φ(actualOldWholeTensorWickPatternRead432 sgn pair opened)=
      actualOldWholeTensorWickPatternRead432 (σ sgn) (pair.map σ) (opened.map Φ):=by
  unfold actualOldWholeTensorWickPatternRead432
  rw [hs,map_mul,map_list_prod,map_list_prod]

/-- A complete finite whole tensor pattern roster, preserving
the original actual order and repeated path labels. A
bijection/ordered transport of the physical pattern roster
must be supplied by its actual geometric source. -/
structure ActualOldWholeTensorWickPattern432 where
  sign:ℂ
  paired:List ℂ
  opened:List Ext

def actualOldWholeTensorWickPatternValue432(p:ActualOldWholeTensorWickPattern432 (M:=M)):Ext:=
  actualOldWholeTensorWickPatternRead432 p.sign p.paired p.opened

def actualOldWholeTensorWickPatternPush432(p:ActualOldWholeTensorWickPattern432 (M:=M)):
    ActualOldWholeTensorWickPattern432 (M:=M) where
  sign:=σ p.sign
  paired:=p.paired.map σ
  opened:=p.opened.map Φ

theorem actualOldWholeTensorWickPatternList_move432
    (ps:List (ActualOldWholeTensorWickPattern432 (M:=M))):
    Φ((ps.map actualOldWholeTensorWickPatternValue432).sum)=
      ((ps.map (actualOldWholeTensorWickPatternPush432 σ Φ)).map
        actualOldWholeTensorWickPatternValue432).sum:=by
  induction ps with
  | nil=>simp
  | cons p ps ih=>
    simp only [List.map_cons,List.sum_cons,map_add,ih]
    congr 1
    exact actualOldWholeTensorWickPattern_move432 σ Φ hs p.sign p.paired p.opened

/-- Actual graph exterior product and true scalar divisor
once. No extra normalization or Gaussian factor occurs in
this algebraic transformation of the complete signed read. -/
theorem actualOldWholeTensorWickPost_move432
    (prefactor:ℂ)(V:Ext)(ps:List (ActualOldWholeTensorWickPattern432 (M:=M))):
    Φ(prefactor • (V*(ps.map actualOldWholeTensorWickPatternValue432).sum))=
      (σ prefactor) • (Φ V*
        ((ps.map (actualOldWholeTensorWickPatternPush432 σ Φ)).map
          actualOldWholeTensorWickPatternValue432).sum):=by
  rw [hs,map_mul,actualOldWholeTensorWickPatternList_move432 σ Φ hs]

end
end Step17Source.Occupied.Marked
