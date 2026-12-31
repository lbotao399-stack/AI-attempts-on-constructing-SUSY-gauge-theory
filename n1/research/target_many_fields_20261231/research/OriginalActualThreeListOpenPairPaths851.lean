import OriginalActualThreeListPhysicalPaths851
import Mathlib.Tactic

/-! Original Determinant(6),(7) and Curvature's true fine-end row.
The open path is the disjoint particle/hole output roster. The smaller
fine-end row cap is used in the correct orientation, rather than
paying the reverse coarse L^4 count at each fine letter. The internal
pair path is the exact ordered three-list continuation. -/
namespace OriginalActualThreeListOpenPairPaths851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
 OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
open scoped BigOperators Matrix
noncomputable section
variable {f c:Type}[Fintype f][Fintype c][DecidableEq f]

def actualOpenPath (Pplus J Pc Pminus P:PathMatrix f f)(Ep:PathMatrix c f)(Eh:PathMatrix f c):
    PathMatrix (ActualSlots f) (SignedSlot c):=
  colPath (transposePath (mulPath Ep (actualCreationPath Pplus J Pc)))
    (mulPath (actualRemovalPath Pminus P) Eh)

def actualContinuedPairPath (Pplus J Pc Pminus P M Mc:PathMatrix f f):
    PathMatrix (ActualSlots f) (ActualSlots f):=
  continuedPath actualSide (orderedPath (actualRemovalPath Pminus P) M Mc (actualCreationPath Pplus J Pc))

omit [Fintype c] in
theorem actualOpenPath_signed (Pplus J Pc Pminus P:PathMatrix f f)(Ep:PathMatrix c f)(Eh:PathMatrix f c)
    (hPc:signed Pc=1-signed P):signed (actualOpenPath Pplus J Pc Pminus P Ep Eh)=
    Matrix.fromCols ((signed Ep*actualCreation (signed Pplus) (signed J) (signed P))ᵀ)
      (actualRemoval (signed Pminus) (signed P)*signed Eh):=by
  simp only [actualOpenPath,colPath_signed,signed_transposePath,signed_mulPath,
    actualCreationPath_signed _ _ _ _ hPc,actualRemovalPath_signed]

omit [Fintype c] in
theorem actualPairPath_signed (Pplus J Pc Pminus P M Mc:PathMatrix f f)
    (hPc:signed Pc=1-signed P)(hMc:signed Mc=1-signed M)(i j:ActualSlots f):
    signed (actualContinuedPairPath Pplus J Pc Pminus P M Mc) i j=
      OriginalOffcapInheritedThreeListPair948.continuedPair actualSide
        (orderedContract (signed M) (actualCreation (signed Pplus) (signed J) (signed P))
          (actualRemoval (signed Pminus) (signed P))) i j:=by
  simp only [actualContinuedPairPath,continuedPath_signed,orderedPath_signed _ _ _ _ hMc,
    actualCreationPath_signed _ _ _ _ hPc,actualRemovalPath_signed]

theorem actualOpenPath_row (Pplus J Pc Pminus P:PathMatrix f f)(Ep:PathMatrix c f)(Eh:PathMatrix f c)
    (rp rm sj p e:ℝ)(hrp:0≤rp)(hrm:0≤rm)(hsj:0≤sj)(hp:0≤p)(he:0≤e)
    (hPplus:PathBoth Pplus rp)(hPminus:PathBoth Pminus rm)(hJ:PathBoth J sj)(hP:PathBoth P p)(hPc:PathBoth Pc p)
    (hEp:PathRow (transposePath Ep) e)(hEh:PathRow Eh e):
    PathRow (actualOpenPath Pplus J Pc Pminus P Ep Eh) ((rp*sj+(p+1))*e+(rm+(p+1))*e):=by
  have hX:=actualCreationPathBoth Pplus J Pc rp sj p hrp hsj hp hPplus hJ hPc
  have hY:=actualRemovalPathBoth Pminus P rm p hrm hp hPminus hP
  intro i
  rw [actualOpenPath,colPath_price,Fintype.sum_sum_type]
  simp only [Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr]
  have h1:=pathRow_mul (transposePath (actualCreationPath Pplus J Pc)) (transposePath Ep) (rp*sj+(p+1)) e he hX.2 hEp i
  have h2:=pathRow_mul (actualRemovalPath Pminus P) Eh (rm+(p+1)) e he hY.1 hEh i
  rw [absPrice_mulPath,absPrice_transposePath,absPrice_transposePath,←Matrix.transpose_mul,←absPrice_mulPath,←absPrice_transposePath] at h1
  exact add_le_add h1 h2

omit [Fintype c] in
theorem actualPairPathBoth (Pplus J Pc Pminus P M Mc:PathMatrix f f)
    (rp rm sj p b:ℝ)(hrp:0≤rp)(hrm:0≤rm)(hsj:0≤sj)(hp:0≤p)(hb:0≤b)
    (hPplus:PathBoth Pplus rp)(hPminus:PathBoth Pminus rm)(hJ:PathBoth J sj)(hP:PathBoth P p)(hPc:PathBoth Pc p)
    (hM:PathBoth M b)(hMc:PathBoth Mc b):
    PathBoth (actualContinuedPairPath Pplus J Pc Pminus P M Mc) (2*(2*(rm+(p+1))*b*(rp*sj+(p+1)))):=by
  have hX:=actualCreationPathBoth Pplus J Pc rp sj p hrp hsj hp hPplus hJ hPc
  have hY:=actualRemovalPathBoth Pminus P rm p hrm hp hPminus hP
  exact continuedPathBoth actualSide _ _ (orderedPathBoth _ _ _ _ _ _ _ (by positivity) hb (by positivity) hY hM hMc hX)

end
end OriginalActualThreeListOpenPairPaths851
#print axioms OriginalActualThreeListOpenPairPaths851.actualOpenPath_signed
#print axioms OriginalActualThreeListOpenPairPaths851.actualPairPath_signed
#print axioms OriginalActualThreeListOpenPairPaths851.actualOpenPath_row
#print axioms OriginalActualThreeListOpenPairPaths851.actualPairPathBoth
