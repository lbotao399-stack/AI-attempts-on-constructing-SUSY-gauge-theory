import OriginalActualPathMatrixWickRead851
import Mathlib.Tactic

/-! Final actual positive path matrix Wick coefficient on the literal
three-list arguments. Every primitive length weight ≥1; this property
is inherited by true path products/stacking, not separately supplied
for the final Wick table. -/
namespace XuGap.ActualThreeListCompleteWick851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
 OriginalActualThreeListOpenPairPaths851 OriginalActualThreeListArgumentMatrices948
 ActualPathMatrixWickRead851
open scoped BigOperators Matrix
noncomputable section
variable {l m n:Type}

def weightGEOne (A:PathMatrix l n):Prop:=∀i j p,1≤A.weight i j p

theorem weightGEOne_mul [Fintype m](A:PathMatrix l m)(B:PathMatrix m n)(ha:weightGEOne A)(hb:weightGEOne B):
    weightGEOne (mulPath A B):=by
  intro i j p
  exact one_le_mul_of_one_le_of_one_le (ha _ _ p.2.1) (hb _ _ p.2.2)

theorem weightGEOne_add (A B:PathMatrix l n)(ha:weightGEOne A)(hb:weightGEOne B):weightGEOne (addPath A B):=by
  intro i j p; cases p with | inl p=>exact ha i j p | inr p=>exact hb i j p

theorem weightGEOne_transpose (A:PathMatrix l n)(ha:weightGEOne A):weightGEOne (transposePath A):=fun i j p=>ha j i p

theorem weightGEOne_adj (A:PathMatrix l n)(ha:weightGEOne A):weightGEOne (adjPath A):=fun i j p=>ha j i p

theorem weightGEOne_scale (z:ℂ)(A:PathMatrix l n)(ha:weightGEOne A):weightGEOne (scalePath z A):=ha

theorem weightGEOne_col (A:PathMatrix l m)(B:PathMatrix l n)(ha:weightGEOne A)(hb:weightGEOne B):weightGEOne (colPath A B):=by
  intro i j p; cases j with | inl j=>exact ha i j p | inr j=>exact hb i j p

theorem weightGEOne_row (A:PathMatrix m l)(B:PathMatrix n l)(ha:weightGEOne A)(hb:weightGEOne B):weightGEOne (rowPath A B):=
  weightGEOne_transpose _ (weightGEOne_col _ _ (weightGEOne_transpose _ ha) (weightGEOne_transpose _ hb))

theorem weightGEOne_zero : weightGEOne (zeroPath : PathMatrix l n):=fun _ _ p=>p.elim

theorem weightGEOne_unit [DecidableEq n]:weightGEOne (unitPath:PathMatrix n n):=fun _ _ _=>le_rfl

theorem weightGEOne_anti (A:PathMatrix n n)(ha:weightGEOne A):weightGEOne (antiPath A):=
  weightGEOne_add _ _ (weightGEOne_scale _ _ ha) (weightGEOne_scale _ _ (weightGEOne_transpose _ ha))

theorem weightGEOne_continued (side:n→OriginalOffcapInheritedThreeListPair948.ActualList)(A:PathMatrix n n)
    (ha:weightGEOne A):weightGEOne (continuedPath side A):=by
  intro i j
  change ∀p:(chooseSource side A i j).Path i j,1≤(chooseSource side A i j).weight i j p
  by_cases h:side i=side j
  · rw [chooseSource,if_pos h]
    exact weightGEOne_anti A ha i j
  · rw [chooseSource,if_neg h]
    exact ha i j

variable {f c:Type}[Fintype f][Fintype c][DecidableEq f]

theorem actualCreationPathWeight (Pplus J Pc:PathMatrix f f)(hp:weightGEOne Pplus)(hj:weightGEOne J)(hc:weightGEOne Pc):
    weightGEOne (actualCreationPath Pplus J Pc):=
  weightGEOne_col _ _ (weightGEOne_transpose _ (weightGEOne_mul _ _ hp hj))
    (weightGEOne_col _ _ (weightGEOne_col _ _ hc weightGEOne_zero) (weightGEOne_col _ _ weightGEOne_unit weightGEOne_zero))

omit [Fintype f] in
theorem actualRemovalPathWeight (Pminus P:PathMatrix f f)(hm:weightGEOne Pminus)(hp:weightGEOne P):
    weightGEOne (actualRemovalPath Pminus P):=
  weightGEOne_row _ _ hm (weightGEOne_row _ _ (weightGEOne_row _ _ weightGEOne_zero (weightGEOne_adj _ hp))
    (weightGEOne_row _ _ weightGEOne_zero weightGEOne_unit))

omit [Fintype c] in
theorem actualOpenPathWeight (Pplus J Pc Pminus P:PathMatrix f f)(Ep:PathMatrix c f)(Eh:PathMatrix f c)
    (hp:weightGEOne Pplus)(hj:weightGEOne J)(hpc:weightGEOne Pc)(hm:weightGEOne Pminus)(hP:weightGEOne P)
    (hep:weightGEOne Ep)(heh:weightGEOne Eh):weightGEOne (actualOpenPath Pplus J Pc Pminus P Ep Eh):=
  weightGEOne_col _ _ (weightGEOne_transpose _ (weightGEOne_mul _ _ hep (actualCreationPathWeight _ _ _ hp hj hpc)))
    (weightGEOne_mul _ _ (actualRemovalPathWeight _ _ hm hP) heh)

theorem actualPairPathWeight (Pplus J Pc Pminus P M Mc:PathMatrix f f)
    (hp:weightGEOne Pplus)(hj:weightGEOne J)(hpc:weightGEOne Pc)(hm:weightGEOne Pminus)(hP:weightGEOne P)
    (hM:weightGEOne M)(hMc:weightGEOne Mc):weightGEOne (actualContinuedPairPath Pplus J Pc Pminus P M Mc):=
  weightGEOne_continued _ _ (weightGEOne_add _ _
    (weightGEOne_transpose _ (weightGEOne_mul _ _ (weightGEOne_mul _ _ (actualRemovalPathWeight _ _ hm hP) hM) (actualCreationPathWeight _ _ _ hp hj hpc)))
    (weightGEOne_mul _ _ (weightGEOne_mul _ _ (actualRemovalPathWeight _ _ hm hP) hMc) (actualCreationPathWeight _ _ _ hp hj hpc)))

/-- Actual complete path Wick read: hrow of the generated table is
calculated from primitive original Curvature/Ends path bounds. -/
theorem actualThreeListCompleteWick [LinearOrder (SignedSlot c)] {k:ℕ}(key:Fin k↪ActualSlots f)
    (Pplus J Pc Pminus P M Mc:PathMatrix f f)(Ep:PathMatrix c f)(Eh:PathMatrix f c)
    (rp rm sj p b e h:ℝ)(out:Finset (SignedSlot c))
    (hrp:0≤rp)(hrm:0≤rm)(hsj:0≤sj)(hp:0≤p)(hb:0<b)(he:0≤e)(hh:0<h)
    (hPplus:PathBoth Pplus rp)(hPminus:PathBoth Pminus rm)(hJ:PathBoth J sj)(hP:PathBoth P p)(hPc:PathBoth Pc p)
    (hM:PathBoth M b)(hMc:PathBoth Mc b)(hEp:PathRow (transposePath Ep) e)(hEh:PathRow Eh e)
    (wp:weightGEOne Pplus)(wj:weightGEOne J)(wpc:weightGEOne Pc)(wm:weightGEOne Pminus)(wP:weightGEOne P)
    (wM:weightGEOne M)(wMc:weightGEOne Mc)(wep:weightGEOne Ep)(weh:weightGEOne Eh):
    let x:=rp*sj+(p+1)
    let y:=rm+(p+1)
    ‖actualPathWickRead key (actualOpenPath Pplus J Pc Pminus P Ep Eh)
      (actualContinuedPairPath Pplus J Pc Pminus P M Mc) h out‖≤
      (x*e+y*e+2*(Real.sqrt (2*(2*y*b*x))/h))^k:=by
  dsimp
  apply actualPathWickRowBound
  · exact hh
  · positivity
  · exact actualOpenPath_row _ _ _ _ _ _ _ rp rm sj p e hrp hrm hsj hp he hPplus hPminus hJ hP hPc hEp hEh
  · exact (actualPairPathBoth _ _ _ _ _ _ _ rp rm sj p b hrp hrm hsj hp hb.le hPplus hPminus hJ hP hPc hM hMc).1
  · exact actualOpenPathWeight _ _ _ _ _ _ _ wp wj wpc wm wP wep weh
  · exact actualPairPathWeight _ _ _ _ _ _ _ wp wj wpc wm wP wM wMc

end
end XuGap.ActualThreeListCompleteWick851
#print axioms XuGap.ActualThreeListCompleteWick851.actualCreationPathWeight
#print axioms XuGap.ActualThreeListCompleteWick851.actualRemovalPathWeight
#print axioms XuGap.ActualThreeListCompleteWick851.actualOpenPathWeight
#print axioms XuGap.ActualThreeListCompleteWick851.actualPairPathWeight
#print axioms XuGap.ActualThreeListCompleteWick851.actualThreeListCompleteWick
