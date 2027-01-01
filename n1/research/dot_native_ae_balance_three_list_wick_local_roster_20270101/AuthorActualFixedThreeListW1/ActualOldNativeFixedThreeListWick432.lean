import ActualOldNativeFixedPathWick432
import OriginalActualThreeListOpenPairPaths851

/-! Exact original three-list chronological O/C path construction on
fixed held primitive shapes. Every actual path occurrence, including
sum and product branch, is preserved across the held draw; no
reduction to a signed numerical matrix. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListOpenPairPaths851
  OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Z f c:Type}[Fintype f][Fintype c][DecidableEq f]
variable (Pplus J Pc Pminus P M Mc:ActualOldNativeHeldPathFamily432 Z f f)
variable (Ep:ActualOldNativeHeldPathFamily432 Z c f)(Eh:ActualOldNativeHeldPathFamily432 Z f c)

def actualOldNativeFixedOpenPath432:ActualOldNativeHeldPathFamily432 Z (ActualSlots f) (SignedSlot c) where
  shape:=actualOpenPath Pplus.shape J.shape Pc.shape Pminus.shape P.shape Ep.shape Eh.shape
  coeff:=fun z=>(actualOpenPath (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (Ep.at z) (Eh.at z)).coef


def actualOldNativePathWeightPack432 {R S:Type} (A:PathMatrix R S)(i:R)(j:S):Σ T:Type,T→ℝ:=
  ⟨A.Path i j,A.weight i j⟩

theorem actualOldNativePathWeightCast432 (a b:Σ T:Type,T→ℝ)(e:a=b)(p:a.1):
    a.2 p=b.2 (cast (congrArg Sigma.fst e) p):=by
  cases e
  rfl

theorem actualOldNativeFixedPairPathPack432(z:Z)(i j:ActualSlots f):
    actualOldNativePathWeightPack432
      (actualContinuedPairPath Pplus.shape J.shape Pc.shape Pminus.shape P.shape M.shape Mc.shape) i j=
    actualOldNativePathWeightPack432
      (actualContinuedPairPath (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (M.at z) (Mc.at z)) i j:=by
  change actualOldNativePathWeightPack432 (chooseSource actualSide
    (orderedPath (OriginalActualThreeListPhysicalPaths851.actualRemovalPath Pminus.shape P.shape) M.shape Mc.shape
      (OriginalActualThreeListPhysicalPaths851.actualCreationPath Pplus.shape J.shape Pc.shape)) i j) i j =
    actualOldNativePathWeightPack432 (chooseSource actualSide
      (orderedPath (OriginalActualThreeListPhysicalPaths851.actualRemovalPath (Pminus.at z) (P.at z)) (M.at z) (Mc.at z)
        (OriginalActualThreeListPhysicalPaths851.actualCreationPath (Pplus.at z) (J.at z) (Pc.at z))) i j) i j
  by_cases h:actualSide i=actualSide j
  · rw [chooseSource,if_pos h,chooseSource,if_pos h]
    rfl
  · rw [chooseSource,if_neg h,chooseSource,if_neg h]
    rfl

theorem actualOldNativeFixedPairPathShape432(z:Z)(i j:ActualSlots f):
    (actualContinuedPairPath Pplus.shape J.shape Pc.shape Pminus.shape P.shape M.shape Mc.shape).Path i j=
    (actualContinuedPairPath (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (M.at z) (Mc.at z)).Path i j:=
  congrArg Sigma.fst (actualOldNativeFixedPairPathPack432 Pplus J Pc Pminus P M Mc z i j)

def actualOldNativeFixedPairPath432:ActualOldNativeHeldPathFamily432 Z (ActualSlots f) (ActualSlots f) where
  shape:=actualContinuedPairPath Pplus.shape J.shape Pc.shape Pminus.shape P.shape M.shape Mc.shape
  coeff:=fun z i j p=>(actualContinuedPairPath (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (M.at z) (Mc.at z)).coef i j
    (cast (actualOldNativeFixedPairPathShape432 Pplus J Pc Pminus P M Mc z i j) p)

theorem actualOldNativeFixedOpenPathAt432(z:Z):
    (actualOldNativeFixedOpenPath432 Pplus J Pc Pminus P Ep Eh).at z=
      actualOpenPath (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (Ep.at z) (Eh.at z):=by
  rfl


theorem actualOldNativeFixedPairPathPrice432(z:Z)(i j:ActualSlots f):
    absPrice ((actualOldNativeFixedPairPath432 Pplus J Pc Pminus P M Mc).at z) i j=
      absPrice (actualContinuedPairPath (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (M.at z) (Mc.at z)) i j:=by
  classical
  let A:=actualContinuedPairPath Pplus.shape J.shape Pc.shape Pminus.shape P.shape M.shape Mc.shape
  let B:=actualContinuedPairPath (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (M.at z) (Mc.at z)
  let e:A.Path i j≃B.Path i j:=Equiv.cast (actualOldNativeFixedPairPathShape432 Pplus J Pc Pminus P M Mc z i j)
  letI:Fintype (A.Path i j):=A.finite i j
  letI:Fintype (B.Path i j):=B.finite i j
  change (∑p:A.Path i j,‖B.coef i j (e p)‖*A.weight i j p)=∑p:B.Path i j,‖B.coef i j p‖*B.weight i j p
  apply Fintype.sum_equiv e
  intro p
  congr 1
  exact actualOldNativePathWeightCast432 _ _
    (actualOldNativeFixedPairPathPack432 Pplus J Pc Pminus P M Mc z i j) p



variable [LinearOrder (SignedSlot c)]
variable {n:ℕ}(key:Fin n↪ActualSlots f)

local instance (i:Fin n):Fintype (ActualOldNativeOpenOccurrence432 key
    (actualOldNativeFixedOpenPath432 Pplus J Pc Pminus P Ep Eh) i):=by
  let O:=actualOldNativeFixedOpenPath432 Pplus J Pc Pminus P Ep Eh
  letI:∀o:SignedSlot c,Fintype (O.shape.Path (key i) o):=fun o=>O.shape.finite (key i) o
  infer_instance
local instance (i:Fin n)(j:ActualSlots f):Fintype (ActualOldNativePairOccurrence432 key
    (actualOldNativeFixedPairPath432 Pplus J Pc Pminus P M Mc) i j):=
  (actualOldNativeFixedPairPath432 Pplus J Pc Pminus P M Mc).shape.finite (key i) j

def actualOldNativeFixedThreeListWick432(out:Finset (SignedSlot c))(h:ℝ)(scalar:Z→ℂ):=
  actualOldNativeFixedPathWick432 key
    (actualOldNativeFixedOpenPath432 Pplus J Pc Pminus P Ep Eh)
    (actualOldNativeFixedPairPath432 Pplus J Pc Pminus P M Mc) out h scalar

theorem actualOldNativeFixedThreeListWickBound432(out:Finset (SignedSlot c))(h:ℝ)(scalar:Z→ℂ)
    (rare:Z→Prop)(z:Z)(rp rm sj p e b scalarCap:ℝ)
    (hh:0<h)(hb:0<b)(hs:0≤scalarCap)
    (hrp:0≤rp)(hrm:0≤rm)(hsj:0≤sj)(hp:0≤p)(he:0≤e)
    (hPplus:PathBoth (Pplus.at z) rp)(hPminus:PathBoth (Pminus.at z) rm)
    (hJ:PathBoth (J.at z) sj)(hP:PathBoth (P.at z) p)(hPc:PathBoth (Pc.at z) p)
    (hEp:PathRow (transposePath (Ep.at z)) e)(hEh:PathRow (Eh.at z) e)
    (hM:PathBoth (M.at z) b)(hMc:PathBoth (Mc.at z) b)
    (hOw:∀i j p,1≤(actualOldNativeFixedOpenPath432 Pplus J Pc Pminus P Ep Eh).shape.weight i j p)
    (hCw:∀i j p,1≤(actualOldNativeFixedPairPath432 Pplus J Pc Pminus P M Mc).shape.weight i j p)
    (hscalar:‖scalar z‖≤scalarCap):
    ‖actualClippedWickValue (actualOldNativeFixedThreeListWick432 Pplus J Pc Pminus P M Mc Ep Eh key out h scalar)
      rare z‖≤scalarCap*(((rp*sj+(p+1))*e+(rm+(p+1))*e)+
        2*(Real.sqrt (2*(2*(rm+(p+1))*b*(rp*sj+(p+1))))/h))^n:=by
  have hB:0<2*(2*(rm+(p+1))*b*(rp*sj+(p+1))):=by positivity
  apply actualOldNativeFixedPathWickBound432 _ _ _ out h scalar rare z _ _ scalarCap hh hB hs
    (by positivity) _ _ hOw hCw hscalar
  · rw [actualOldNativeFixedOpenPathAt432]
    exact actualOpenPath_row _ _ _ _ _ _ _ rp rm sj p e hrp hrm hsj hp he
      hPplus hPminus hJ hP hPc hEp hEh
  · intro i
    simp_rw [actualOldNativeFixedPairPathPrice432]
    exact (actualPairPathBoth _ _ _ _ _ _ _ rp rm sj p b hrp hrm hsj hp hb.le
      hPplus hPminus hJ hP hPc hM hMc).1 i
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeFixedOpenPathAt432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeFixedPairPathShape432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeFixedPairPathPrice432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeFixedThreeListWick432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeFixedThreeListWickBound432
