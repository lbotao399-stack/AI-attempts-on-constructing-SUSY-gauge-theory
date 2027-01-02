import ActualOldNativeFixedThreeListWick432
namespace XuGap.ActualGeneratedComponentIntegrated851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListOpenPairPaths851
  OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {Z f c:Type}[Fintype f][Fintype c][DecidableEq f]
variable (Pplus J Pc Pminus P M Mc:ActualOldNativeHeldPathFamily432 Z f f)
variable (Ep:ActualOldNativeHeldPathFamily432 Z c f)(Eh:ActualOldNativeHeldPathFamily432 Z f c)
variable (z:Z)(rp rm sj p e b:ℝ)

theorem actualOldNativeFixedThreeListOccurrenceRows432
    (hrp:0≤rp)(hrm:0≤rm)(hsj:0≤sj)(hp:0≤p)(he:0≤e)(hb:0≤b)
    (hPplus:PathBoth (Pplus.at z) rp)(hPminus:PathBoth (Pminus.at z) rm)
    (hJ:PathBoth (J.at z) sj)(hP:PathBoth (P.at z) p)(hPc:PathBoth (Pc.at z) p)
    (hEp:PathRow (transposePath (Ep.at z)) e)(hEh:PathRow (Eh.at z) e)
    (hM:PathBoth (M.at z) b)(hMc:PathBoth (Mc.at z) b):
    PathRow ((actualOldNativeFixedOpenPath432 Pplus J Pc Pminus P Ep Eh).at z)
      (((rp*sj+(p+1))*e+(rm+(p+1))*e)) ∧
    PathRow ((actualOldNativeFixedPairPath432 Pplus J Pc Pminus P M Mc).at z)
      (2*(2*(rm+(p+1))*b*(rp*sj+(p+1)))):=by
  constructor
  · rw [actualOldNativeFixedOpenPathAt432]
    exact actualOpenPath_row _ _ _ _ _ _ _ rp rm sj p e hrp hrm hsj hp he
      hPplus hPminus hJ hP hPc hEp hEh
  · intro i
    simp_rw [actualOldNativeFixedPairPathPrice432]
    exact (actualPairPathBoth _ _ _ _ _ _ _ rp rm sj p b hrp hrm hsj hp hb
      hPplus hPminus hJ hP hPc hM hMc).1 i

section Occurrence
variable {SK Out:Type}[Fintype SK][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪SK)
variable (O:ActualOldNativeHeldPathFamily432 Z SK Out)
variable (C:ActualOldNativeHeldPathFamily432 Z SK SK)
local instance (i:Fin n):Fintype (ActualOldNativeOpenOccurrence432 key O i):=by
  letI:∀o:Out,Fintype (O.shape.Path (key i) o):=fun o=>O.shape.finite (key i) o
  infer_instance
local instance (i:Fin n)(j:SK):Fintype (ActualOldNativePairOccurrence432 key C i j):=C.shape.finite (key i) j

/-- Positive per-occurrence prices for the actual selected-assignment
pre-sum, BEFORE exterior cancellation. Every genuine output target
and complete signed partner row counted, not only occupied key. -/
theorem actualOldNativeFixedPathOccurrencePreSumPrice432 (z:Z)(s b:ℝ)
    (hO:PathRow (O.at z) s)(hC:PathRow (C.at z) b)
    (hOw:∀i j p,1≤O.shape.weight i j p)(hCw:∀i j p,1≤C.shape.weight i j p):
    (∀i p,‖O.coeff z (key i) p.1 p.2‖≤actualOldNativeOpenPathPrice432 key O z i p)∧
    (∀i j p,‖C.coeff z (key i) j p‖≤actualOldNativePairPathPrice432 key C z i j p)∧
    (∀i,∑p,actualOldNativeOpenPathPrice432 key O z i p≤s)∧
    (∀i,∑j,∑p,actualOldNativePairPathPrice432 key C z i j p≤b):=by
  refine ⟨?_,?_,?_,?_⟩
  · intro i p
    exact le_mul_of_one_le_right (norm_nonneg _) (hOw (key i) p.1 p.2)
  · intro i j p
    exact le_mul_of_one_le_right (norm_nonneg _) (hCw (key i) j p)
  · intro i
    rw [actualOldNativeOpenPathPriceSum432]
    exact hO (key i)
  · intro i
    rw [actualOldNativePairPathPriceSum432]
    exact hC (key i)
end Occurrence

#print axioms actualOldNativeFixedThreeListOccurrenceRows432
#print axioms actualOldNativeFixedPathOccurrencePreSumPrice432
end
end XuGap.ActualGeneratedComponentIntegrated851
