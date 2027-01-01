import ActualOldModifiedReality432
import ActualPositiveContourReality432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped Matrix ComplexOrder
theorem actualOldDiagonalHistoryEllReality432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot (-p)=
      (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p).map star:=by
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hOdd:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  obtain ⟨hr,hx⟩:=actualOldHistRealCompactCoordinates432 p hp
  have hReal:ActualHistoryRealCube432 p:=fun i=>⟨hr i,(hx i).trans_lt (by linarith [Real.pi_pos])⟩
  have hMod:=actualOldHistoryModifiedHReality432 steps hOdd hL hκ0 row.σfine hRow.σnonneg p hReal
  let D:=actualOldEllModifiedDifference432 steps row
  have hD:D (-p)=(D p).map star:=by
    unfold D actualOldEllModifiedDifference432
    rw [hMod]
    ext i j
    by_cases h:i=j <;> simp [Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,Matrix.one_apply,h]
  have hRoot:=actualOldEllStageRootIntervalFromUniformHistory432 J steps hA hJ κmin hmin hκ row hRow
  apply actualPositiveContourRootConj432 row.fineRoot.lower row.fineRoot.upper D D p (-p)
    hRow.rootPos hRow.rootOrdered hD
  intro t
  have hNo:actualEllContourPoint432 row t∉spectrum ℂ (D p):=by
    intro hMem
    obtain ⟨x,hx,hx',he⟩:=hRoot.spectral p hp _ hMem
    have hd:=actualOldEllContourRealSpectralDistance432 row hRow.rootPos hRow.rootOrdered t x hx hx'
    rw [he,sub_self,norm_zero] at hd
    linarith [hRow.rootPos]
  have hU:IsUnit (algebraMap ℂ (Matrix HistTwo HistTwo ℂ) (actualEllContourPoint432 row t)-D p):=
    (spectrum.mem_resolventSet_iff).mp (by simpa [spectrum] using hNo)
  rw [Algebra.algebraMap_eq_smul_one] at hU
  exact hU
theorem actualOldUniformJDual432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    actualComplexSymbolDual (actualJSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot) p=
      (actualJSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p)ᴴ:=by
  have hE:=actualOldDiagonalHistoryEllReality432 J steps hA hJ κmin hmin hκ row hRow p hp
  ext i j
  cases j with
  | inl j=>by_cases h:j=i <;> simp [actualComplexSymbolDual,actualJSymbol,h]
  | inr j=>simpa [actualComplexSymbolDual,actualJSymbol,Matrix.map_apply] using congrFun (congrFun hE j) i

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldUniformJDual432
