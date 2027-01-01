import ActualOldUncutPhysicalMNGramCoreUnified432
import ActualOldAdmittedPhysicalMeshLinearBank432
import ActualOrdinaryCorrectedPositiveRowsGram432
import ActualOldLiteralMfMnGram432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder MatrixOrder
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
/-- Actual complete C3 spectral receipt only; the remaining M/N symbol
Gram rows are generated from the true old admitted histories. -/
structure ActualOldC3MeshSpectral432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(p:HistMomentum) where
  hC:(actualOrdinaryC3 (actualOldDiagonalHistory432 steps) step row p).IsHermitian
  hm:0<row.complementRoot.lower
  hLow:∀i,row.complementRoot.lower≤hC.eigenvalues i
  hHigh:∀i,hC.eigenvalues i≤row.complementRoot.upper
  hFactor:histDnextStar 2 p*actualOrdinaryC3 (actualOldDiagonalHistory432 steps) step row p*histDnext 2 p=
    actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step row p
theorem actualOldMeshPFundamental432(a:HistAlias M.val):
    ∀i,(actualOldMeshP432 a i).im=0∧|(actualOldMeshP432 a i).re|≤Real.pi:=by
  intro i
  have hp:=actualPhysicalCenteredMeshInBox432 M a i
  exact ⟨(actualOldMeshPNumerical432 a).2 i,by simpa [actualOldMeshP432] using abs_le.mpr hp⟩
def actualOldAdmittedPhysicalMeshGramBank432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hOdd:step.L%2=1)(hL:3≤step.L)
    (hJ4:4≤step.J)(hJ:step.J≤J)(hJ':J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκ':κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(complement:ActualRootBounds)(a:HistAlias M.val)
    (hC:ActualOldC3MeshSpectral432 steps step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 complement) (actualOldMeshP432 a)):
    ActualOldCorrectedMeshSymbolGramInputs432 steps step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 complement) (actualOldMeshP432 a):=by
  let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 complement
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let p:=actualOldMeshP432 a
  have hp:=actualOldMeshPNumerical432 a
  have hc:=actualOldNumericalRealCompact432 p hp.1 hp.2
  let hj:=fun l=>actualOldAdjacentFineAliasJGram432 J steps step hA (by omega) hOdd κmin σ σ' γ3
      hmin hκ hσ complement p hp.1 hp.2 l
  have hjo:=actualOldAdjacentOutgoingJGramDual432 J steps step hA hOdd hL hJ4 hJ hJ'
      κmin σ σ' γ3 hmin hκ hκ' hσ' complement p hc
  have hTd:=fun l=>actualOldUniformTAliasReality432 J steps step hA hOdd hL κmin hmin hκ hκ' p hp.1 hp.2 l
  have hD:(histD1star p)ᴴ=histD1 p:=by
    have h:=actualHistD1ReverseConj432 p hp.2
    ext i j
    simp [histD1star,Matrix.conjTranspose_apply,h]
  exact ⟨hjo.1,hjo.2.2,hjo.2.1,
    fun l=>actualOrdinaryCorrectedMfGram432 S step row p l (hj l).1 (hj l).2 (hTd l) hjo.2.1,
    actualOldLiteralMnGram432 steps step row p (hmin.trans_le hκ') hD hjo.2.1,
    actualOrdinaryCorrectedNbottomGram432 S step row p hC.hC hC.hm hC.hLow hC.hHigh
      hjo.2.2 (actualHistDnextRealStar432 2 p hp.2).symm hC.hFactor hjo.2.1⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldMeshPFundamental432
#print axioms Step17Source.Occupied.Marked.actualOldAdmittedPhysicalMeshGramBank432
