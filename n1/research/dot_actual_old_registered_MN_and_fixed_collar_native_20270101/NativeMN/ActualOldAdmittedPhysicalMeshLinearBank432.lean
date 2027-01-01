import ActualOldUncutCenteredModeTransferUnified432
import ActualOldAdmittedLinearSymbolTransfer432

/-! Populate every actual centered native physical coarse mesh member
with the original old history's corrected T transfer, true adjacent
J/K and actual dual identities. No independent hTf/hTd/Gram data. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldMeshPNumerical432 (a:HistAlias M.val):
    ActualHistoryNumericalCube432 (actualOldMeshP432 a)∧
      ∀i,(actualOldMeshP432 a i).im=0:=by
  have hp:=actualPhysicalCenteredMeshInBox432 M a
  constructor
  · intro i
    have hi:=hp i
    change |((actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℝ):ℂ).re|≤_ ∧
      |((actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℝ):ℂ).im|≤_
    simp only [Complex.ofReal_re,Complex.ofReal_im,abs_zero]
    exact ⟨(abs_le.mpr hi).trans (by linarith),by norm_num⟩
  · intro i
    simp [actualOldMeshP432]

def actualOldAdmittedPhysicalMeshLinearBank432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hOdd:step.L%2=1)(hL:3≤step.L)
    (hJ4:4≤step.J)(hJ:step.J≤J)(hJ':J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκ':κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(complement:ActualRootBounds)(a:HistAlias M.val):
    ActualOldMeshLinearTransferInputs432 steps step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 complement) a:=by
  let p:=actualOldMeshP432 a
  have hp:=actualOldMeshPNumerical432 a
  have hc:=actualOldNumericalRealCompact432 p hp.1 hp.2
  have hr:=actualHistoryRealCompactInsideCube432 _ hc
  have hn:ActualHistoryRealCube432 (-p):=by
    intro i
    rw [Pi.neg_apply,Complex.neg_re,Complex.neg_im,hp.2 i,neg_zero,abs_neg]
    exact ⟨rfl,(hr i).2⟩
  have hTf:ActualOrdinaryCorrectedTTransferAt432 (actualOldDiagonalHistory432 steps) step (-p):=
    actualOrdinaryBareCorrectedTRealTransfer432 steps step (fun s hs=>hmin.trans_le (hκ s hs))
      (hmin.trans_le hκ') (by omega) (-p) hn
  let hj:=fun l=>actualOldAdjacentFineAliasJGram432 J steps step hA (by omega) hOdd κmin σ σ' γ3
      hmin hκ hσ complement p hp.1 hp.2 l
  have hjo:=actualOldAdjacentOutgoingJGramDual432 J steps step hA hOdd hL hJ4 hJ hJ'
      κmin σ σ' γ3 hmin hκ hκ' hσ' complement p hc
  have hD:(histD1star p)ᴴ=histD1 p:=by
    have h:=actualHistD1ReverseConj432 p hp.2
    ext i j
    simp [histD1star,Matrix.conjTranspose_apply,h]
  exact ⟨hTf,fun l=>(hj l).1,fun l=>(hj l).2,
    fun l=>actualOldUniformTAliasReality432 J steps step hA hOdd hL κmin hmin hκ hκ' p hp.1 hp.2 l,
    hjo.2.1,hD⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldAdmittedPhysicalMeshLinearBank432
