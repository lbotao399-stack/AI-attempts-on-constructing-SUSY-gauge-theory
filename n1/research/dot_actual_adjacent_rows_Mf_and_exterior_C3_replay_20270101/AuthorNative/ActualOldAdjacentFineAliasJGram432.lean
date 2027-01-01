import ActualOldAdjacentJGramDual432

/-! True actual old fine J Gram and Hermitian unit K at
EVERY actual fine alias of a physical real principal coarse
momentum, on the same original numeric row scale. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix ComplexOrder MatrixOrder

theorem actualOldNumericalRealCompact432(p:HistMomentum)
    (hp:ActualHistoryNumericalCube432 p)(hr:∀i,(p i).im=0):
    p∈actualHistoryRealCompact432 (3*Real.pi/2):=by
  refine ⟨fun i=>(p i).re,?_,?_⟩
  · constructor
    · intro i; linarith [(abs_le.mp (hp i).1).1,Real.pi_gt_three]
    · intro i; linarith [(abs_le.mp (hp i).1).2,Real.pi_gt_three]
  · funext i; apply Complex.ext <;> simp [actualHistoryRealEmbed432,hr i]

theorem actualOldAdjacentFineAliasJGram432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(hOdd:step.L%2=1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hσ:0≤σ)
    (complement:ActualRootBounds)(p:HistMomentum)
    (hp:ActualHistoryNumericalCube432 p)(hr:∀i,(p i).im=0)
    (l:HistAlias step.L):
    let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 complement
    let S:=actualOldDiagonalHistory432 steps
    let k:=histAliasMomentum step.L p l
    let Jf:=actualJSymbol S row.σfine row.cdfine row.fineRoot k
    Jfᴴ*Jf=actualModifiedH S row.σfine k∧
      (actualModifiedHinv S row.σfine k).IsHermitian∧IsUnit (actualModifiedHinv S row.σfine k):=by
  let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 complement
  let k:=histAliasMomentum step.L p l
  have hChoice:=actualOldHistAdjacentRowFineChoice432 J step.J κmin σ σ' γ3 complement hmin hσ
  have hk:=actualHistAliasNumericalCube432 step.L hOdd p hp l
  have hkr:∀i,(k i).im=0:=by
    intro i
    simp [k,histAliasMomentum,Complex.div_natCast_im,Complex.mul_im,hr i]
  have hComp:=actualOldNumericalRealCompact432 k hk hkr
  have hG:=actualOldUniformJGram432 J steps hA hJ κmin hmin hκ row hChoice k hComp
  have hK:=actualOldModifiedHistoryHinvPosDefReal432 steps
    (fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega)
    (fun s hs=>hmin.trans_le (hκ s hs)) σ hσ k
    (actualHistoryRealCompactInsideCube432 _ hComp)
  exact ⟨hG,hK.1,hK.isUnit⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAdjacentFineAliasJGram432
