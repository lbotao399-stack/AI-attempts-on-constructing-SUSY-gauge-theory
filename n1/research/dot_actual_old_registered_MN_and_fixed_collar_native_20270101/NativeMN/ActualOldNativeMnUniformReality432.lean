import ActualOldNativeMnUniformEntry432
import ActualOldUniformTAliasReality432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix
theorem actualOldNativeMnUniformReality432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ':0≤σ')(B:ActualRootBounds)(p:HistMomentum)
    (hp:∀i,(p i).im=0∧|(p i).re|≤Real.pi):
    let S:=actualOldDiagonalHistory432 steps
    let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ B
    actualOrdinaryMn S step row (-p)=(actualOrdinaryMn S step row p).map star:=by
  let K:=step.J
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ B
  let Jo:=actualJSymbol O row.σout row.cdout row.outRoot
  have hpN:ActualHistoryNumericalCube432 p:=fun i=>⟨(hp i).2.trans (by linarith),by simp [(hp i).1]⟩
  have hpR:=actualOldNumericalRealCompact432 p hpN (fun i=>(hp i).1)
  have hJ:= (actualOldAdjacentOutgoingJGramDual432 J steps step hA hOdd hL hK hJK hKJ
    κmin σ σ' γ hmin hκ hκs hσ' B p hpR).2.1
  have hD:histD1star (-p)=(histD1star p).map star:=by
    ext i j
    simp [histD1star,actualHistD1ReverseConj432 p (fun i=>(hp i).1)]
  have hJo:actualComplexSymbolDual Jo (-p)=(actualComplexSymbolDual Jo p).map star:=by
    ext i j
    have h:=congrArg (fun A:Matrix HistTwo HistDoubledTwo ℂ=>A i j) hJ
    change Jo (-p) j i=star (Jo p j i) at h
    simp [actualComplexSymbolDual,Jo,h]
  change actualOrdinaryMn S step row (-p)=(actualOrdinaryMn S step row p).map star
  ext i j
  simp only [actualOrdinaryMn,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
  rw [hD,hJo]
  simp only [Matrix.mul_apply,Matrix.map_apply,star_mul,star_sum,Complex.star_def,Complex.conj_ofReal]
  let c:ℂ:=((Real.sqrt step.κ)⁻¹:ℝ)
  let A:=fun x:HistTwo=>star (histD1star p i x)
  let B':=fun x:HistTwo=>star (actualComplexSymbolDual Jo p x j)
  change c*(∑x:HistTwo,A x*B' x)=(∑x:HistTwo,B' x*A x)*c
  simp only [mul_comm (A _) (B' _)]
  exact mul_comm _ _
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMnUniformReality432
