import ActualOldNativeMfUniformReality432
import ActualOldNativeMfUniformCellFourierDecay432
import ActualOldNativeMfUniformWidthPositive432
import ActualOldFourierReceiptFromUniformBox432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
theorem actualOldNativeMfUniformFourierReceipt432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(B:ActualRootBounds)(r:LiftVector)
    (hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2):
    ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step
        (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ B) r)):=by
  let w:=actualOldNativeMfUniformWidth432 J step.J κmin σ σ' γ B
  let C:=actualOldNativeMfUniformConstant432 J step.J κmin σ σ' γ w B
  let M:=Real.exp (2*w)*C*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/(step.L:ℝ)^2
  have hw:0<w:=actualOldNativeMfUniformWidthPositive432 J steps step hA hJ hOdd hL hK hJK hKJ κmin σ σ' γ
    hmin hκ hκs hσ hσ' B
  have hC:0≤C:=actualOldNativeMfUniformConstantNonnegative432 J step.J κmin σ σ' γ w B hmin hσ hw.le
  have hM:0≤M:=by unfold M;positivity
  apply actualOldFourierReceiptFromUniformBox432 _ w M hw hM
  · intro i j p hp
    exact (actualOldNativeMfUniformCellDifferentiable432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ hmin hκ hκs hσ hσ' B w hw le_rfl r p hp i j).differentiableWithinAt
  · exact actualOldNativeMfUniformCellSeam432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ hmin hκ hκs hσ hσ' B w hw le_rfl r
  · intro p hp i j
    exact actualOldNativeMfCellCap432 _ step _ r w C hw.le hC (by omega) hr p hp
      (fun l a b=>actualOldNativeMfUniformOldHistory432 J steps step hA hJ hOdd hL hK hJK hKJ
        κmin σ σ' γ hmin hκ hκs hσ hσ' B w hw le_rfl p hp l a b) i j
  · intro p hp i j
    exact congrArg (fun A:Matrix HistDoubledTwo HistDoubledTwo ℂ=>A i j)
      (actualOldNativeMfCellUniformReality432 J steps step hA hJ hOdd hL hK hJK hKJ κmin σ σ' γ
        hmin hκ hκs hσ hσ' B r p hp)
theorem actualOldCenteredMidResidueAbs432(L:ℕ)(hL:0<L)(r:MidResidue L)(i:Fin 4):
    |(actualCenteredMidResidue L r i:ℝ)|≤(L:ℝ)/2:=by
  have hu:(r i).val<L:=(r i).isLt
  have lo:-(L:ℤ)≤2*((r i).val-(((L-1)/2:ℕ):ℤ)):=by omega
  have hi:2*((r i).val-(((L-1)/2:ℕ):ℤ))≤(L:ℤ):=by omega
  have lo':-(L:ℝ)≤2*((r i).val-(((L-1)/2:ℕ):ℝ)):=by exact_mod_cast lo
  have hi':2*((r i).val-(((L-1)/2:ℕ):ℝ))≤(L:ℝ):=by exact_mod_cast hi
  rw [abs_le]
  unfold actualCenteredMidResidue
  push_cast
  change -((L:ℝ)/2)≤(r i).val-(((L-1)/2:ℕ):ℝ) ∧ (r i).val-(((L-1)/2:ℕ):ℝ)≤(L:ℝ)/2
  constructor <;> linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMfUniformFourierReceipt432
#print axioms Step17Source.Occupied.Marked.actualOldCenteredMidResidueAbs432
