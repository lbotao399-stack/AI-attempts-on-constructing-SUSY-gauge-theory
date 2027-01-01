import ActualOldRegisteredMfWeightedCompleteMass432

/-! Direct original actual M_f analytic receipt to the physical
raw registered weighted price. Uses the real original coefficient
once, not a separate guessed estimate. Exact analytic/alias/seam
receipts hA,hS,hMf remain those of the actual corrected M_f.
External original imports absent: source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
noncomputable section

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)
local notation "r" x=>actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)

theorem actualOldRegisteredMfCenteredResidueBound432
    (hOdd:step.L%2=1)(x:Site N.val)(k:Fin 4):
    |(r x k:ℝ)|≤(step.L:ℝ)/2:=by
  let u:MidResidue step.L:=registeredResidue step.L step.hL x
  have hu:(u k).val<step.L:=(u k).isLt
  have lo:-(step.L:ℤ)≤2*((u k).val-(((step.L-1)/2:ℕ):ℤ)):=by omega
  have hi:2*((u k).val-(((step.L-1)/2:ℕ):ℤ))≤(step.L:ℤ):=by omega
  have lo':-(step.L:ℝ)≤2*((u k).val-(((step.L-1)/2:ℕ):ℝ)):=by exact_mod_cast lo
  have hi':2*((u k).val-(((step.L-1)/2:ℕ):ℝ))≤(step.L:ℝ):=by exact_mod_cast hi
  rw [abs_le]
  unfold actualCenteredMidResidue
  change -((step.L:ℝ)/2)≤(↑((u k).val:ℤ)-↑(((step.L-1)/2:ℕ):ℤ):ℝ)∧_
  constructor <;> push_cast <;> linarith

variable (η w C:ℝ)(hη:0<η)(hw:η<w)(hC:0≤C)(hJ:2≤step.J)(hOdd:step.L%2=1)
variable (hA:∀(x:Site N.val)(a b:HistDoubledTwo),
  DifferentiableOn ℂ (fun p=>actualOrdinaryMfCell S step row (r x) p a b)
    (actualHistoryComplexBox432 w))
variable (hSeam:∀(x:Site N.val)(a b:HistDoubledTwo),
  ActualPhysicalScalarLocalSeam432 (fun p=>actualOrdinaryMfCell S step row (r x) p a b) w)
variable (hMf:∀p∈actualHistoryComplexBox432 w,∀l a b,
  ‖actualOrdinaryMf S step row p l a b‖≤
    (C/(step.L:ℝ)^2)*actualHistAliasWeight432 step.L step.J l)

def actualOldRegisteredMfFourierStripK432(w C:ℝ):ℝ:=
  Real.exp (2*w)*C*(∑'q:ℤ,actualHistIntegerWeight432 q)^4

local notation "K"=>actualOldRegisteredMfFourierStripK432 w C

include hη hw hC hJ hOdd hA hSeam hMf

theorem actualOldRegisteredMfOriginalFourierReceipt432
    (x:Site N.val)(z:LiftVector)(a b:HistDoubledTwo):
    |actualPhysicalFourierCoefficient (restrictActualRealMomentum
      (actualOrdinaryMfCell S step row (r x))) z a b|≤
      K/(step.L:ℝ)^2*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  exact actualOrdinaryMfCellFourierDecay432 S step row (r x) z η w C hη hw hC hJ
    (actualOldRegisteredMfCenteredResidueBound432 step hOdd x) a b (hA x a b) (hSeam x a b) hMf

include hNM
/-- Actual finite positive weighted row, column, and fixed stored
hit mass simultaneously, from the very same actual M_f analytic
receipt. All physical R cut and copied Ubar stay unchanged. -/
theorem actualOldRegisteredMfOriginalWeightedMass432
    (Ubar:Config N.val)(R:ℕ):
    (∀(x:Site N.val)(a:HistDoubledTwo×Fin 3),
      Summable (fun z=>actualOldRegisteredMfRowLiftMass432 (M:=M) step S row Ubar R η x z a)∧
      (∑u:Fin 4→Fin(2*R+1),actualOldRegisteredMfRowLiftMass432 (M:=M)
        step S row Ubar R η x (boundedLiftVector R u) a)≤
        36*K/(step.L:ℝ)^2*Real.exp (2*η)*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4)∧
    (∀(y:Site M.val)(b:HistDoubledTwo×Fin 3),
      Summable (fun z=>actualOldRegisteredMfColLiftMass432 step S row Ubar R η y z b)∧
      (∑u:Fin 4→Fin(2*R+1),actualOldRegisteredMfColLiftMass432 step S row Ubar R η y (boundedLiftVector R u) b)≤
        36*K*(step.L:ℝ)^2*Real.exp (2*η)*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4)∧
    (∀q:Link N.val,
      Summable (actualOldRegisteredMfHitLiftMass432 step S row Ubar R η q)∧
      (∑u:Fin 4→Fin(2*R+1),actualOldRegisteredMfHitLiftMass432 step S row Ubar R η q (boundedLiftVector R u))≤
        1296*K*(step.L:ℝ)^3*Real.exp (2*η)*(4+4/η)*
          ((1+Real.exp (-(η/4)))/(1-Real.exp (-(η/4))))^4):=by
  have hK:0≤K:=by unfold actualOldRegisteredMfFourierStripK432;positivity
  have hCoef:=actualOldRegisteredMfOriginalFourierReceipt432 step S row η w C hη hw hC hJ hOdd hA hSeam hMf
  exact ⟨fun x a=>actualOldRegisteredMfWeightedRowComplete432 step hNM S row Ubar R η K hη hK hCoef x a,
    fun y b=>actualOldRegisteredMfWeightedColComplete432 step hNM S row Ubar R η K hη hK hCoef y b,
    fun q=>actualOldRegisteredMfWeightedHitComplete432 step hNM S row Ubar R η K hη hK hCoef q⟩

end
end Step17Source.Occupied.Marked
