import ActualOldCenteredSlotFiniteWick432
import ActualOldSelectedAssignmentLiveSignedCharge432

/-! Original old native Slot N.val, not author facade.
Same literal resolved Pplus/Pminus Unit coefficient under
the old centered Equiv (which changes only site). No
wrong-charge path deletion or signed-sum cancellation. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
 OriginalActualThreeListOpenPairPaths851
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
 XuGap.ActualWickGeneratedBase851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualOldNativeChiralSide432 (i:Slot N.val):Bool:=decide (i.2.1.val<2)

theorem actualOldNativeCenteredFineChiral432
    (L:ℕ)(cut:Paper.Lattice N)(i:Slot N.val):
    decide ((actualOldCenteredFineSlotEquiv432 N L cut i).1.2.val<2)=
      actualOldNativeChiralSide432 i:=rfl

theorem actualOldNativeCenteredPlusWrong432
    (L:ℕ)(cut:Paper.Lattice N)
    (keep:∀ i j,Finset ((actualColorPlusBlock (N:=N)(Read:=Read)).Path i j))
    (i j:Slot N.val)(hi:actualOldNativeChiralSide432 i=false)
    (p:(actualOldResolvedColorPath432 (actualColorPlusBlock (N:=N)(Read:=Read)) keep
      (actualOldCenteredFineSlotEquiv432 N L cut) (actualOldCenteredFineSlotEquiv432 N L cut)).bank.Path i j):
    (actualOldResolvedColorPath432 (actualColorPlusBlock (N:=N)(Read:=Read)) keep
      (actualOldCenteredFineSlotEquiv432 N L cut) (actualOldCenteredFineSlotEquiv432 N L cut)).bank.coef i j p=0:=by
  let f:=actualOldCenteredFineSlotEquiv432 N L cut
  have hh:decide ((f i).1.2.val<2)=false:=hi
  have hs:((1/2:ℂ) • ((1:Matrix (Fin 4)(Fin 4) ℂ)+Paper.gammaFive)) (f i).1.2 (f j).1.2=0:=by
    generalize ha:(f i).1.2=a at hh ⊢
    generalize hb:(f j).1.2=b
    fin_cases a <;> fin_cases b <;> simp [Paper.gammaFive,Matrix.one_apply] at hh ⊢
  unfold actualOldResolvedColorPath432 actualFinitePathReindex432 actualFiniteColorPathMatrix432
  simp [actualColorPlusBlock,actualColorSpinBlock,actualResolvedColorCoefficient,hs,f]

theorem actualOldNativeCenteredMinusWrong432
    (L:ℕ)(cut:Paper.Lattice N)
    (keep:∀ i j,Finset ((actualColorMinusBlock (N:=N)(Read:=Read)).Path i j))
    (i j:Slot N.val)(hi:actualOldNativeChiralSide432 i=true)
    (p:(actualOldResolvedColorPath432 (actualColorMinusBlock (N:=N)(Read:=Read)) keep
      (actualOldCenteredFineSlotEquiv432 N L cut) (actualOldCenteredFineSlotEquiv432 N L cut)).bank.Path i j):
    (actualOldResolvedColorPath432 (actualColorMinusBlock (N:=N)(Read:=Read)) keep
      (actualOldCenteredFineSlotEquiv432 N L cut) (actualOldCenteredFineSlotEquiv432 N L cut)).bank.coef i j p=0:=by
  let f:=actualOldCenteredFineSlotEquiv432 N L cut
  have hh:decide ((f i).1.2.val<2)=true:=hi
  have hs:((1/2:ℂ) • ((1:Matrix (Fin 4)(Fin 4) ℂ)-Paper.gammaFive)) (f i).1.2 (f j).1.2=0:=by
    generalize ha:(f i).1.2=a at hh ⊢
    generalize hb:(f j).1.2=b
    fin_cases a <;> fin_cases b <;> simp [Paper.gammaFive,Matrix.one_apply] at hh ⊢
  unfold actualOldResolvedColorPath432 actualFinitePathReindex432 actualFiniteColorPathMatrix432
  simp [actualColorMinusBlock,actualColorSpinBlock,actualResolvedColorCoefficient,hs,f]

theorem actualOldNativeResolvedWickChiral432 (L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (W:ActualPhysicalWickPrimitiveBank N M Read)
    (hp:W.Pplus=actualColorPlusBlock)(hm:W.Pminus=actualColorMinusBlock)
    (keep:ActualOldPrimitiveFiniteSelection432 N M W):
    let V:=actualOldResolveWick432 N M L cutF cutC W keep
    (∀i j,actualOldNativeChiralSide432 i=false→∀p:V.Pplus.bank.Path i j,V.Pplus.bank.coef i j p=0) ∧
    (∀i j,actualOldNativeChiralSide432 i=true→∀p:V.Pminus.bank.Path i j,V.Pminus.bank.coef i j p=0):=by
  dsimp [actualOldResolveWick432]
  constructor
  · intro i j hi p
    generalize h:W.Pplus=A at hp keep p ⊢
    subst A
    exact actualOldNativeCenteredPlusWrong432 L cutF keep.Pplus i j hi p
  · intro i j hi p
    generalize h:W.Pminus=A at hm keep p ⊢
    subst A
    exact actualOldNativeCenteredMinusWrong432 L cutF keep.Pminus i j hi p

end
end Step17Source.Occupied.Marked
