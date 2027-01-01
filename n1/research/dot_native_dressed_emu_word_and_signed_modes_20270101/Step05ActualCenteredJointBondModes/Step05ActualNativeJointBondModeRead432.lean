import Step05ActualNativeJointBondComplexRead432
import ActualOldNativeStraightPotentialExpansion432
import ActualOldNativeGradientModes432

/-! The same original physical centered joint bond linear read
in exact finite coarse Fourier modes. The native forward endpoint
gradient appears with its negative sign in the actual residual. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance jointBondModeN : NeZero N.val:=⟨N.ne_zero⟩
local instance jointBondModeM : NeZero M.val:=⟨M.ne_zero⟩

def rawTopNativeJointBondModeAmp432(step:ActualOrdinaryHistoryStep)
    (V:HistAlias M.val→HistAlias step.L→Fin 4×Fin 3→ℂ)
    (χ:HistAlias M.val→Fin 3→ℂ)(a:HistAlias M.val)(i:Fin 4×Fin 3):ℂ:=
    (∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L (actualOldMeshP432 a) l) i.1*V a l i)-
      histQ (actualOldMeshP432 a) i.1*χ a i.2

theorem rawTopNativeJointBondModeRead432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(hOdd:step.L%2=1)
    (A:Link N.val→Fin 3→ℂ)(χ:Site M.val→Fin 3→ℂ)(e:Link M.val)(c:Fin 3):
    rawTopNativeJointComplexBond432 (hNM:=hNM) step A χ e c=
      ∑a:HistAlias M.val,actualOldNativeDFT432 M a e.1*
        rawTopNativeJointBondModeAmp432 step
          (actualOldNativeFinePotentialAmp432 step.L step.hL hNM (fun x j=>A (x,j.1) j.2))
          (fun a c=>actualOldNativeFieldAmp432 M (fun y=>χ y c) a) a (e.2,c):=by
  unfold rawTopNativeJointComplexBond432
  rw [show χ e.1 c-χ (advance e.1 e.2) c=-(actualOldNativeGradient432 χ e.1 e.2 c) by unfold actualOldNativeGradient432;ring]
  rw [actualOldNativeStraightPotentialExpansion432 step hNM hOdd,actualOldNativeGradientModes432]
  unfold rawTopNativeJointBondModeAmp432 actualOldCenteredStraightAliasAmp432
  rw [neg_add_eq_sub]
  simp_rw [mul_sub]
  try simp_rw [Finset.mul_sum]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hp:(fun j=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) j:ℂ))=actualOldMeshP432 a:=rfl
  rw [hp]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointBondModeRead432
