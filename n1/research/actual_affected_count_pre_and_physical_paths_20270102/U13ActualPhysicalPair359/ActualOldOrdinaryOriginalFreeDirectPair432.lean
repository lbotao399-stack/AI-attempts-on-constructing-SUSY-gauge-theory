import ActualOldOrdinaryOriginalFreePairPhysicalShell432
import ActualOldOrdinaryOriginalFineResidueRegistration432
import ActualOldOrdinaryOriginalFreeDirectColor432
/-! Same physical finite site and actual signed displacement, both actual
old native transport/AP factors. Only the scalar order-one difference,
not the difference of the transport itself, is used for b=true. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
set_option maxHeartbeats 1500000

def actualOldOrdinaryOriginalFreeDirectPairWeighted432(N M:ℕ)(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(A B:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(xbase:ActualOldOrdinaryFineCell432 s.L→LiftVector)
    (y₁ y₂:LiftVector→ActualOldOrdinaryFineCell432 s.L→(Fin 4→ZMod M))
    (j₁ j₂:Fin 4)(p₁ p₂ b₁ b₂:Bool)(μ₁ μ₂:Fin 4)(a:ℝ)(u d:LiftVector)
    (c₁ e₁ c₂ e₂:Fin 3):ℝ:=
  ∑r:ActualOldOrdinaryFineCell432 s.L,
    let x:Fin 4→ZMod N:=fun i=>((s.L:ℤ)*xbase r i+(r.1 i).val:ℤ)
    let x':Fin 4→ZMod N:=fun i=>x i+(u i:ZMod N)
    let c:=actualOldOrdinaryFineShiftCarry432 s.L r.1 u
    let z:=d+c
    let r':=actualOldOrdinarySpinShiftEquiv432 s.L s.hL u r
    let d₁:=actualOldOrdinaryActualEndDisplacement432 (!p₁) d
    let d₂:=actualOldOrdinaryActualEndDisplacement432 (!p₂) z
    let ℓ₁:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 s.L r.1 d₁ p₁)
    let ℓ₂:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 s.L r'.1 d₂ p₂)
    (1+(actualOrdinaryEllCoverLength432 z:ℝ))^2*
      Real.exp (a*((ℓ₁+ℓ₂:ℕ):ℝ))*
      ‖actualOldOrdinaryOriginalFreeDirectColor432 N M s tail A cut (y₁ d r) x j₁ r.2 p₁ b₁ μ₁ d₁ c₁ e₁‖*
      ‖actualOldOrdinaryOriginalFreeDirectColor432 N M s tail B cut (y₂ d r) x' j₂ r.2 p₂ b₂ μ₂ d₂ c₂ e₂‖

theorem actualOldOrdinaryOriginalFreeDirectPairDom432(N M:ℕ)[NeZero N](s:ActualOrdinaryHistoryStep)
    (hNM:N=s.L*M)(tail:List ActualOrdinaryHistoryStep)(A B:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(xbase:ActualOldOrdinaryFineCell432 s.L→LiftVector)
    (y₁ y₂:LiftVector→ActualOldOrdinaryFineCell432 s.L→(Fin 4→ZMod M))
    (j₁ j₂:Fin 4)(p₁ p₂ b₁ b₂:Bool)(μ₁ μ₂:Fin 4)(a:ℝ)(u d:LiftVector)
    (c₁ e₁ c₂ e₂:Fin 3):
    let W:=actualOldOrdinaryOriginalFreeDirectPairWeighted432 N M s tail A B cut xbase y₁ y₂
        j₁ j₂ p₁ p₂ b₁ b₂ μ₁ μ₂ a u d c₁ e₁ c₂ e₂
    0≤W ∧ W≤actualOldOrdinaryOriginalFreePairPhysicalWeighted432 s tail j₁ j₂ p₁ p₂ b₁ b₂ μ₁ μ₂ a u d:=by
  dsimp only []
  unfold actualOldOrdinaryOriginalFreeDirectPairWeighted432 actualOldOrdinaryOriginalFreePairPhysicalWeighted432
  constructor
  · exact Finset.sum_nonneg fun _ _=>by positivity
  · apply Finset.sum_le_sum
    intro r _
    let x:Fin 4→ZMod N:=fun i=>((s.L:ℤ)*xbase r i+(r.1 i).val:ℤ)
    let x':Fin 4→ZMod N:=fun i=>x i+(u i:ZMod N)
    let d₁:=actualOldOrdinaryActualEndDisplacement432 (!p₁) d
    let d₂:=actualOldOrdinaryActualEndDisplacement432 (!p₂) (d+actualOldOrdinaryFineShiftCarry432 s.L r.1 u)
    have h₁:actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x r.2=r:=by
      exact actualOldOrdinaryOriginalResidueAtLift432 N M s.L s.hL hNM (xbase r) r.1 r.2
    have h₂:actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x' r.2=
        actualOldOrdinarySpinShiftEquiv432 s.L s.hL u r:=by
      have h:=actualOldOrdinaryOriginalFineResidueShift432 N M s.L s.hL hNM x u r.2
      rw [h₁] at h
      exact h
    have hA:=actualOldOrdinaryOriginalFreeDirectColorNorm432 N M s tail A cut (y₁ d r) x j₁ r.2 p₁ b₁ μ₁ d₁ c₁ e₁
    have hB:=actualOldOrdinaryOriginalFreeDirectColorNorm432 N M s tail B cut (y₂ d r) x' j₂ r.2 p₂ b₂ μ₂ d₂ c₂ e₂
    rw [h₁] at hA
    rw [h₂] at hB
    dsimp only []
    gcongr
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFreeDirectPairDom432
