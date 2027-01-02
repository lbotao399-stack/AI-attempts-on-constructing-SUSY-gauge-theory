import ActualOldOrdinaryOriginalWeakMode432
/-! Actual two ends at the same physical coarse root, shifted fine
site and actual signed path. On the local retained read set E we
take the original A read or literal A−B mismatch, zero if either
route exits E. The E-selection is explicit: no claim that the
whole uncut infinite coefficient stays weak. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
set_option maxHeartbeats 2000000

def actualOldOrdinaryOriginalWeakPairWeighted432(N M:ℕ)(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(A B:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(E:Finset ((Fin 4→ZMod N)×Fin 4))
    (xbase:LiftVector)(j₁ j₂:Fin 4)(p₁ p₂ b₁ b₂ m₁ m₂:Bool)
    (μ₁ μ₂:Fin 4)(a:ℝ)(u d:LiftVector)(c₁ e₁ c₂ e₂:Fin 3):ℝ:=
  ∑r:ActualOldOrdinaryFineCell432 s.L,
    let x:Fin 4→ZMod N:=fun i=>((s.L:ℤ)*xbase i+(r.1 i).val:ℤ)
    let x':Fin 4→ZMod N:=fun i=>x i+(u i:ZMod N)
    let y:Fin 4→ZMod M:=fun i=>(xbase i-d i:ℤ)
    let c:=actualOldOrdinaryFineShiftCarry432 s.L r.1 u
    let z:=d+c
    let r':=actualOldOrdinarySpinShiftEquiv432 s.L s.hL u r
    let d₁:=actualOldOrdinaryActualEndDisplacement432 (!p₁) d
    let d₂:=actualOldOrdinaryActualEndDisplacement432 (!p₂) z
    let ℓ₁:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 s.L r.1 d₁ p₁)
    let ℓ₂:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 s.L r'.1 d₂ p₂)
    if (∀e∈actualOldOrdinaryOriginalEndReadList432 N M s y x r.2 p₁ d₁,e∈E) ∧
       (∀e∈actualOldOrdinaryOriginalEndReadList432 N M s y x' r.2 p₂ d₂,e∈E) then
      Real.exp (a*((ℓ₁+ℓ₂:ℕ):ℝ))*
      ‖actualOldOrdinaryOriginalDirectWeakMode432 N M s tail A B cut y x j₁ r.2 p₁ b₁ μ₁ d₁ c₁ e₁ m₁‖*
      ‖actualOldOrdinaryOriginalDirectWeakMode432 N M s tail A B cut y x' j₂ r.2 p₂ b₂ μ₂ d₂ c₂ e₂ m₂‖
    else 0

theorem actualOldOrdinaryOriginalWeakPairDom432(N M:ℕ)[NeZero N](s:ActualOrdinaryHistoryStep)
    (hNM:N=s.L*M)(hodd:s.L%2=1)(tail:List ActualOrdinaryHistoryStep)
    (A B:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)(E:Finset ((Fin 4→ZMod N)×Fin 4))
    (δ:ℝ)(hδ:0≤δ)(hE:∀e∈E,actualOldNativeRelativeChord432 (A e) (B e)≤δ)
    (xbase:LiftVector)(j₁ j₂:Fin 4)(p₁ p₂ b₁ b₂ m₁ m₂:Bool)
    (μ₁ μ₂:Fin 4)(a:ℝ)(u d:LiftVector)(c₁ e₁ c₂ e₂:Fin 3):
    let R:ℝ:=(s.L:ℝ)*((actualOrdinaryEllCoverLength432 u:ℝ)/(s.L:ℝ)+8)
    let M₁:=if m₁ then 2*δ*R else 1
    let M₂:=if m₂ then 2*δ*R else 1
    let W:=actualOldOrdinaryOriginalWeakPairWeighted432 N M s tail A B cut E xbase j₁ j₂
      p₁ p₂ b₁ b₂ m₁ m₂ μ₁ μ₂ a u d c₁ e₁ c₂ e₂
    0≤W ∧ W≤M₁*M₂*actualOldOrdinaryOriginalFreePairPhysicalWeighted432 s tail j₁ j₂
      p₁ p₂ b₁ b₂ μ₁ μ₂ a u d:=by
  let R:ℝ:=(s.L:ℝ)*((actualOrdinaryEllCoverLength432 u:ℝ)/(s.L:ℝ)+8)
  let M₁:=if m₁ then 2*δ*R else 1
  let M₂:=if m₂ then 2*δ*R else 1
  have hR:0≤R:=by unfold R;positivity
  have hM₁:0≤M₁:=by unfold M₁;split <;> positivity
  have hM₂:0≤M₂:=by unfold M₂;split <;> positivity
  dsimp only []
  unfold actualOldOrdinaryOriginalWeakPairWeighted432 actualOldOrdinaryOriginalFreePairPhysicalWeighted432
  constructor
  · apply Finset.sum_nonneg
    intro r _
    dsimp only []
    split <;> positivity
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    let x:Fin 4→ZMod N:=fun i=>((s.L:ℤ)*xbase i+(r.1 i).val:ℤ)
    let x':Fin 4→ZMod N:=fun i=>x i+(u i:ZMod N)
    let y:Fin 4→ZMod M:=fun i=>(xbase i-d i:ℤ)
    let z:=d+actualOldOrdinaryFineShiftCarry432 s.L r.1 u
    let r':=actualOldOrdinarySpinShiftEquiv432 s.L s.hL u r
    let d₁:=actualOldOrdinaryActualEndDisplacement432 (!p₁) d
    let d₂:=actualOldOrdinaryActualEndDisplacement432 (!p₂) z
    let S:ℝ:=1+(actualOrdinaryEllCoverLength432 z:ℝ)
    let ℓ₁:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 s.L r.1 d₁ p₁)
    let ℓ₂:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 s.L r'.1 d₂ p₂)
    let A₁:=actualOldOrdinaryOriginalDirectWeakMode432 N M s tail A B cut y x j₁ r.2 p₁ b₁ μ₁ d₁ c₁ e₁ m₁
    let A₂:=actualOldOrdinaryOriginalDirectWeakMode432 N M s tail A B cut y x' j₂ r.2 p₂ b₂ μ₂ d₂ c₂ e₂ m₂
    let C₁:=‖actualOldOrdinaryActualEndOrderRead432 s tail j₁ p₁ b₁ μ₁ d₁ r‖
    let C₂:=‖actualOldOrdinaryActualEndOrderRead432 s tail j₂ p₂ b₂ μ₂ d₂ r'‖
    let G:=Real.exp (a*((ℓ₁+ℓ₂:ℕ):ℝ))
    let H:Prop:=(∀e∈actualOldOrdinaryOriginalEndReadList432 N M s y x r.2 p₁ d₁,e∈E) ∧
       (∀e∈actualOldOrdinaryOriginalEndReadList432 N M s y x' r.2 p₂ d₂,e∈E)
    have hS:1≤S:=by unfold S;linarith [show 0≤(actualOrdinaryEllCoverLength432 z:ℝ) by positivity]
    have h₁:actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x r.2=r:=
      actualOldOrdinaryOriginalResidueAtLift432 N M s.L s.hL hNM xbase r.1 r.2
    have h₂:actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x' r.2=r':=by
      have hh:=actualOldOrdinaryOriginalFineResidueShift432 N M s.L s.hL hNM x u r.2
      rw [h₁] at hh
      exact hh
    have hLen:(ℓ₁:ℝ)≤R*S ∧ (ℓ₂:ℝ)≤R*S:=
      actualOldOrdinaryOriginalFreePathMomentBoth432 s.L s.hL hodd r.1 d u p₁ p₂
    dsimp only []
    split
    next hh=>
      have h:H:=hh
      change G*‖A₁‖*‖A₂‖≤M₁*M₂*(S^2*G*C₁*C₂)
      have hLen₁:(actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 s.L
          (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x r.2).1 d₁ p₁):ℝ)≤R*S:=by
        rw [h₁];exact hLen.1
      have hLen₂:(actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 s.L
          (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x' r.2).1 d₂ p₂):ℝ)≤R*S:=by
        rw [h₂];exact hLen.2
      have ha:=actualOldOrdinaryOriginalDirectWeakModeBound432 N M s tail A B cut y x j₁ r.2 p₁ b₁ μ₁ d₁ c₁ e₁ m₁
        δ R S hδ hR hS hLen₁ (fun e he=>hE e (h.1 e he))
      have hb:=actualOldOrdinaryOriginalDirectWeakModeBound432 N M s tail A B cut y x' j₂ r.2 p₂ b₂ μ₂ d₂ c₂ e₂ m₂
        δ R S hδ hR hS hLen₂ (fun e he=>hE e (h.2 e he))
      rw [h₁] at ha
      rw [h₂] at hb
      have ha':‖A₁‖≤C₁*M₁*S:=ha
      have hb':‖A₂‖≤C₂*M₂*S:=hb
      calc
        _≤G*(C₁*M₁*S)*(C₂*M₂*S):=by gcongr
        _=_:=by ring
    next hh=>
      change 0≤M₁*M₂*(S^2*G*C₁*C₂)
      positivity
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalWeakPairDom432
