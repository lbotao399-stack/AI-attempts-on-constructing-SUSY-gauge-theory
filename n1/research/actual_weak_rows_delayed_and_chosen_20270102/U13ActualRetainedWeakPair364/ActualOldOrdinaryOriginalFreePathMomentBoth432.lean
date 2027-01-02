import ActualOldOrdinaryOriginalFreePathWeightBoth432
/-! Same actual signed original lift moments on the common shifted
fine cell. Both actual path lengths cost one L·(U+8)·(1+|z|),
so two actual transport mismatches consume the one quadratic
moment already retained in the physical both-end shell. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryOriginalFreePathMomentBoth432(L:ℕ)(hL:0<L)(hodd:L%2=1)
    (r:HistAlias L)(d u:LiftVector)(p₁ p₂:Bool):
    let c:=actualOldOrdinaryFineShiftCarry432 L r u
    let z:=d+c
    let r':=actualOldOrdinaryFineShiftResidue432 L hL r u
    let U:ℝ:=(actualOrdinaryEllCoverLength432 u:ℝ)/(L:ℝ)
    let ℓ₁:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 L r
      (actualOldOrdinaryActualEndDisplacement432 (!p₁) d) p₁)
    let ℓ₂:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 L r'
      (actualOldOrdinaryActualEndDisplacement432 (!p₂) z) p₂)
    (ℓ₁:ℝ)≤(L:ℝ)*(U+8)*(1+(actualOrdinaryEllCoverLength432 z:ℝ)) ∧
    (ℓ₂:ℝ)≤(L:ℝ)*(U+8)*(1+(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  let c:=actualOldOrdinaryFineShiftCarry432 L r u
  let z:=d+c
  let r':=actualOldOrdinaryFineShiftResidue432 L hL r u
  let U:ℝ:=(actualOrdinaryEllCoverLength432 u:ℝ)/(L:ℝ)
  let ℓ₁:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 L r
      (actualOldOrdinaryActualEndDisplacement432 (!p₁) d) p₁)
  let ℓ₂:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 L r'
      (actualOldOrdinaryActualEndDisplacement432 (!p₂) z) p₂)
  have h₁:ℓ₁≤L*actualOrdinaryEllCoverLength432 d+2*L:=by
    have hh:=actualOldOrdinaryOriginalFreeLiftLength432 L hL hodd r
      (actualOldOrdinaryActualEndDisplacement432 (!p₁) d) p₁
    rw [actualOldOrdinaryActualEndDisplacementLength432] at hh
    exact hh
  have h₂:ℓ₂≤L*actualOrdinaryEllCoverLength432 z+2*L:=by
    have hh:=actualOldOrdinaryOriginalFreeLiftLength432 L hL hodd r'
      (actualOldOrdinaryActualEndDisplacement432 (!p₂) z) p₂
    rw [actualOldOrdinaryActualEndDisplacementLength432] at hh
    exact hh
  have hC:(actualOrdinaryEllCoverLength432 c:ℝ)≤U+4:=
    actualOldOrdinaryShiftCarryLengthReal432 L hL r u
  have hneg:actualOrdinaryEllCoverLength432 (-c)=actualOrdinaryEllCoverLength432 c:=
    actualOldOrdinaryActualEndDisplacementLength432 true c
  have hd:(actualOrdinaryEllCoverLength432 d:ℝ)≤(actualOrdinaryEllCoverLength432 z:ℝ)+U+4:=by
    have hh:=actualOldOrdinaryCoverLengthAdd432 z (-c)
    rw [hneg,show z + -c=d by dsimp [z];abel] at hh
    have hr:(actualOrdinaryEllCoverLength432 d:ℝ)≤(actualOrdinaryEllCoverLength432 z:ℝ)+
        (actualOrdinaryEllCoverLength432 c:ℝ):=by exact_mod_cast hh
    linarith
  have h₁':(ℓ₁:ℝ)≤(L:ℝ)*(actualOrdinaryEllCoverLength432 d:ℝ)+2*(L:ℝ):=by exact_mod_cast h₁
  have h₂':(ℓ₂:ℝ)≤(L:ℝ)*(actualOrdinaryEllCoverLength432 z:ℝ)+2*(L:ℝ):=by exact_mod_cast h₂
  have hU:0≤U:=by unfold U;positivity
  have hLr:0≤(L:ℝ):=by positivity
  have hZ:0≤(actualOrdinaryEllCoverLength432 z:ℝ):=by positivity
  have hZ':(actualOrdinaryEllCoverLength432 z:ℝ)+U+6≤(U+8)*(1+(actualOrdinaryEllCoverLength432 z:ℝ)):=by nlinarith
  have h₁'':(ℓ₁:ℝ)≤(L:ℝ)*((actualOrdinaryEllCoverLength432 z:ℝ)+U+6):=by
    linarith [mul_le_mul_of_nonneg_left hd hLr]
  have h₂'':(ℓ₂:ℝ)≤(L:ℝ)*((actualOrdinaryEllCoverLength432 z:ℝ)+U+6):=by
    nlinarith
  change (ℓ₁:ℝ)≤_ ∧ (ℓ₂:ℝ)≤_
  constructor <;> calc
    _≤(L:ℝ)*((actualOrdinaryEllCoverLength432 z:ℝ)+U+6):=by first | exact h₁'' | exact h₂''
    _≤(L:ℝ)*((U+8)*(1+(actualOrdinaryEllCoverLength432 z:ℝ))):=mul_le_mul_of_nonneg_left hZ' hLr
    _=_:=by ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFreePathMomentBoth432
