import ActualOldOrdinaryOriginalFreeEndEndpoint432
import ActualOldOrdinaryActualEndBothWeightedShellIncludingStartup432
/-! Actual historical direct free path length weights on both
common fine ends. Signed particle/hole read exactly selected by
the original recovered lift, not unknown sign. Fine-unit aL≤η/4
and true carry pay both exp(a |lift|) at cost exp(η/4*(U+8)).
This bridges the direct scalar Ep/Eh shell to actual original path
lengths; AP and adjoint factors separate exact unit bounds. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1400000

theorem actualOldOrdinaryOriginalFreePathWeightBoth432(L:ℕ)(hL:0<L)(hodd:L%2=1)
    (r:HistAlias L)(d u:LiftVector)(p₁ p₂:Bool)(a η:ℝ)(ha:0≤a)(hη:0<η)
    (haw:a*(L:ℝ)≤η/4):
    let c:=actualOldOrdinaryFineShiftCarry432 L r u
    let z:=d+c
    let r':=actualOldOrdinaryFineShiftResidue432 L hL r u
    let U:ℝ:=(actualOrdinaryEllCoverLength432 u:ℝ)/(L:ℝ)
    let ℓ₁:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 L r
      (actualOldOrdinaryActualEndDisplacement432 (!p₁) d) p₁)
    let ℓ₂:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 L r'
      (actualOldOrdinaryActualEndDisplacement432 (!p₂) z) p₂)
    Real.exp (a*(ℓ₁+ℓ₂:ℕ))≤Real.exp ((η/4)*(U+8))*Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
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
  have hlen:(ℓ₁:ℝ)+(ℓ₂:ℝ)≤(L:ℝ)*((actualOrdinaryEllCoverLength432 d:ℝ)+
        (actualOrdinaryEllCoverLength432 z:ℝ)+4):=by
    have h₁':(ℓ₁:ℝ)≤(L:ℝ)*(actualOrdinaryEllCoverLength432 d:ℝ)+2*(L:ℝ):=by exact_mod_cast h₁
    have h₂':(ℓ₂:ℝ)≤(L:ℝ)*(actualOrdinaryEllCoverLength432 z:ℝ)+2*(L:ℝ):=by exact_mod_cast h₂
    linarith
  change Real.exp (a*((ℓ₁+ℓ₂:ℕ):ℝ))≤_
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  calc
    _≤a*((L:ℝ)*((actualOrdinaryEllCoverLength432 d:ℝ)+(actualOrdinaryEllCoverLength432 z:ℝ)+4)):=
      mul_le_mul_of_nonneg_left hlen ha
    _=(a*(L:ℝ))*((actualOrdinaryEllCoverLength432 d:ℝ)+(actualOrdinaryEllCoverLength432 z:ℝ)+4):=by ring
    _≤(η/4)*((actualOrdinaryEllCoverLength432 d:ℝ)+(actualOrdinaryEllCoverLength432 z:ℝ)+4):=
      mul_le_mul_of_nonneg_right haw (by positivity)
    _≤_:=by nlinarith [mul_le_mul_of_nonneg_left hd (show 0≤η/4 by positivity)]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFreePathWeightBoth432
