import ActualOldNativeBareHTDCommonPhysicalFields432
import ActualNativePhysicalBareBlockReach432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {n:ℕ}[NeZero n]{Read:Type}

/-- The exact same finite-range original envelope pays the value on
all gauge fields. This is a value, not a derivative, estimate. -/
theorem actualNativeBareFixedRadiusGlobalValue432(A:Config n→Op n)(r:ℕ)
    (rm:Link n→List Read)(stride:ℕ)(a p q s:ℝ)(hp:0≤p)(hq:0≤q)(hs:0≤s)
    (U0 U:Config n)
    (hZero:∀V x y,r<actualOldNativeBareBlockDist432 x y→∀i j:Fin 4×Fin 3,A V (x,i.1,i.2) (y,j.1,j.2)=0)
    (h0:∀i j:Slot n,‖A U i j‖≤p):
    ∀i j (t:Unit) c d,
    ‖(actualOldNativeBarePhysicalBlockBank432 (A U) r rm stride a).coeff i j t c d‖≤
      (actualOldNativeBareFixedRadiusEnvelope432 (A U0) r rm stride a p q s hp hq hs).e0 i j t c d:=by
  intro i j t c d
  change ‖A U (i.1,i.2,c) (j.1,j.2,d)‖ ≤ (if actualOldNativeBareBlockDist432 i.1 j.1≤r then p else 0)
  split
  · exact h0 _ _
  · rw [hZero U i.1 j.1 (lt_of_not_ge ‹¬actualOldNativeBareBlockDist432 i.1 j.1≤r›) (i.2,c) (j.2,d),norm_zero]

/-- Global actual original H, slack T, and capped power D value banks;
in particular the D cap is part of the physical definition, no
near-identity gauge or uniform uncapped spectral assumption. -/
theorem actualNativeBareGlobalHTDValue432(cut:NativeSite n)(rm:Link n→List Read)
    (stride:ℕ)(a:ℝ)(k:ℕ)(U0 U:Config n)(h1 h2 t1 t2 d1 d2:ℝ)
    (hh1:0≤h1)(hh2:0≤h2)(ht1:0≤t1)(ht2:0≤t2)(hd1:0≤d1)(hd2:0≤d2):
    let M:=actualOldNativeBareHMass432
    let T:=actualOldNativeBareTMass432
    let D:=8*actualOldNativeBareBlockRho432^k
    (∀i j (t:Unit) c d,‖(actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutH432 cut U) 1 rm stride a).coeff i j t c d‖≤
      (actualOldNativeBareFixedRadiusEnvelope432 (actualOldNativeBareCutH432 cut U0) 1 rm stride a M h1 h2
        actualOldNativeBareHMassNonneg432 hh1 hh2).e0 i j t c d)∧
    (∀i j (t:Unit) c d,‖(actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutSlack432 cut U) 2 rm stride a).coeff i j t c d‖≤
      (actualOldNativeBareFixedRadiusEnvelope432 (actualOldNativeBareCutSlack432 cut U0) 2 rm stride a T t1 t2
        (le_trans (by norm_num) actualOldNativeBareTMassOneLe432) ht1 ht2).e0 i j t c d)∧
    (∀i j (t:Unit) c d,‖(actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutCappedPower432 cut U k) (2*k) rm stride a).coeff i j t c d‖≤
      (actualOldNativeBareFixedRadiusEnvelope432 (actualOldNativeBareCutCappedPower432 cut U0 k) (2*k) rm stride a D d1 d2
        (by dsimp [D,actualOldNativeBareBlockRho432];positivity) hd1 hd2).e0 i j t c d):=by
  intro M T D
  refine ⟨?_,?_,?_⟩
  · exact actualNativeBareFixedRadiusGlobalValue432 (actualOldNativeBareCutH432 cut) 1 rm stride a M h1 h2
      actualOldNativeBareHMassNonneg432 hh1 hh2 U0 U
      (fun V x y h i j=>congrFun (congrFun ((actualOldNativeBareCutHRange432 cut).zero V x y h) i) j)
      (fun i j=>actualOldNativeFinOpPriceEntry432 _ _ (actualOldNativeBareCutHPrice432 cut U) i j)
  · exact actualNativeBareFixedRadiusGlobalValue432 (actualOldNativeBareCutSlack432 cut) 2 rm stride a T t1 t2
      (le_trans (by norm_num) actualOldNativeBareTMassOneLe432) ht1 ht2 U0 U
      (fun V x y h i j=>congrFun (congrFun ((actualOldNativeBareCutSlackRange432 cut).zero V x y h) i) j)
      (fun i j=>actualOldNativeFinOpPriceEntry432 _ _ (actualOldNativeBareCutSlackPrice432 cut U) i j)
  · exact actualNativeBareFixedRadiusGlobalValue432 (fun V=>actualOldNativeBareCutCappedPower432 cut V k) (2*k) rm stride a D d1 d2
      (by dsimp [D,actualOldNativeBareBlockRho432];positivity) hd1 hd2 U0 U
      (fun V x y h i j=>actualOldNativeBareCappedPowerOutside432 cut V k x y h i j)
      (fun i j=>actualOldNativeBareCappedEntryPrice432 k ((actualOldNativeBareCutSlack432 cut U)^k) i.1 j.1 i.2 j.2)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeBareFixedRadiusGlobalValue432
#print axioms Step17Source.Occupied.Marked.actualNativeBareGlobalHTDValue432
