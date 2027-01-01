import ActualOldNativeMixedCutRowCap432
import ActualOldNativeSameCutRowCap432
import ActualOldNativeSelectedMfColLiteral432

/-! Remaining actual registered physical FC/CC and BC reindices.
Use literal positive original chart sums, not matrix type coercions
or an independent coefficient normalization. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F"=>RegisteredFace N.val
local notation "C"=>RegisteredFace M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (Ubar:Config N.val)(R r:ℕ)(δ η K:ℝ)(hη:0<η)(hK:0≤K)
variable (hc:∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤
      K/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ)))
include hη hK hc
theorem actualOldNativeSelectedMfCutRowLiteral432(p:FC F):
    ∑q:CC C,|registeredOrdinaryMf S step row Ubar R p.1.1 q.1.1
      (registeredDoubledFace p.1.2 p.2.1) (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2|≤
      36*(K/(step.L:ℝ)^2)*actualOldNativeLiftGeom432 η:=by
  let f:=fun q:Site M.val×HistDoubledTwo×Fin 3=>|registeredOrdinaryMf S step row Ubar R p.1.1 q.1
    (registeredDoubledFace p.1.2 p.2.1) q.2.1 p.2.2 q.2.2|
  calc
    _=∑q:CC C,f (q.1.1,registeredDoubledFace q.1.2 q.2.1,q.2.2):=rfl
    _=∑z:Site M.val×HistDoubledTwo×Fin 3,f z:=actualOldNativeDoubledPhysicalSumExplicit432 M.val f
    _≤_:=actualOldNativeMixedCutRowCap432 (N:=N) (M:=M) S step row Ubar R η K hη hK hc p.1.1
      (registeredDoubledFace p.1.2 p.2.1,p.2.2)

omit hη hK hc in
theorem actualOldNativeSelectedSameCutRowLiteral432 {A:Type}[Fintype A]
    (T:FlatSymbol A HistDoubledTwo)(η0 K0:ℝ)(hη0:0<η0)(hK0:0≤K0)
    (h0:∀z a b,|actualPhysicalFourierCoefficient T z a b|≤K0*Real.exp (-η0*((canonicalRoute z).length:ℝ)))
    (W:Config M.val)(R0:ℕ)(x:Site M.val)(a:A)(ca:Fin 3):
    ∑q:CC C,|actualCanonicalGaugeCoefficient T W R0 x q.1.1 a (registeredDoubledFace q.1.2 q.2.1) ca q.2.2|≤
      36*K0*actualOldNativeLiftGeom432 η0:=by
  let f:=fun q:Site M.val×HistDoubledTwo×Fin 3=>|actualCanonicalGaugeCoefficient T W R0 x q.1 a q.2.1 ca q.2.2|
  calc
    _=∑q:CC C,f (q.1.1,registeredDoubledFace q.1.2 q.2.1,q.2.2):=rfl
    _=∑z:Site M.val×HistDoubledTwo×Fin 3,f z:=actualOldNativeDoubledPhysicalSumExplicit432 M.val f
    _≤_:=by simpa [f,show Fintype.card HistDoubledTwo=12 by decide,show (3:ℝ)*12=36 by norm_num] using
      actualOldNativeSameCutRowCap432 T η0 K0 hη0 hK0 h0 W R0 x a ca

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedMfCutRowLiteral432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedSameCutRowLiteral432
