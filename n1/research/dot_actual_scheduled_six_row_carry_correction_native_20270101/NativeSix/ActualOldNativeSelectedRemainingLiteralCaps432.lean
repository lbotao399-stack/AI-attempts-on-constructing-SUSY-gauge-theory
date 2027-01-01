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
theorem actualOldNativeSelectedMfWeakColLiteral432(hNM:N.val=step.L*M.val)(hr:r≤R)(hδ:0≤δ)
    (q:CC C)(hWeak:actualOldPhysicalMixedColWeak432 step Ubar r δ q.1.1):
    ∑p:FC F,|registeredOrdinaryMf S step row Ubar R p.1.1 q.1.1 (registeredDoubledFace p.1.2 p.2.1)
      (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2-
      actualOldUncutFlatMf432 S step row p.1.1 q.1.1 (registeredDoubledFace p.1.2 p.2.1)
        (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2|≤
      36*(step.L:ℝ)^4*actualOldWeakMixedCap432 η K δ step.L r:=by
  let f:=fun p:Site N.val×HistDoubledTwo×Fin 3=>|registeredOrdinaryMf S step row Ubar R p.1 q.1.1
    p.2.1 (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2-
    actualOldUncutFlatMf432 S step row p.1 q.1.1 p.2.1
      (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2|
  calc
    _=∑p:FC F,f (p.1.1,registeredDoubledFace p.1.2 p.2.1,p.2.2):=rfl
    _=∑z:Site N.val×HistDoubledTwo×Fin 3,f z:=actualOldNativeDoubledPhysicalSumExplicit432 N.val f
    _≤_:=actualOldNativeMixedWeakColCap432 (N:=N) (M:=M) S step row Ubar R r δ η K hη hK hc hNM hr hδ
      q.1.1 (registeredDoubledFace q.1.2 q.2.1,q.2.2) hWeak

theorem actualOldNativeSelectedMfFlatRowLiteral432(p:FC F):
    ∑q:CC C,|actualOldUncutFlatMf432 S step row p.1.1 q.1.1
      (registeredDoubledFace p.1.2 p.2.1) (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2|≤
      36*(K/(step.L:ℝ)^2)*actualOldNativeLiftGeom432 η:=by
  let f:=fun q:Site M.val×HistDoubledTwo×Fin 3=>|actualOldUncutFlatMf432 S step row p.1.1 q.1
    (registeredDoubledFace p.1.2 p.2.1) q.2.1 p.2.2 q.2.2|
  calc
    _=∑q:CC C,f (q.1.1,registeredDoubledFace q.1.2 q.2.1,q.2.2):=rfl
    _=∑z:Site M.val×HistDoubledTwo×Fin 3,f z:=actualOldNativeDoubledPhysicalSumExplicit432 M.val f
    _≤_:=actualOldNativeMixedFlatRowCap432 (N:=N) (M:=M) S step row η K hη hK hc p.1.1
      (registeredDoubledFace p.1.2 p.2.1,p.2.2)

theorem actualOldNativeSelectedMfWeakRowLiteral432(hr:r≤R)(hδ:0≤δ)
    (p:FC F)(hWeak:actualOldPhysicalMixedRowWeak432 step Ubar r δ p.1.1):
    ∑q:CC C,|registeredOrdinaryMf S step row Ubar R p.1.1 q.1.1 (registeredDoubledFace p.1.2 p.2.1)
      (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2-
      actualOldUncutFlatMf432 S step row p.1.1 q.1.1 (registeredDoubledFace p.1.2 p.2.1)
        (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2|≤
      36*actualOldWeakMixedCap432 η K δ step.L r:=by
  let f:=fun q:Site M.val×HistDoubledTwo×Fin 3=>|registeredOrdinaryMf S step row Ubar R p.1.1 q.1
    (registeredDoubledFace p.1.2 p.2.1) q.2.1 p.2.2 q.2.2-
    actualOldUncutFlatMf432 S step row p.1.1 q.1 (registeredDoubledFace p.1.2 p.2.1) q.2.1 p.2.2 q.2.2|
  calc
    _=∑q:CC C,f (q.1.1,registeredDoubledFace q.1.2 q.2.1,q.2.2):=rfl
    _=∑z:Site M.val×HistDoubledTwo×Fin 3,f z:=actualOldNativeDoubledPhysicalSumExplicit432 M.val f
    _≤_:=actualOldNativeMixedWeakRowCap432 (N:=N) (M:=M) S step row Ubar R r δ η K hη hK hc hr hδ
      p.1.1 (registeredDoubledFace p.1.2 p.2.1,p.2.2) hWeak

omit hη hK hc in
theorem actualOldNativeSelectedSameFlatRowLiteral432 {A:Type}[Fintype A]
    (T:FlatSymbol A HistDoubledTwo)(η0 K0:ℝ)(hη0:0<η0)(hK0:0≤K0)
    (h0:∀z a b,|actualPhysicalFourierCoefficient T z a b|≤K0*Real.exp (-η0*((canonicalRoute z).length:ℝ)))
    (x:Site M.val)(a:A)(ca:Fin 3):
    ∑q:CC C,|actualOldUncutFlatCanonical432 T x q.1.1 a (registeredDoubledFace q.1.2 q.2.1) ca q.2.2|≤
      36*K0*actualOldNativeLiftGeom432 η0:=by
  let f:=fun q:Site M.val×HistDoubledTwo×Fin 3=>|actualOldUncutFlatCanonical432 T x q.1 a q.2.1 ca q.2.2|
  calc
    _=∑q:CC C,f (q.1.1,registeredDoubledFace q.1.2 q.2.1,q.2.2):=rfl
    _=∑z:Site M.val×HistDoubledTwo×Fin 3,f z:=actualOldNativeDoubledPhysicalSumExplicit432 M.val f
    _≤_:=by simpa [f,show Fintype.card HistDoubledTwo=12 by decide,show (3:ℝ)*12=36 by norm_num] using
      actualOldNativeSameFlatRowCap432 T η0 K0 hη0 hK0 h0 x a ca

omit hη hK hc in
theorem actualOldNativeSelectedSameWeakRowLiteral432 {A:Type}[Fintype A]
    (T:FlatSymbol A HistDoubledTwo)(η0 K0:ℝ)(hη0:0<η0)(hK0:0≤K0)
    (h0:∀z a b,|actualPhysicalFourierCoefficient T z a b|≤K0*Real.exp (-η0*((canonicalRoute z).length:ℝ)))
    (W:Config M.val)(R0 r0:ℕ)(hr:r0≤R0)(δ0:ℝ)(hδ:0≤δ0)
    (x:Site M.val)(a:A)(ca:Fin 3)(hWeak:actualOldPhysicalSameRowWeak432 W r0 δ0 x):
    ∑q:CC C,|actualCanonicalGaugeCoefficient T W R0 x q.1.1 a (registeredDoubledFace q.1.2 q.2.1) ca q.2.2-
      actualOldUncutFlatCanonical432 T x q.1.1 a (registeredDoubledFace q.1.2 q.2.1) ca q.2.2|≤
      36*actualOldWeakSameCap432 η0 K0 δ0 r0:=by
  let f:=fun q:Site M.val×HistDoubledTwo×Fin 3=>|actualCanonicalGaugeCoefficient T W R0 x q.1 a q.2.1 ca q.2.2-
    actualOldUncutFlatCanonical432 T x q.1 a q.2.1 ca q.2.2|
  calc
    _=∑q:CC C,f (q.1.1,registeredDoubledFace q.1.2 q.2.1,q.2.2):=rfl
    _=∑z:Site M.val×HistDoubledTwo×Fin 3,f z:=actualOldNativeDoubledPhysicalSumExplicit432 M.val f
    _≤_:=by simpa [f,show Fintype.card HistDoubledTwo=12 by decide,show (3:ℝ)*12=36 by norm_num] using
      actualOldNativeSameWeakRowCap432 T η0 K0 hη0 hK0 h0 W R0 r0 hr δ0 hδ x a ca hWeak

omit hη hK hc in
theorem actualOldNativeSelectedNoiseCutColLiteral432
    (T:FlatSymbol (Fin 4) HistDoubledTwo)(η0 K0:ℝ)(hη0:0<η0)(hK0:0≤K0)
    (h0:∀z a b,|actualPhysicalFourierCoefficient T z a b|≤K0*Real.exp (-η0*((canonicalRoute z).length:ℝ)))
    (W:Config M.val)(R0:ℕ)(q:CC C):
    ∑p:BC (RegisteredBond M.val),|actualCanonicalGaugeCoefficient T W R0 p.1.1 q.1.1 p.1.2
      (registeredDoubledFace q.1.2 q.2.1) p.2 q.2.2|≤12*K0*actualOldNativeLiftGeom432 η0:=by
  let f:=fun p:Site M.val×Fin 4×Fin 3=>|actualCanonicalGaugeCoefficient T W R0 p.1 q.1.1
    p.2.1 (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2|
  calc
    _=∑p:BC (RegisteredBond M.val),f (p.1.1,p.1.2,p.2):=rfl
    _=∑z:Site M.val×Fin 4×Fin 3,f z:=actualOldNativeBCPhysicalSum432 M.val f
    _≤_:=by simpa [f,show (3:ℝ)*4=12 by norm_num] using
      actualOldNativeSameCutColumnCap432 T η0 K0 hη0 hK0 h0 W R0 q.1.1 (registeredDoubledFace q.1.2 q.2.1) q.2.2

omit hη hK hc in
theorem actualOldNativeSelectedNoiseWeakColLiteral432
    (T:FlatSymbol (Fin 4) HistDoubledTwo)(η0 K0:ℝ)(hη0:0<η0)(hK0:0≤K0)
    (h0:∀z a b,|actualPhysicalFourierCoefficient T z a b|≤K0*Real.exp (-η0*((canonicalRoute z).length:ℝ)))
    (W:Config M.val)(R0 r0:ℕ)(hr:r0≤R0)(δ0:ℝ)(hδ:0≤δ0)
    (q:CC C)(hWeak:actualOldPhysicalSameColWeak432 W r0 δ0 q.1.1):
    ∑p:BC (RegisteredBond M.val),|actualCanonicalGaugeCoefficient T W R0 p.1.1 q.1.1 p.1.2
      (registeredDoubledFace q.1.2 q.2.1) p.2 q.2.2-
      actualOldUncutFlatCanonical432 T p.1.1 q.1.1 p.1.2 (registeredDoubledFace q.1.2 q.2.1) p.2 q.2.2|≤
      12*actualOldWeakSameCap432 η0 K0 δ0 r0:=by
  let f:=fun p:Site M.val×Fin 4×Fin 3=>|actualCanonicalGaugeCoefficient T W R0 p.1 q.1.1
    p.2.1 (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2-
    actualOldUncutFlatCanonical432 T p.1 q.1.1 p.2.1 (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2|
  calc
    _=∑p:BC (RegisteredBond M.val),f (p.1.1,p.1.2,p.2):=rfl
    _=∑z:Site M.val×Fin 4×Fin 3,f z:=actualOldNativeBCPhysicalSum432 M.val f
    _≤_:=by
      simpa [f,show (3:ℝ)*4=12 by norm_num] using
        (actualOldNativeSameWeakColCap432 T η0 K0 hη0 hK0 h0 W R0 r0 hr δ0 hδ q.1.1
          (registeredDoubledFace q.1.2 q.2.1) q.2.2 hWeak)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedMfWeakColLiteral432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedMfWeakRowLiteral432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedSameWeakRowLiteral432

#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedMfFlatRowLiteral432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedSameFlatRowLiteral432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedNoiseCutColLiteral432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedNoiseWeakColLiteral432
