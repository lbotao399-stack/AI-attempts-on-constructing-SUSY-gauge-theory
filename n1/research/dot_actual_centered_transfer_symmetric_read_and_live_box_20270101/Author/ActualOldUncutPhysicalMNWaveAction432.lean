import ActualOldUncutPhysicalNativeDFT432
import ActualOldRegisteredPhysicalAbsoluteRowReceipts432

/-! Actual uncut M/N fields acting on the literal registered
doubled-face/color gauge wave. The only analytic input is the
actual absolute real Fourier coefficient identity, not any
Gram or linear transfer assumption. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val

structure ActualOldFourierSymbolReceipt432 {A B:Type}(sym:FlatSymbol A B) where
  continuous:∀a b,ContinuousOn (fun p=>sym p a b) physicalMomentumBox
  seam:∀a b,ActualPhysicalSymbolCoordSeam432 (fun p=>sym p a b)
  reality:∀a b,∀p∈physicalMomentumBox,sym (-p) a b=star (sym p a b)
  absolute:∀a b,Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient sym z a b|)

def actualOldUncutCoarseMode432(m:LiftVector)(a:HistDoubledTwo)(c:Fin 3)
    (q:CC C):ℂ:=
  actualOldNativePeriodicWave432 m q.1.1*
    (if registeredDoubledFace q.1.2 q.2.1=a then 1 else 0)*
    (if q.2.2=c then 1 else 0)

theorem actualOldCoarseModeCanonicalAction432{A:Type}
    (sym:FlatSymbol A HistDoubledTwo)(h:ActualOldFourierSymbolReceipt432 sym)
    (cut:Paper.Lattice M)(m:LiftVector)(hm:actualPhysicalMeshMomentum432 M m∈physicalMomentumBox)
    (a0:A)(a:HistDoubledTwo)(c0 c:Fin 3)(x:Site M.val):
    (∑q:CC C,(actualOldUncutFlatCanonical432 sym x q.1.1 a0
      (registeredDoubledFace q.1.2 q.2.1) c0 q.2.2:ℂ)*
        actualOldUncutCoarseMode432 m a c q)=
      actualOldNativePeriodicWave432 m x*sym (actualPhysicalMeshMomentum432 M m) a0 a*
        (if c0=c then 1 else 0):=by
  classical
  have hsum:(∑q:CC C,(actualOldUncutFlatCanonical432 sym x q.1.1 a0
      (registeredDoubledFace q.1.2 q.2.1) c0 q.2.2:ℂ)*
        actualOldUncutCoarseMode432 m a c q)=
      ∑y:Site M.val,(actualOldUncutFlatCanonical432 sym x y a0 a c0 c:ℂ)*
        actualOldNativePeriodicWave432 m y:=by
    unfold actualOldUncutCoarseMode432
    simp only [Fintype.sum_prod_type]
    simp_rw [←mul_assoc]
    apply Finset.sum_congr rfl
    intro y _
    rw [←Fintype.sum_prod_type]
    rw [←Fintype.sum_equiv actualOldDoubledFaceEquiv432 _ _ (fun _=>rfl)]
    simp
  rw [hsum]
  exact actualOldUncutCanonicalOneWave432 sym cut m hm a0 a c0 c x
    (h.continuous a0 a) (h.seam a0 a) (h.reality a0 a) (h.absolute a0 a)

variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps

theorem actualOldCoarseModeMixedAction432
    (h:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
      (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))))
    (m:LiftVector)(hm:actualPhysicalMeshMomentum432 M m∈physicalMomentumBox)
    (a0 a:HistDoubledTwo)(c0 c:Fin 3)(x:Site N.val):
    (∑q:CC C,(actualOldUncutFlatMf432 S step row x q.1.1 a0
      (registeredDoubledFace q.1.2 q.2.1) c0 q.2.2:ℂ)*
        actualOldUncutCoarseMode432 m a c q)=
      actualPhysicalCenteredMeshWave432 M m 0 (nativeCenteredParent step.L x)*
      actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L
        (registeredResidue step.L step.hL x))
        (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)) a0 a*
          (if c0=c then 1 else 0):=by
  classical
  let r:=registeredResidue step.L step.hL x
  let f:=restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))
  have hsum:(∑q:CC C,(actualOldUncutFlatMf432 S step row x q.1.1 a0
      (registeredDoubledFace q.1.2 q.2.1) c0 q.2.2:ℂ)*
        actualOldUncutCoarseMode432 m a c q)=
      ∑y:Site M.val,(actualOldUncutFlatMf432 S step row x y a0 a c0 c:ℂ)*
        actualOldNativePeriodicWave432 m y:=by
    unfold actualOldUncutCoarseMode432
    simp only [Fintype.sum_prod_type]
    simp_rw [←mul_assoc]
    -- each y finite sum over the same actual doubled and color key.
    apply Finset.sum_congr rfl
    intro y _
    rw [←Fintype.sum_prod_type]
    rw [←Fintype.sum_equiv actualOldDoubledFaceEquiv432 _ _ (fun _=>rfl)]
    simp
  rw [hsum]
  exact actualOldUncutMixedOneWave432 S step row m hm a0 a c0 c x f rfl
    ((h r).continuous a0 a) ((h r).seam a0 a) ((h r).reality a0 a) ((h r).absolute a0 a)

theorem actualOldUncutMModeRead432
    (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
      (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))))
    (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn S step row)))
    (cutC:Paper.Lattice M)(m:LiftVector)(hm:actualPhysicalMeshMomentum432 M m∈physicalMomentumBox)
    (a:HistDoubledTwo)(c:Fin 3)(u:InputRow F B):
    actualPhysicalComplexMatrixAction432 (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row)
      (actualOldUncutCoarseMode432 m a c) u=
    match u with
    | .inl f=>actualPhysicalCenteredMeshWave432 M m 0 (nativeCenteredParent step.L f.1.1)*
      actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L
        (registeredResidue step.L step.hL f.1.1))
        (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ))
        (registeredDoubledFace f.1.2 f.2.1) a*(if f.2.2=c then 1 else 0)
    | .inr b=>actualOldNativePeriodicWave432 m b.1.1*
      actualOrdinaryMn S step row (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ))
        b.1.2 a*(if b.2=c then 1 else 0):=by
  cases u with
  | inl f=>exact actualOldCoarseModeMixedAction432 steps step row hMf m hm
      (registeredDoubledFace f.1.2 f.2.1) a f.2.2 c f.1.1
  | inr b=>exact actualOldCoarseModeCanonicalAction432 _ hMn cutC m hm b.1.2 a b.2 c b.1.1

theorem actualOldUncutNModeRead432
    (hN:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryN S step row)))
    (cutC:Paper.Lattice M)(m:LiftVector)(hm:actualPhysicalMeshMomentum432 M m∈physicalMomentumBox)
    (a:HistDoubledTwo)(c:Fin 3)(u:K):
    actualPhysicalComplexMatrixAction432 (actualOldUncutFlatN432 (M:=M) steps step row)
      (actualOldUncutCoarseMode432 m a c) u=
      actualOldNativePeriodicWave432 m u.1*actualOrdinaryN S step row
        (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)) u.2.1 a*
          (if u.2.2=c then 1 else 0):=
  actualOldCoarseModeCanonicalAction432 _ hN cutC m hm u.2.1 a u.2.2 c u.1

end
end Step17Source.Occupied.Marked
