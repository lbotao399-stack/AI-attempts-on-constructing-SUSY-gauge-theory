import ActualOldUncutPhysicalMixedWaveCoreUnified432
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

def actualOldDoubledFaceEquiv432:HistTwo×Fin 2≃HistDoubledTwo where
  toFun a:=registeredDoubledFace a.1 a.2
  invFun a:=match a with | .inl I=>(I,0) | .inr I=>(I,1)
  left_inv:=by rintro ⟨I,j⟩;fin_cases j <;> simp [registeredDoubledFace]
  right_inv:=by intro a;cases a <;> simp [registeredDoubledFace]

def actualOldCoarseColoredModeEquiv432(M:ℕ+):CC (RegisteredFace M.val)≃Site M.val×HistDoubledTwo×Fin 3 where
  toFun q:=(q.1.1,actualOldDoubledFaceEquiv432 (q.1.2,q.2.1),q.2.2)
  invFun r:=((r.1,(actualOldDoubledFaceEquiv432.symm r.2.1).1),
    (actualOldDoubledFaceEquiv432.symm r.2.1).2,r.2.2)
  left_inv q:=by rcases q with ⟨⟨x,I⟩,j,c⟩; simp
  right_inv r:=by rcases r with ⟨x,a,c⟩; simp

structure ActualOldFourierSymbolReceipt432 {A A':Type}(sym:FlatSymbol A A') where
  continuous:∀a b,ContinuousOn (fun p=>sym p a b) physicalMomentumBox
  seam:∀a b,ActualPhysicalSymbolCoordSeam432 (fun p=>sym p a b)
  reality:∀a b,∀p∈physicalMomentumBox,sym (-p) a b=star (sym p a b)
  absolute:∀a b,Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient sym z a b|)

def actualOldUncutCoarseMode432(m:LiftVector)(a:HistDoubledTwo)(c:Fin 3)
    (q:CC C):ℂ:=
  actualOldNativePeriodicWave432 m q.1.1*
    (if registeredDoubledFace q.1.2 q.2.1=a then 1 else 0)*
    (if q.2.2=c then 1 else 0)

theorem actualOldCoarseModeReduction432 (coef:Site M.val→HistDoubledTwo→Fin 3→ℝ)
    (m:LiftVector)(a:HistDoubledTwo)(c:Fin 3):
    (∑q:CC C,(coef q.1.1 (registeredDoubledFace q.1.2 q.2.1) q.2.2:ℂ)*
        actualOldUncutCoarseMode432 m a c q)=
      ∑y:Site M.val,(coef y a c:ℂ)*actualOldNativePeriodicWave432 m y:=by
  classical
  calc
    _=∑r:Site M.val×HistDoubledTwo×Fin 3,
      (coef r.1 r.2.1 r.2.2:ℂ)*actualOldNativePeriodicWave432 m r.1*
        (if r.2.1=a then 1 else 0)*(if r.2.2=c then 1 else 0):=by
      apply Fintype.sum_equiv (actualOldCoarseColoredModeEquiv432 M)
      intro q
      simp only [actualOldCoarseColoredModeEquiv432,actualOldDoubledFaceEquiv432,Equiv.coe_fn_mk,actualOldUncutCoarseMode432]
      ring_nf
    _=_:=by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro y _
      rw [Fintype.sum_prod_type]
      simp

theorem actualOldCoarseModeCanonicalAction432{A:Type}
    (sym:FlatSymbol A HistDoubledTwo)(h:ActualOldFourierSymbolReceipt432 sym)
    (m:LiftVector)(hm:actualPhysicalMeshMomentum432 M m∈physicalMomentumBox)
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
    exact actualOldCoarseModeReduction432 (fun y b c=>actualOldUncutFlatCanonical432 sym x y a0 b c0 c) m a c
  rw [hsum]
  exact actualOldUncutCanonicalOneWave432 sym m hm a0 a c0 c x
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
    exact actualOldCoarseModeReduction432 (fun y b c=>actualOldUncutFlatMf432 S step row x y a0 b c0 c) m a c
  rw [hsum]
  exact actualOldUncutMixedOneWave432 S step row m hm a0 a c0 c x f rfl
    ((h r).continuous a0 a) ((h r).seam a0 a) ((h r).reality a0 a) ((h r).absolute a0 a)

theorem actualOldUncutMModeRead432
    (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
      (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))))
    (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn S step row)))
    (m:LiftVector)(hm:actualPhysicalMeshMomentum432 M m∈physicalMomentumBox)
    (a:HistDoubledTwo)(c:Fin 3)(u:InputRow F B):
    (∑q:CC C,(actualOldUncutFlatM432 (N:=N) (M:=M) steps step row u q:ℂ)*actualOldUncutCoarseMode432 m a c q)=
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
  | inl f=>
    exact actualOldCoarseModeMixedAction432 (N:=N) steps step row hMf m hm
      (registeredDoubledFace f.1.2 f.2.1) a f.2.2 c f.1.1
  | inr b=>exact actualOldCoarseModeCanonicalAction432 _ hMn m hm b.1.2 a b.2 c b.1.1

theorem actualOldUncutNModeRead432
    (hN:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryN S step row)))
    (m:LiftVector)(hm:actualPhysicalMeshMomentum432 M m∈physicalMomentumBox)
    (a:HistDoubledTwo)(c:Fin 3)(u:K):
    (∑q:CC C,(actualOldUncutFlatN432 (M:=M) steps step row u q:ℂ)*actualOldUncutCoarseMode432 m a c q)=
      actualOldNativePeriodicWave432 m u.1*actualOrdinaryN S step row
        (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)) u.2.1 a*
          (if u.2.2=c then 1 else 0):=
  actualOldCoarseModeCanonicalAction432 _ hN m hm u.2.1 a u.2.2 c u.1

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldUncutMModeRead432
#print axioms Step17Source.Occupied.Marked.actualOldUncutNModeRead432
