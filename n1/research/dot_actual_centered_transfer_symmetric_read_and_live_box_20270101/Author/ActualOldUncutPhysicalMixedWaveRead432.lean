import ActualOldUncutPhysicalCanonicalWaveRead432

/-! Actual uncut physical mixed M_f native matrix wave action.
One fixed fine row has true centered residue and literal coarse
parent. Complete lifted coefficient sum equals the actual
MfCell symbol at the coarse physical mesh, no extra L^4.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualOldNativeSiteEquiv432(M:ℕ+):Site M.val≃NativeSite M.val where
  toFun:=toNativeSite
  invFun s:=
    (⟨(s 0).val,ZMod.val_lt _⟩,⟨(s 1).val,ZMod.val_lt _⟩,
      ⟨(s 2).val,ZMod.val_lt _⟩,⟨(s 3).val,ZMod.val_lt _⟩)
  left_inv x:=by rcases x with ⟨x0,x1,x2,x3⟩;simp [toNativeSite,coord,ZMod.val_natCast_of_lt]
  right_inv s:=by
    funext i
    fin_cases i <;> simp [toNativeSite,coord,ZMod.natCast_zmod_val]

theorem actualOldMixedCellHitEndpoint432(p:NativeSite M.val)(z:LiftVector)(y:Site M.val):
    registeredCellHit p z y↔toNativeSite y=actualOrdinaryPeriodicLift p z:=by
  constructor
  · intro h
    funext i
    exact (h i).symm
  · intro h i
    exact (congrFun h i).symm

theorem actualOldMixedCellHitUniqueEq432(p:NativeSite M.val)(z:LiftVector)(y:Site M.val):
    registeredCellHit p z y↔y=(actualOldNativeSiteEquiv432 M).symm (actualOrdinaryPeriodicLift p z):=by
  rw [actualOldMixedCellHitEndpoint432]
  exact (actualOldNativeSiteEquiv432 M).apply_eq_iff_eq_symm_apply

variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)

theorem actualOldUncutMixedOneWave432(m:LiftVector)
    (hM:actualPhysicalMeshMomentum432 M m∈physicalMomentumBox)
    (a b:HistDoubledTwo)(ca cb:Fin 3)(x:Site N.val)
    (letF:FlatSymbol HistDoubledTwo HistDoubledTwo)
    (hF:letF=restrictActualRealMomentum (actualOrdinaryMfCell S step row
      (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x))))
    (hc:ContinuousOn (fun p=>letF p a b) physicalMomentumBox)
    (hs:ActualPhysicalSymbolCoordSeam432 (fun p=>letF p a b))
    (hR:∀p∈physicalMomentumBox,letF (-p) a b=star (letF p a b))
    (hAbs:Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient letF z a b|)):
    (∑y:Site M.val,(actualOldUncutFlatMf432 S step row x y a b ca cb:ℂ)*
      actualOldNativePeriodicWave432 m y)=
      actualPhysicalCenteredMeshWave432 M m 0 (nativeCenteredParent step.L x)*
      letF (actualPhysicalMeshMomentum432 M m) a b*(if ca=cb then 1 else 0):=by
  classical
  let p:=nativeCenteredParent (m:=M.val) step.L x
  let f:=fun z:LiftVector=>actualPhysicalFourierCoefficient letF z a b
  let δ:ℂ:=if ca=cb then 1 else 0
  let ψ:=fun y:Site M.val=>actualOldNativePeriodicWave432 m y
  let ψ0:=actualPhysicalCenteredMeshWave432 M m 0 p
  let g:=fun z:LiftVector=>((f z):ℂ)*Complex.exp
    (Complex.I*(dotLift (actualPhysicalMeshMomentum432 M m) z:ℂ))
  have hsum:HasSum g (letF (actualPhysicalMeshMomentum432 M m) a b):=
    actualPhysicalSymbolFourierHasSum432 (fun p=>letF p a b) hc hs hR hAbs
      ⟨actualPhysicalMeshMomentum432 M m,hM⟩
  have hSumm:∀y:Site M.val,Summable (fun z:LiftVector=>
      (if registeredCellHit p z y then (f z:ℂ)*δ else 0)*ψ y):=by
    intro y
    apply Summable.of_norm_bounded hAbs
    intro z
    by_cases hz:registeredCellHit p z y <;> by_cases hd:ca=cb <;>
      simp [hz,δ,hd,ψ,actualOldNativeWaveNorm432,Complex.norm_real,Real.norm_eq_abs,f]
  have he:∀y:Site M.val,(actualOldUncutFlatMf432 S step row x y a b ca cb:ℂ)*ψ y=
      ∑'z:LiftVector,(if registeredCellHit p z y then (f z:ℂ)*δ else 0)*ψ y:=by
    intro y
    unfold actualOldUncutFlatMf432
    rw [←hF,Complex.ofReal_tsum,tsum_mul_right]
    congr 1
    funext z
    by_cases h:registeredCellHit p z y <;> by_cases hd:ca=cb <;> simp [h,hd,f,δ,p]
  simp_rw [he]
  rw [←tsum_sum (fun y _=>hSumm y)]
  have hstrike:∀z:LiftVector,(∑y:Site M.val,(if registeredCellHit p z y then (f z:ℂ)*δ else 0)*ψ y)=
      ψ0*g z*δ:=by
    intro z
    let y0:Site M.val:=(actualOldNativeSiteEquiv432 M).symm (actualOrdinaryPeriodicLift p z)
    rw [Finset.sum_eq_single y0]
    · have hy:registeredCellHit p z y0:=(actualOldMixedCellHitUniqueEq432 p z y0).2 rfl
      have hread:toNativeSite y0=actualOrdinaryPeriodicLift p z:=
        (actualOldNativeSiteEquiv432 M).apply_symm_apply _
      simp [hy,ψ,actualOldNativePeriodicWave432,hread,g,ψ0,
        actualPhysicalCenteredMeshWaveShift432]
      ring
    · intro y _ hy
      rw [if_neg (fun hh=>hy ((actualOldMixedCellHitUniqueEq432 p z y).1 hh)),zero_mul]
    · simp
  simp_rw [hstrike]
  rw [tsum_mul_right,tsum_mul_left,hsum.tsum_eq]
  rfl
end
end Step17Source.Occupied.Marked
