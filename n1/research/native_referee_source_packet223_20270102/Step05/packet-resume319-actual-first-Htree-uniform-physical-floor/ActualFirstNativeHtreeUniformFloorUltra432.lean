import ActualFirstNativeUniformEnergyUltra432
import ActualFirstNativeHtreePositiveUltra432

/-! Actual uncut original physical active Htree = Ltreeᵀ Ltree has
the genuine before-period quadratic floor from its own complete
signed E1 row and finite physical root cover. This is not a supplied
spectral gap, selected Csym or old one-grid Q0 inverse. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeGroupedPathPrice851
open scoped Matrix BigOperators
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstNativeHtreeFloorConstant432(L Ppatch Btree:ℕ)(κ:ℝ):ℝ:=
  (actualFirstNativeFloorPrice432 L Ppatch Btree κ)^2*
  (actualFirstNativeFloorRowCap432 L Ppatch Btree:ℝ)*
  (actualFirstNativeFloorHitCap432 L Ppatch Btree:ℝ)

theorem actualFirstNativeTreeExtendEnergy432(F:ActualAuxiliaryForestPaths (N*2).val)
    (x:↥(actualFirstNativeTreeActive432 N F)→ℝ):
    (∑j:↥(actualFirstNativeTreeActive432 N F),x j^2)≤
      ∑q:Link (N*2).val×Fin 3,(actualFirstNativeTreeExtend432 N F x q)^2:=by
  classical
  let T:=actualFirstNativeTreeActive432 N F
  have hImg:(Finset.univ:Finset ↥T).image Subtype.val=T:=by
    ext q
    constructor
    · intro h
      obtain ⟨j,_,he⟩:=Finset.mem_image.mp h
      rw [←he]
      exact j.property
    · intro h
      exact Finset.mem_image.mpr ⟨⟨q,h⟩,Finset.mem_univ _,rfl⟩
  calc
    _=∑j:↥T,(actualFirstNativeTreeExtend432 N F x j.val)^2:=by
      apply Finset.sum_congr rfl
      intro j _
      have h:actualFirstNativeTreeExtend432 N F x j.val=x j:=by
        unfold actualFirstNativeTreeExtend432
        rw [dif_pos j.property]
      rw [h]
    _=∑q∈T,(actualFirstNativeTreeExtend432 N F x q)^2:=by
      calc
        _=∑q∈(Finset.univ:Finset ↥T).image Subtype.val,(actualFirstNativeTreeExtend432 N F x q)^2:=
          (Finset.sum_image Subtype.val_injective.injOn).symm
        _=_:=by rw [hImg]
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)

theorem actualFirstNativeUncutHtreeUniformFloor432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)
    (Ppatch Btree:ℕ)
    (hPeriod:2*actualFirstNativeFloorRadius432 L Ppatch Btree<(N*2).val)
    (hTreeBound:F.bound≤Btree)
    (hRoot:∀x,F.root x=actualFirstNativeHardRoot432 N cutF cutN
      (fineCenter L hL hNM (actualFirstNativeFinalParent432 N M L cutF cutN x)))
    (hPatch:∀h x i,|(S h).lift x i|≤(Ppatch:ℤ))
    (κ:ℝ)(hκ:0<κ)(x:↥(actualFirstNativeTreeActive432 N F)→ℝ):
    ∑j,x j^2≤actualFirstNativeHtreeFloorConstant432 L Ppatch Btree κ*
      (x⬝ᵥ(actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F*ᵥx)):=by
  let R:=actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F
  have hE:=actualFirstNativeUncutUniformEnergyFloor432 N M L J hL hNM cutF cutN S F Ppatch Btree
    hPeriod hTreeBound hRoot hPatch κ hκ (actualFirstNativeTreeExtend432 N F x)
    (fun y e he c=>actualFirstNativeTreeExtendForestZero432 N F x y e he c)
  have hA:∑j,x j^2≤∑q:Link (N*2).val×Fin 3,(actualFirstNativeTreeExtend432 N F x q)^2:=
    actualFirstNativeTreeExtendEnergy432 N F x
  change _≤actualFirstNativeHtreeFloorConstant432 L Ppatch Btree κ*(x⬝ᵥ((Rᵀ*R)*ᵥx))
  have hRead:R*ᵥx=actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ (actualFirstNativeTreeExtend432 N F x) 0:=
    actualFirstNativeUncutLtreeRead432 N M L J hL hNM cutF cutN S κ F x
  have hDot:x⬝ᵥ((Rᵀ*R)*ᵥx)=∑r,(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ (actualFirstNativeTreeExtend432 N F x) 0 r)^2:=by
    rw [←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,hRead]
    unfold dotProduct
    simp_rw [←pow_two]
  rw [hDot]
  unfold actualFirstNativeHtreeFloorConstant432
  exact hA.trans hE

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutHtreeUniformFloor432
