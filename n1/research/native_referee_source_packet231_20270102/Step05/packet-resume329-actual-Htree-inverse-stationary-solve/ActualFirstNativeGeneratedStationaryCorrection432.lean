import ActualFirstNativeGeneratedStationaryNormal432
import ActualFirstNativeGeneratedHtreePositive432

/-! Exact finite stationary solve of same literal first physical
uncut generated active E1. Its correction from any genuine active
field is minus the same actual Htree inverse applied to the exact
normal residual. No independent fitted inverse or stationary field. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance (F:ActualAuxiliaryForestPaths (N*2).val):DecidableEq ↥(actualFirstNativeTreeActive432 N F):=Classical.decEq _

def actualFirstNativeGeneratedStationary432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (κ:ℝ)(B:ActualFirstNativePotential432 M.val):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    ↥(actualFirstNativeTreeActive432 N F)→ℝ:=by
  classical
  let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
  exact -(actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F)⁻¹*ᵥ
    ((actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F)ᵀ*ᵥ
     (actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ 0 B))

theorem actualFirstNativeGeneratedStationaryNormalZero432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (P:ℕ)(hPeriod:2*actualFirstNativeFloorRadius432 L P (24*L+5)<(N*2).val)
    (hPatch:∀h x i,|(S h).lift x i|≤(P:ℤ))
    (κ:ℝ)(hκ:0<κ)(B:ActualFirstNativePotential432 M.val):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    let H:=actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F
    let Ltree:=actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F
    H*ᵥ(actualFirstNativeGeneratedStationary432 N M L J hL hNM cutF cutN S hardTag midTag κ B)+
      Ltreeᵀ*ᵥ(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ 0 B)=0:=by
  classical
  intro F H Ltree
  let g:=Ltreeᵀ*ᵥ(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ 0 B)
  have hp:=actualFirstNativeGeneratedHtreePositive432 N M L J hL hNM cutF cutN S hardTag midTag P hPeriod hPatch κ hκ
  change H.PosDef at hp
  have hdet:IsUnit H.det:=(Matrix.isUnit_iff_isUnit_det H).mp hp.isUnit
  change H*ᵥ(-(H⁻¹)*ᵥg)+g=0
  rw [Matrix.mulVec_mulVec,Matrix.mul_neg,Matrix.mul_nonsing_inv H hdet,Matrix.neg_mulVec,Matrix.one_mulVec,neg_add_cancel]

theorem actualFirstNativeGeneratedStationaryCorrection432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (P:ℕ)(hPeriod:2*actualFirstNativeFloorRadius432 L P (24*L+5)<(N*2).val)
    (hPatch:∀h x i,|(S h).lift x i|≤(P:ℤ))
    (κ:ℝ)(hκ:0<κ)(B:ActualFirstNativePotential432 M.val):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    let H:=actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F
    let Ltree:=actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F
    ∀x:↥(actualFirstNativeTreeActive432 N F)→ℝ,
      actualFirstNativeGeneratedStationary432 N M L J hL hNM cutF cutN S hardTag midTag κ B-x=
      -(H⁻¹)*ᵥ( Ltreeᵀ*ᵥ(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ (actualFirstNativeTreeExtend432 N F x) B)):=by
  classical
  intro F H Ltree x
  let g:=Ltreeᵀ*ᵥ(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ 0 B)
  have hp:=actualFirstNativeGeneratedHtreePositive432 N M L J hL hNM cutF cutN S hardTag midTag P hPeriod hPatch κ hκ
  change H.PosDef at hp
  have hdet:IsUnit H.det:=(Matrix.isUnit_iff_isUnit_det H).mp hp.isUnit
  have he:=actualFirstNativeActiveNormalResidual432 N M L J hL hNM cutF cutN S κ F x B
  change Ltreeᵀ*ᵥ(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ (actualFirstNativeTreeExtend432 N F x) B)=H*ᵥx+g at he
  rw [he]
  change (-(H⁻¹)*ᵥg)-x=-(H⁻¹)*ᵥ(H*ᵥx+g)
  have hM:-(H⁻¹)*ᵥ(H*ᵥx) = -x:=by
    rw [Matrix.mulVec_mulVec,Matrix.neg_mul,Matrix.nonsing_inv_mul H hdet,Matrix.neg_mulVec,Matrix.one_mulVec]
  rw [Matrix.mulVec_add,hM]
  abel
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeGeneratedStationaryNormalZero432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeGeneratedStationaryCorrection432
