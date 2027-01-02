import ActualFirstNativeGeneratedGaugeField432
import ActualFirstGeneratedNativeHtreeFloor432

/-! Literal finite actual first full E1 on the generated active slice.
Affine forcing uses same original coarse B and real full physical rows;
normal precision is same original Htree from actual active Ltree. No
independent fitted stationary solution or replacement Gram. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstNativeUncutE1AffineSplit432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(A:ActualFirstNativePotential432 (N*2).val)(B:ActualFirstNativePotential432 M.val):
    actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A B=
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A 0+
        actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ 0 B:=by
  funext r
  rcases r with p|p
  · simp only [actualFirstNativeUncutE1432,Pi.add_apply]
    simp [curl]
  · have hzB:actualFirstNativeSignedCoarsePotential432 M p.1 0 p.2=0:=by unfold actualFirstNativeSignedCoarsePotential432;split_ifs <;> simp
    have hzA:actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S p.1 0 p.2.1 p.2.2=0:=
      (actualFirstNativeSharedQ1LinearMap432 N M L J hL hNM cutF cutN S p.1 p.2.1 p.2.2).map_zero
    simp only [actualFirstNativeUncutE1432,Pi.add_apply,hzB,hzA]
    ring

theorem actualFirstNativeActiveE1Affine432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(F:ActualAuxiliaryForestPaths (N*2).val)(x:↥(actualFirstNativeTreeActive432 N F)→ℝ)
    (B:ActualFirstNativePotential432 M.val):
    actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ (actualFirstNativeTreeExtend432 N F x) B=
      (actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F)*ᵥx+
        actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ 0 B:=by
  rw [actualFirstNativeUncutE1AffineSplit432,←actualFirstNativeUncutLtreeRead432]

theorem actualFirstNativeGeneratedActiveRepresentation432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (A:ActualFirstNativePotential432 (N*2).val):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    let Ag:=actualFirstNativeGeneratedGaugeField432 N M L hL hNM cutF cutN hardTag midTag A
    actualFirstNativeTreeExtend432 N F (fun j=>Ag j.val)=Ag:=by
  classical
  let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
  let Ag:=actualFirstNativeGeneratedGaugeField432 N M L hL hNM cutF cutN hardTag midTag A
  change actualFirstNativeTreeExtend432 N F (fun j=>Ag j.val)=Ag
  funext q
  unfold actualFirstNativeTreeExtend432
  split_ifs with hq
  · rfl
  · have he:q.1∈actualFirstNativeForestStored432 N F:=by
      by_contra hn
      exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    unfold actualFirstNativeForestStored432 at he
    obtain ⟨x,_,he⟩:=Finset.mem_biUnion.mp he
    exact (actualFirstNativeGeneratedGaugeTreeZero432 N M L hL hNM cutF cutN hardTag midTag A x q.1 (List.mem_toFinset.mp he) q.2).symm

theorem actualFirstNativeActiveNormalResidual432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(F:ActualAuxiliaryForestPaths (N*2).val)(x:↥(actualFirstNativeTreeActive432 N F)→ℝ)
    (B:ActualFirstNativePotential432 M.val):
    let Ltree:=actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F
    Ltreeᵀ*ᵥ(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ (actualFirstNativeTreeExtend432 N F x) B)=
      actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F*ᵥx+
        Ltreeᵀ*ᵥ(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ 0 B):=by
  dsimp only
  rw [actualFirstNativeActiveE1Affine432,Matrix.mulVec_add,Matrix.mulVec_mulVec]
  rfl
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeActiveE1Affine432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeGeneratedActiveRepresentation432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeActiveNormalResidual432
