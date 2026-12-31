import Step05ActualFirstGeneratedAncillaryCounts432
import ActualFirstHardCompoundCrossing432

/-! Exact actual positive physical link-block and predictor location
anchors for original H200/H1. Read/negative/selector supports remain
larger and unchanged; location is NOT the entire query stencil. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.NativeSchwartz
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem actualFirstNativeUnitStepNear432 (y:NativeSite M.val)(i:Fin 4):
    nativeSupDist y (y+Paper.unitStep i)≤1:=by
  classical
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨fun j=>if i=j then 1 else 0,?_,?_⟩
  · funext j
    by_cases h:i=j <;>
      simp [torusShift,Paper.unitStep,Pi.add_apply,Pi.single_apply,h,eq_comm]
  · intro j
    change |if i=j then (1:ℤ) else 0|≤1
    split_ifs <;> norm_num

theorem actualFirstParentEndpointNear432
    (hNM:N.val=L*M.val)(e:Paper.Lattice(N*2)×Fin 4):
    nativeSupDist (compoundNativeParent N M L cutN e.1)
      (compoundNativeParent N M L cutN (e.1+Paper.unitStep e.2))≤1:=by
  classical
  have h:=actualFirstCompoundParentStep432 N M L cutN hNM e.1 e.2
  change compoundNativeParent N M L cutN (e.1+Paper.unitStep e.2)=
    _ at h
  rw [h]
  split_ifs
  · exact actualFirstNativeUnitStepNear432 M _ _
  · have hz:dist (compoundNativeParent N M L cutN e.1)
        (compoundNativeParent N M L cutN e.1)=0:=dist_self _
    change (nativeSupDist _ _:ℝ)=0 at hz
    have hz':nativeSupDist (compoundNativeParent N M L cutN e.1)
        (compoundNativeParent N M L cutN e.1)=0:=by exact_mod_cast hz
    omega

def actualFirstDetAnchors432 (e:Paper.Lattice(N*2)×Fin 4):Finset (NativeSite M.val):=
  {compoundNativeParent N M L cutN e.1,
   compoundNativeParent N M L cutN (e.1+Paper.unitStep e.2)}

def actualFirstTagAnchors432 :ActualReferenceTag M→Finset (NativeSite M.val)
  | .tree y=>{y}
  | .frame y=>{y}
  | .connector y i=>{y,y+Paper.unitStep i}

theorem actualFirstDetAnchorRep432 (hNM:N.val=L*M.val)(r:ℝ)(hr:1≤r)
    (e:Paper.Lattice(N*2)×Fin 4)(x:NativeSite M.val)
    (hx:x∈actualFirstDetAnchors432 N M L cutN e):
    dist (compoundNativeParent N M L cutN e.1) x≤38*r:=by
  classical
  simp only [actualFirstDetAnchors432,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with h|h
  · rw [h,dist_self];linarith
  · rw [h]
    have hn:=actualFirstParentEndpointNear432 N M L cutN hNM e
    change (nativeSupDist _ _:ℝ)≤38*r
    have hn':(nativeSupDist (compoundNativeParent N M L cutN e.1)
      (compoundNativeParent N M L cutN (e.1+Paper.unitStep e.2)):ℝ)≤1:=by exact_mod_cast hn
    linarith

theorem actualFirstTagAnchorRep432 (r:ℝ)(hr:1≤r)
    (q:ActualReferenceTag M)(x:NativeSite M.val)(hx:x∈actualFirstTagAnchors432 M q):
    dist (actualFirstTagBase432 M q) x≤38*r:=by
  classical
  cases q with
  | tree y=>simp [actualFirstTagAnchors432] at hx;rw [hx];simp [actualFirstTagBase432];linarith
  | frame y=>simp [actualFirstTagAnchors432] at hx;rw [hx];simp [actualFirstTagBase432];linarith
  | connector y i=>
    simp only [actualFirstTagAnchors432,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h|h
    · rw [h];simp [actualFirstTagBase432];linarith
    · rw [h]
      change (nativeSupDist y (y+Paper.unitStep i):ℝ)≤38*r
      have hn:(nativeSupDist y (y+Paper.unitStep i):ℝ)≤1:=by
        exact_mod_cast actualFirstNativeUnitStepNear432 M y i
      linarith

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstDetAnchorRep432
#print axioms Step17Source.Occupied.HardTwo.actualFirstTagAnchorRep432
