import Step05ActualFirstRegisteredRawEllOwnerClosure432
import OriginalActualNativeFaceSelectorBall851

/-! Literal registered first raw native distance and actual signed
compound physical parent; the raw native cardinality is not
replaced by a coarse projected ball. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {n:ℕ}[NeZero n]
theorem actualFirstToNativeSiteInjective432:
    Function.Injective (toNativeSite (m:=n)):=by
  intro x y h
  have e(i:Fin 4):coord x i=coord y i:=by
    have a:=congrArg ZMod.val (congrFun h i)
    apply Fin.ext
    simpa [toNativeSite,ZMod.val_natCast,Nat.mod_eq_of_lt (coord x i).isLt,
      Nat.mod_eq_of_lt (coord y i).isLt] using a
  rcases x with ⟨x0,x1,x2,x3⟩
  rcases y with ⟨y0,y1,y2,y3⟩
  have e0:x0=y0:=e 0
  have e1:x1=y1:=e 1
  have e2:x2=y2:=e 2
  have e3:x3=y3:=e 3
  simp [e0,e1,e2,e3]

theorem actualFirstRawNativeSupPath432(x y:Site n):
    ∃p:List Step,endSigned x p=y∧
      p.length≤4*XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (toNativeSite x) (toNativeSite y):=by
  obtain ⟨z,hz,hb⟩:=XuGap.ActualNativeFaceSelectorBall851.nativeSupSpec (toNativeSite x) (toNativeSite y)
  refine ⟨canonicalRoute z,?_,?_⟩
  · apply actualFirstToNativeSiteInjective432
    rw [←hz]
    funext i
    change actualOldNativeCoord432 (endSigned x (canonicalRoute z)) i=
      actualOldNativeCoord432 x i+(z i:ZMod n)
    rw [actualOldNativeCoordEndSigned432,canonicalRoute_net]
  · rw [canonicalRoute_length,show 4*XuGap.ActualNativeFaceSelectorBall851.nativeSupDist
        (toNativeSite x) (toNativeSite y)=
        ∑ _i:Fin 4,XuGap.ActualNativeFaceSelectorBall851.nativeSupDist
        (toNativeSite x) (toNativeSite y) by simp]
    exact Finset.sum_le_sum (fun i _=>by exact_mod_cast (hb i))

variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
(hNM:N.val=L*M.val)(h:ActualFirstSignedChannel432)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "RF" => RegisteredFace(N*2).val
local notation "Ph" => fun x=>compoundNativeParent N M L cutN
  (actualFirstSignedFineSiteAt432 N h (cutN+1) (siteEquiv (N*2) cutF x))

theorem actualFirstRegisteredSignedSelectorDistance432(p q:RF):
    dist (Ph p.1) (Ph q.1)≤4*registeredFaceDistance p q:=by
  obtain ⟨route,he,hl⟩:=actualFirstRawNativeSupPath432 q.1 p.1
  have hh:=actualFirstSignedPhysicalParentPathRadius432 L cutF cutN hNM h q.1 route
  rw [he,dist_comm] at hh
  exact hh.trans (by exact_mod_cast hl)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRegisteredSignedSelectorDistance432
