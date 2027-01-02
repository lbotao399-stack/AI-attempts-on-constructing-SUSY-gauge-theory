import ActualFirstPermittedCompoundRouteLength432
import ActualPermittedCompoundForestPrefixCore432

/-! Actual permitted generated Paper forest transported to the precise
native raw physical cut. Root and paths are exactly the original fixed
hard coordinate order + selected ordinary MID block orders. The
before-period bound is 24L+5 from the actual signed route recursion.
No new fitted tree. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
set_option maxHeartbeats 3000000
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstGeneratedNativePaperStep432(cutF:Paper.Lattice (N*2))
    (x:Site (N*2).val)(s:Step):
    siteEquiv (N*2) cutF (stepEnd x s)=actualOccupiedPaperEnd (siteEquiv (N*2) cutF x) s:=by
  rcases s with i|i
  · exact advance_equal (N*2) cutF x i
  · change siteEquiv (N*2) cutF (retreat x i)=siteEquiv (N*2) cutF x-Paper.unitStep i
    have h:=advance_equal (N*2) cutF (retreat x i) i
    rw [advance_retreat] at h
    rw [h]
    abel

theorem actualFirstGeneratedNativePaperRoute432(cutF:Paper.Lattice (N*2))
    (x:Site (N*2).val)(p:List Step):
    siteEquiv (N*2) cutF (endSigned x p)=
      actualOccupiedPaperRouteEnd (siteEquiv (N*2) cutF x) p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp only [endSigned,actualOccupiedPaperRouteEnd,ih,actualFirstGeneratedNativePaperStep432]

def actualFirstPermittedGeneratedNativeForest432(hL:0<L)(hNM:N.val=L*M.val)
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M):
    ActualAuxiliaryForestPaths (N*2).val:=by
  let E:=siteEquiv (N*2) cutF
  let T:=actualPermittedCompoundForest432 N M L hL hNM cutN hardTag midTag
  exact {
    root:=fun x=>E.symm (T.root (E x))
    route:=fun x=>T.route (E x)
    endpoint:=by
      intro x
      apply E.injective
      rw [actualFirstGeneratedNativePaperRoute432,Equiv.apply_symm_apply,T.endpoint]
    rootPath:=by
      intro x hx
      exact T.root_path (E x) (by
        apply_fun E at hx
        simpa using hx)
    bound:=24*L+5
    length_bound:=fun x=>actualFirstPermittedCompoundRouteLength432 N M L hL cutN hardTag midTag (E x) }

theorem actualFirstPermittedGeneratedNativeRoot432(hL:0<L)(hNM:N.val=L*M.val)
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (x:Site (N*2).val):
    (actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag).root x =
      (siteEquiv (N*2) cutF).symm
       (Paper.fineSite (siteEquiv N cutN
        (fineCenter L hL hNM
         (fromNativeSite (compoundNativeParent N M L cutN (siteEquiv (N*2) cutF x)))))):=by
  unfold actualFirstPermittedGeneratedNativeForest432
  dsimp [actualPermittedCompoundForest432,actualPermittedCompoundRoot432,
    actualPermittedMIDTreeRoot432,actualMIDCellParent432,compoundNativeParent]
  congr 2
  rw [actualFirstNativeRootOnGrid432 N M L hL hNM]
  congr 1
  funext i
  rw [fromNativeSiteCoord]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstPermittedGeneratedNativeForest432
#print axioms Step17Source.Occupied.HardTwo.actualFirstPermittedGeneratedNativeRoot432
