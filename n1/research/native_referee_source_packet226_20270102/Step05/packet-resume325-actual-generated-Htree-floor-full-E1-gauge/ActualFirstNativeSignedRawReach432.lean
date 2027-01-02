import ActualFirstNativeSignedNoiseReadSupport432
import ActualFirstPermittedGeneratedNativeForest432

/-! True signed raw physical site and path action about the same odd
hard center. Every actual signed stored raw edge of one actual ordered
route is reached by its own transformed route plus at most one step.
No choice of shorter wrapped path. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeGroupedPathPrice851
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstNativeSignedRawSite432(cutF:Paper.Lattice (N*2))(center:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(x:Site (N*2).val):Site (N*2).val:=
    (siteEquiv (N*2) cutF).symm (actualFirstSignedFineSiteAt432 N h center (siteEquiv (N*2) cutF x))

def actualFirstNativeSignedStep432(h:ActualFirstSignedChannel432):Step→Step
  | .inl i=>if h.2 i then .inl (h.1 i) else .inr (h.1 i)
  | .inr i=>if h.2 i then .inr (h.1 i) else .inl (h.1 i)

theorem actualFirstNativeSignedRawAdvance432(cutF:Paper.Lattice (N*2))(center:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(x:Site (N*2).val)(i:Fin 4):
    actualFirstNativeSignedRawSite432 N cutF center h (advance x i)=
      stepEnd (actualFirstNativeSignedRawSite432 N cutF center h x) (actualFirstNativeSignedStep432 h (.inl i)):=by
  apply (siteEquiv (N*2) cutF).injective
  rw [actualFirstGeneratedNativePaperStep432]
  unfold actualFirstNativeSignedRawSite432
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,advance_equal,actualFirstSignedFineSiteStep432]
  cases hs:h.2 i <;> simp [actualFirstNativeSignedStep432,hs,actualOccupiedPaperEnd]

theorem actualFirstNativeSignedRawStep432(cutF:Paper.Lattice (N*2))(center:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(x:Site (N*2).val)(s:Step):
    actualFirstNativeSignedRawSite432 N cutF center h (stepEnd x s)=
      stepEnd (actualFirstNativeSignedRawSite432 N cutF center h x) (actualFirstNativeSignedStep432 h s):=by
  rcases s with i|i
  · exact actualFirstNativeSignedRawAdvance432 N cutF center h x i
  · have hh:=actualFirstNativeSignedRawAdvance432 N cutF center h (retreat x i) i
    rw [advance_retreat] at hh
    cases hs:h.2 i
    · simp [actualFirstNativeSignedStep432,hs,stepEnd] at hh ⊢
      rw [hh,advance_retreat]
    · simp [actualFirstNativeSignedStep432,hs,stepEnd] at hh ⊢
      rw [hh,retreat_advance]

theorem actualFirstNativeSignedRawPath432(cutF:Paper.Lattice (N*2))(center:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(x:Site (N*2).val)(p:List Step):
    actualFirstNativeSignedRawSite432 N cutF center h (endSigned x p)=
      endSigned (actualFirstNativeSignedRawSite432 N cutF center h x) (p.map (actualFirstNativeSignedStep432 h)):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp only [endSigned,List.map_cons,ih,actualFirstNativeSignedRawStep432]

theorem actualFirstNativeSignedRawStoredBase432(cutF:Paper.Lattice (N*2))(center:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(q:Link (N*2).val):
    (actualFirstSignedFineNativeStored432 N cutF center h q).1=
      if h.2 q.2 then actualFirstNativeSignedRawSite432 N cutF center h q.1
        else retreat (actualFirstNativeSignedRawSite432 N cutF center h q.1) (h.1 q.2):=by
  apply (siteEquiv (N*2) cutF).injective
  unfold actualFirstSignedFineNativeStored432 actualFirstSignedFineStoredAt432 actualFirstNativeSignedRawSite432
  dsimp only
  rw [Equiv.apply_symm_apply]
  cases hs:h.2 q.2
  · simp only [hs,Bool.false_eq_true,if_false]
    rw [actualFirstMIDNativeRetreatRead432,Equiv.apply_symm_apply]
  · simp only [hs,if_true,Equiv.apply_symm_apply]

theorem actualFirstNativeSignedRawRoot432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(x:Site N.val):
    actualFirstNativeSignedRawSite432 N cutF (cutN+1) h (actualFirstNativeHardRoot432 N cutF cutN x)=
      actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 h x):=by
  unfold actualFirstNativeSignedRawSite432 actualFirstNativeHardRoot432
  rw [Equiv.apply_symm_apply,actualFirstSignedFineOddRoot432,actualFirstSignedMIDNativeSiteRebind432]

theorem actualFirstNativeSignedRawStoredReach432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(r:Site N.val)(p:List Step)(q:Link (N*2).val)
    (hq:q∈actualRouteReads (actualFirstNativeHardRoot432 N cutF cutN r) p):
    ∃a:List Step,a.length≤p.length+1 ∧
      endSigned (actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 h r)) a=
        (actualFirstSignedFineNativeStored432 N cutF (cutN+1) h q).1:=by
  obtain ⟨a,ha,he⟩:=actualFirstNativePathStoredBaseReach432 (actualFirstNativeHardRoot432 N cutF cutN r) p q hq
  have hs:=congrArg (actualFirstNativeSignedRawSite432 N cutF (cutN+1) h) he
  rw [actualFirstNativeSignedRawPath432,actualFirstNativeSignedRawRoot432] at hs
  rw [actualFirstNativeSignedRawStoredBase432]
  cases hg:h.2 q.2
  · simp only [hg,Bool.false_eq_true,if_false]
    refine ⟨a.map (actualFirstNativeSignedStep432 h)++[.inr (h.1 q.2)],by simp;omega,?_⟩
    rw [endSigned_append,hs]
    rfl
  · simp only [hg,if_true]
    exact ⟨a.map (actualFirstNativeSignedStep432 h),by simpa using ha.trans (Nat.le_succ _),hs⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeSignedRawStoredReach432
