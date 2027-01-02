import ActualFirstPermittedGeneratedNativeForest432
import ActualFirstNativeTreeGaugePotential432

/-! Literal generated Paper route prefix transported by the actual
native site equivalence. Stored positive/negative tree edges are the
same physical route occurrences, not a new forest. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
set_option maxHeartbeats 3000000

theorem actualFirstPermittedGeneratedNativeWholePrefix432(hL:0<L)(hNM:N.val=L*M.val)
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (x:Site (N*2).val)(k:ℕ):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    let p:=(F.route x).take k
    let y:=endSigned (F.root x) p
    F.root y=F.root x ∧ F.route y=p:=by
  let E:=siteEquiv (N*2) cutF
  let T:=actualPermittedCompoundForest432 N M L hL hNM cutN hardTag midTag
  let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
  let p:=(F.route x).take k
  let y:=endSigned (F.root x) p
  have hp:p=(T.route (E x)).take k:=rfl
  have hr:E (F.root x)=T.root (E x):=by
    change E (E.symm (T.root (E x)))=_
    exact E.apply_symm_apply _
  have he:E y=actualOccupiedPaperRouteEnd (T.root (E x)) ((T.route (E x)).take k):=by
    unfold y
    change siteEquiv (N*2) cutF (endSigned (F.root x) p)=_
    rw [actualFirstGeneratedNativePaperRoute432]
    change actualOccupiedPaperRouteEnd (E (F.root x)) p=_
    rw [hr,hp]
  have h:=actualPermittedCompoundForestWholePrefix432 N M L hL hNM cutN hardTag midTag (E x) k
  change T.root (actualOccupiedPaperRouteEnd (T.root (E x)) ((T.route (E x)).take k))=T.root (E x) ∧
    T.route (actualOccupiedPaperRouteEnd (T.root (E x)) ((T.route (E x)).take k))=(T.route (E x)).take k at h
  rw [←he] at h
  change F.root y=F.root x ∧ F.route y=p
  constructor
  · change E.symm (T.root (E y))=E.symm (T.root (E x))
    rw [h.1]
  · change T.route (E y)=p
    rw [h.2,hp]

theorem actualFirstNativeStoredReadOccurrence432 {n:ℕ}[NeZero n]
    (x:Site n)(p:List Step)(e:Link n)(he:e∈actualRouteReads x p):
    ∃a b:List Step,∃s:Step,p=a++s::b ∧
      e=(match s with | .inl i=>(endSigned x a,i) | .inr i=>(retreat (endSigned x a) i,i)):=by
  induction p generalizing x with
  | nil=>simp [actualRouteReads] at he
  | cons s p ih=>
    simp only [actualRouteReads,List.mem_cons] at he
    rcases he with he|he
    · subst e
      refine ⟨[],p,s,rfl,?_⟩
      cases s <;> rfl
    · obtain ⟨a,b,t,hp,he⟩:=ih (stepEnd x s) he
      exact ⟨s::a,b,t,by simp [hp],by simpa [endSigned] using he⟩

theorem actualFirstPermittedGeneratedNativePrefix432(hL:0<L)(hNM:N.val=L*M.val)
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M):
    ActualFirstNativeTreePrefix432 (actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag):=by
  let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
  intro x e he
  obtain ⟨a,b,s,hp,he⟩:=actualFirstNativeStoredReadOccurrence432 (F.root x) (F.route x) e he
  let y:=endSigned (F.root x) a
  let z:=stepEnd y s
  have ha:(F.route x).take a.length=a:=by rw [hp];simp
  have hb:(F.route x).take (a.length+1)=a++[s]:=by rw [hp,List.take_append];simp
  have h1:=actualFirstPermittedGeneratedNativeWholePrefix432 N M L hL hNM cutF cutN hardTag midTag x a.length
  have h2:=actualFirstPermittedGeneratedNativeWholePrefix432 N M L hL hNM cutF cutN hardTag midTag x (a.length+1)
  change F.root (endSigned (F.root x) ((F.route x).take a.length))=F.root x ∧ F.route (endSigned (F.root x) ((F.route x).take a.length))=(F.route x).take a.length at h1
  change F.root (endSigned (F.root x) ((F.route x).take (a.length+1)))=F.root x ∧ F.route (endSigned (F.root x) ((F.route x).take (a.length+1)))=(F.route x).take (a.length+1) at h2
  rw [ha] at h1
  rw [hb,endSigned_append] at h2
  change F.root y=F.root x ∧ F.route y=a at h1
  change F.root z=F.root x ∧ F.route z=a++[s] at h2
  rcases s with i|i
  · change e=(y,i) at he
    rw [he]
    exact ⟨h1.1.trans h2.1.symm,Or.inl (h2.2.trans (by rw [h1.2]))⟩
  · change e=(z,i) at he
    have hz:advance z i=y:=by simp [z,stepEnd,advance_retreat]
    rw [he]
    change F.root z=F.root (advance z i) ∧ (F.route (advance z i)=F.route z++[.inl i] ∨ F.route z=F.route (advance z i)++[.inr i])
    rw [hz]
    exact ⟨h2.1.trans h1.1.symm,Or.inr (h2.2.trans (by rw [h1.2]))⟩
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstPermittedGeneratedNativePrefix432
