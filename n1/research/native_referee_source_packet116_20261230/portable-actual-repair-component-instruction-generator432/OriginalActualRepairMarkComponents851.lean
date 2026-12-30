import OriginalActualRepairCompatiblePair851
import OriginalActualStoredFaceSelectorPrice851
import OriginalActualNativeH2OwnerJoin851
import OriginalActualNativeOwnerFineCount851
import Mathlib.Tactic

/-! Literal actual Repair1 marked-site graph and window separation.
Actual plaquette vertices use the native stored positive-face word
and the same raw chord threshold; graph reachability generates the
component, rather than a postulated owner label. -/
namespace XuGap.ActualRepairMarkComponents851
open ActualFiniteSU2OverlapU01 ActualStoredFaceSelectorPrice851
 ActualGeneratedSeedGeometry851 ActualNativeFaceSelectorBall851 ActualReplicaParent851
 ActualNativeH2OwnerJoin851 ActualNativeOwnerFineCount851
noncomputable section
variable {n:ℕ}[NeZero n]

def markVertices (p:StoredFace (n:=n)):Finset (NativeSite n):=
  {toNativeSite p.1,toNativeSite (advance p.1 p.2.1),
    toNativeSite (advance p.1 p.2.2),
    toNativeSite (advance (advance p.1 p.2.1) p.2.2)}

def markSites (U:Config n)(t:ℝ):Finset (NativeSite n):=
  (Finset.univ.filter (fun p:StoredFace (n:=n)=>p.2.1≠p.2.2 ∧ t<actualR U p)).biUnion markVertices

abbrev Mark (U:Config n)(t:ℝ):Type:=markSites U t

def repairMarkGraph (U:Config n)(t:ℝ)(k:ℕ):SimpleGraph (Mark U t) where
  Adj x y:=x≠y ∧ nativeSupDist x.val y.val≤2*k+20
  symm:=⟨fun x y h=>⟨h.1.symm,by rw [nativeSupSymm y.val x.val]; exact h.2⟩⟩
  loopless:=⟨fun x h=>h.1 rfl⟩

abbrev Owner (U:Config n)(t:ℝ)(k:ℕ):Type:=(repairMarkGraph U t k).ConnectedComponent
def owner (U:Config n)(t:ℝ)(k:ℕ)(x:Mark U t):Owner U t k:=
  (repairMarkGraph U t k).connectedComponentMk x

theorem actualMarkJoin (U:Config n)(t:ℝ)(k:ℕ)(x y:Mark U t)
    (h:nativeSupDist x.val y.val≤2*k+20):owner U t k x=owner U t k y:=by
  by_cases he:x=y
  · rw [he]
  · exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (show (repairMarkGraph U t k).Adj x y from ⟨he,h⟩))

theorem storedStepDist (x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4):
    nativeSupDist (toNativeSite x) (toNativeSite (advance x j))≤1:=by
  classical
  apply Nat.find_min' (existsRadius _ _)
  let r:Index:=fun i=>if j=i then 1 else 0
  refine ⟨r,?_,?_⟩
  · funext i
    unfold torusShift toNativeSite
    rw [coordAdvance]
    by_cases he:j=i
    · simp [he,r,Fin.val_add,ZMod.natCast_mod]
    · simp [he,r]
  · intro i;by_cases he:j=i <;> simp [r,he]

def seenAtEdge (k:ℕ)(x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4)(s:NativeSite n):Prop:=
  nativeSupDist s (toNativeSite x)≤k ∨ nativeSupDist s (toNativeSite (advance x j))≤k

theorem edgeSameOwner (U:Config n)(t:ℝ)(k:ℕ)(x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4)
    (a b:Mark U t)(ha:seenAtEdge k x j a.val)(hb:seenAtEdge k x j b.val):
    owner U t k a=owner U t k b:=by
  apply actualMarkJoin
  have hd:=storedStepDist x j
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · have h:=nativeSupTriangle a.val (toNativeSite x) b.val
    rw [nativeSupSymm (toNativeSite x) b.val] at h
    omega
  · have h1:=nativeSupTriangle a.val (toNativeSite x) (toNativeSite (advance x j))
    have h2:=nativeSupTriangle a.val (toNativeSite (advance x j)) b.val
    rw [nativeSupSymm (toNativeSite (advance x j)) b.val] at h2
    omega
  · have h1:=nativeSupTriangle a.val (toNativeSite (advance x j)) (toNativeSite x)
    rw [nativeSupSymm (toNativeSite (advance x j)) (toNativeSite x)] at h1
    have h2:=nativeSupTriangle a.val (toNativeSite x) b.val
    rw [nativeSupSymm (toNativeSite x) b.val] at h2
    omega
  · have h:=nativeSupTriangle a.val (toNativeSite (advance x j)) b.val
    rw [nativeSupSymm (toNativeSite (advance x j)) b.val] at h
    omega

def ownerNeighborhood (U:Config n)(t:ℝ)(k b:ℕ)(A:Owner U t k)(x:NativeSite n):Prop:=
  ∃s:Mark U t, owner U t k s=A ∧ nativeSupDist s.val x≤2*b+1

theorem repairOwnerNeighborhoodSeparated (U:Config n)(t:ℝ)(k b c:ℕ)(hk:2*b+c+1≤k)
    (A B:Owner U t k)(hAB:A≠B)(x y:NativeSite n)
    (hx:ownerNeighborhood U t k b A x)(hy:ownerNeighborhood U t k b B y):
    c<nativeSupDist x y:=by
  obtain ⟨s,hs,hsx⟩:=hx
  obtain ⟨q,hq,hqy⟩:=hy
  by_contra! hxy
  have h1:=nativeSupTriangle s.val x y
  have h2:=nativeSupTriangle s.val y q.val
  rw [nativeSupSymm y q.val] at h2
  have hd:nativeSupDist s.val q.val≤2*k+20:=by omega
  exact hAB (hs.symm.trans ((actualMarkJoin U t k s q hd).trans hq))

end
end XuGap.ActualRepairMarkComponents851
#print axioms XuGap.ActualRepairMarkComponents851.actualMarkJoin
#print axioms XuGap.ActualRepairMarkComponents851.storedStepDist
#print axioms XuGap.ActualRepairMarkComponents851.edgeSameOwner
#print axioms XuGap.ActualRepairMarkComponents851.repairOwnerNeighborhoodSeparated
