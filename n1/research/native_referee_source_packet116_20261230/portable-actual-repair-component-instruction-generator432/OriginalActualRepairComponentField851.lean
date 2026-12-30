import OriginalActualRepairMarkComponents851
import Mathlib.Tactic

/-! Original actual componentwise Repair1: all four physical
plaquette edges use a single globally repaired record whenever any
mark is read; unmarked edge equals raw AND that same record.
No invented independent field at an individual link. -/
namespace XuGap.ActualRepairMarkComponents851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeCurvatureChord851 ActualGeneratedSeedGeometry851 ActualStoredFaceSelectorPrice851
 ActualNativeFaceSelectorBall851 ActualNativeH2OwnerJoin851 ActualNativeOwnerFineCount851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

abbrev StoredCoord:=ActualFiniteSU2OverlapU01.Site n
abbrev Bond:=StoredCoord (n:=n)×Fin 4

def faceBonds (x:StoredCoord (n:=n))(j i:Fin 4):Finset (Bond (n:=n)):=
  {(x,j),(advance x j,i),(advance x i,j),(x,i)}

theorem twoStepDist (x:StoredCoord (n:=n))(j i:Fin 4):
    nativeSupDist (toNativeSite x) (toNativeSite (advance (advance x j) i))≤2:=by
  have h:=nativeSupTriangle (toNativeSite x) (toNativeSite (advance x j)) (toNativeSite (advance (advance x j) i))
  have h1:=storedStepDist x j
  have h2:=storedStepDist (advance x j) i
  omega

theorem faceBondEndpoints (x:StoredCoord (n:=n))(j i:Fin 4)(e:Bond (n:=n))
    (he:e∈faceBonds x j i):
    nativeSupDist (toNativeSite x) (toNativeSite e.1)≤2 ∧
      nativeSupDist (toNativeSite x) (toNativeSite (advance e.1 e.2))≤2:=by
  simp only [faceBonds,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl <;> dsimp only
  · have h:=storedStepDist x j
    rw [nativeSupSelf];omega
  · have h1:=storedStepDist x j
    have h2:=twoStepDist x j i
    omega
  · have h1:=storedStepDist x i
    have h2:=twoStepDist x i j
    omega
  · have h:=storedStepDist x i
    rw [nativeSupSelf];omega

theorem markNearFace (k:ℕ)(s:NativeSite n)(x:StoredCoord (n:=n))(j i:Fin 4)(e:Bond (n:=n))
    (he:e∈faceBonds x j i)(hs:seenAtEdge k e.1 e.2 s):
    nativeSupDist s (toNativeSite x)≤k+2:=by
  obtain ⟨h1,h2⟩:=faceBondEndpoints x j i e he
  rcases hs with hh|hh
  · have h:=nativeSupTriangle s (toNativeSite e.1) (toNativeSite x)
    rw [nativeSupSymm (toNativeSite e.1) (toNativeSite x)] at h
    omega
  · have h:=nativeSupTriangle s (toNativeSite (advance e.1 e.2)) (toNativeSite x)
    rw [nativeSupSymm (toNativeSite (advance e.1 e.2)) (toNativeSite x)] at h
    omega

theorem faceMarksSameOwner (U:Config n)(t:ℝ)(k:ℕ)(x:StoredCoord (n:=n))(j i:Fin 4)
    (e f:Bond (n:=n))(he:e∈faceBonds x j i)(hf:f∈faceBonds x j i)
    (s q:Mark U t)(hs:seenAtEdge k e.1 e.2 s.val)(hq:seenAtEdge k f.1 f.2 q.val):
    owner U t k s=owner U t k q:=by
  apply actualMarkJoin
  have h1:=markNearFace k s.val x j i e he hs
  have h2:=markNearFace k q.val x j i f hf hq
  have h:=nativeSupTriangle s.val (toNativeSite x) q.val
  rw [nativeSupSymm (toNativeSite x) q.val] at h
  omega

def componentField (U:Config n)(t:ℝ)(k:ℕ)(E:Owner U t k→Config n):Config n:=by
  classical
  exact fun e=>if h:∃s:Mark U t,seenAtEdge k e.1 e.2 s.val then
    E (owner U t k (Classical.choose h)) e
  else U e

theorem componentFieldAtSeen (U:Config n)(t:ℝ)(k:ℕ)(E:Owner U t k→Config n)
    (e:Bond (n:=n))(s:Mark U t)(hs:seenAtEdge k e.1 e.2 s.val):
    componentField U t k E e=E (owner U t k s) e:=by
  have h:∃s:Mark U t,seenAtEdge k e.1 e.2 s.val:=⟨s,hs⟩
  unfold componentField
  rw [dif_pos h,edgeSameOwner U t k e.1 e.2 (Classical.choose h) s (Classical.choose_spec h) hs]

theorem componentFieldAtNone (U:Config n)(t:ℝ)(k:ℕ)(E:Owner U t k→Config n)
    (e:Bond (n:=n))(h:¬∃s:Mark U t,seenAtEdge k e.1 e.2 s.val):
    componentField U t k E e=U e:=by
  unfold componentField
  rw [dif_neg h]

theorem selectedFaceSameRecord (U:Config n)(t:ℝ)(k b:ℕ)(hb:b≤k)(E:Owner U t k→Config n)
    (hRetain:∀A (e:Bond (n:=n)),(¬∃s:Mark U t,seenAtEdge b e.1 e.2 s.val)→E A e=U e)
    (x:StoredCoord (n:=n))(j i:Fin 4)(f:Bond (n:=n))(hf:f∈faceBonds x j i)
    (q:Mark U t)(hq:seenAtEdge k f.1 f.2 q.val):
    ∀e∈faceBonds x j i,componentField U t k E e=E (owner U t k q) e:=by
  intro e he
  by_cases h:∃s:Mark U t,seenAtEdge k e.1 e.2 s.val
  · obtain ⟨s,hs⟩:=h
    rw [componentFieldAtSeen U t k E e s hs,faceMarksSameOwner U t k x j i e f he hf s q hs hq]
  · rw [componentFieldAtNone U t k E e h]
    symm
    apply hRetain
    intro hsmall
    apply h
    obtain ⟨s,hs⟩:=hsmall
    refine ⟨s,?_⟩
    rcases hs with hs|hs
    · exact Or.inl (hs.trans hb)
    · exact Or.inr (hs.trans hb)

theorem plaquetteSameFromBonds (A B:Config n)(x:StoredCoord (n:=n))(j i:Fin 4)
    (h:∀e∈faceBonds x j i,A e=B e):
    plaquetteGroup A x j i=plaquetteGroup B x j i:=by
  unfold plaquetteGroup
  rw [h (x,j) (by simp [faceBonds]),h (advance x j,i) (by simp [faceBonds]),
      h (advance x i,j) (by simp [faceBonds]),h (x,i) (by simp [faceBonds])]

theorem actualUnmarkedFaceWeak (U:Config n)(t:ℝ)(k:ℕ)(x:StoredCoord (n:=n))(j i:Fin 4)(hne:j≠i)
    (h:¬∃e∈faceBonds x j i,∃s:Mark U t,seenAtEdge k e.1 e.2 s.val):
    chord (plaquetteGroup U x j i)≤t:=by
  by_contra! hh
  let p:StoredFace (n:=n):=(x,j,i)
  have hm:toNativeSite x∈markSites U t:=by
    unfold markSites
    apply Finset.mem_biUnion.mpr
    refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,hh⟩,?_⟩
    simp [markVertices,p]
  apply h
  refine ⟨(x,j),by simp [faceBonds],⟨toNativeSite x,hm⟩,Or.inl ?_⟩
  change nativeSupDist (toNativeSite x) (toNativeSite x)≤k
  rw [nativeSupSelf];omega

theorem actualComponentRepairCap (U:Config n)(t η:ℝ)(ht:t≤η)(k b:ℕ)(hb:b≤k)
    (E:Owner U t k→Config n)(hRetain:∀A (e:Bond (n:=n)),(¬∃s:Mark U t,seenAtEdge b e.1 e.2 s.val)→E A e=U e)
    (hCap:∀A x j i,j≠i→chord (plaquetteGroup (E A) x j i)≤η)
    (x:StoredCoord (n:=n))(j i:Fin 4)(hne:j≠i):
    chord (plaquetteGroup (componentField U t k E) x j i)≤η:=by
  by_cases h:∃e∈faceBonds x j i,∃s:Mark U t,seenAtEdge k e.1 e.2 s.val
  · obtain ⟨f,hf,q,hq⟩:=h
    rw [plaquetteSameFromBonds _ _ x j i (selectedFaceSameRecord U t k b hb E hRetain x j i f hf q hq)]
    exact hCap _ _ _ _ hne
  · have hraw:∀e∈faceBonds x j i,componentField U t k E e=U e:=by
      intro e he;apply componentFieldAtNone;intro hw;exact h ⟨e,he,hw⟩
    rw [plaquetteSameFromBonds _ _ x j i hraw]
    exact (actualUnmarkedFaceWeak U t k x j i hne h).trans ht

end
end XuGap.ActualRepairMarkComponents851
#print axioms XuGap.ActualRepairMarkComponents851.faceMarksSameOwner
#print axioms XuGap.ActualRepairMarkComponents851.componentFieldAtSeen
#print axioms XuGap.ActualRepairMarkComponents851.selectedFaceSameRecord
#print axioms XuGap.ActualRepairMarkComponents851.actualUnmarkedFaceWeak
#print axioms XuGap.ActualRepairMarkComponents851.actualComponentRepairCap
