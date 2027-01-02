import ActualFirstNativeLocalCoverGradient432
import ActualFirstBoundedPhysicalSameLift432
import OriginalActualNativeGroupedPathPrice851

/-! Actual true ordered path reach and finite rooted prefix hull, no
nearest wrapped substitute. Every stored negative predecessor is
itself the actual end of one more signed step. Finite path-ball
cardinality is bounded by the original integer rectangle only; aliases
can coalesce sites, never multiply the upper count. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

theorem actualFirstNativePathStoredBaseReach432(root:Site n)(p:List Step)(e:Link n)
    (he:e∈actualRouteReads root p):
    ∃q:List Step,q.length≤p.length ∧ endSigned root q=e.1:=by
  induction p generalizing root with
  | nil=>simp [actualRouteReads] at he
  | cons s p ih=>
    simp only [actualRouteReads,List.mem_cons] at he
    rcases he with he|he
    · subst e
      cases s with
      | inl i=>exact ⟨[],by simp,rfl⟩
      | inr i=>exact ⟨[.inr i],by simp,rfl⟩
    · obtain ⟨q,hq,hend⟩:=ih (stepEnd root s) he
      exact ⟨s::q,by simpa only [List.length_cons] using Nat.add_le_add_right hq 1,hend⟩

theorem actualFirstNativePathSquareCap432(A:Cochain n)(root:Site n)(R:ℕ)(C:ℝ)
    (h:∀p:List Step,p.length≤R+2→∀i j,|curl A (endSigned root p) i j|≤C):
    ActualLocalPrefixSquareCap432 A root R C:=by
  intro p hp s t
  rw [actualLinearSignedSquare_absCurl432]
  cases s with
  | inl i=>
    cases t with
    | inl j=>exact h p (by omega) i j
    | inr j=>
      have ht:=h (p++[.inr j]) (by simp;omega) i j
      simpa [endSigned_append,endSigned,stepEnd,actualLinearSquareBase432,actualLinearSquareAxis432] using ht
  | inr i=>
    cases t with
    | inl j=>
      have ht:=h (p++[.inr i]) (by simp;omega) i j
      simpa [endSigned_append,endSigned,stepEnd,actualLinearSquareBase432,actualLinearSquareAxis432] using ht
    | inr j=>
      have ht:=h (p++[.inr i,.inr j]) (by simp;omega) i j
      simpa [endSigned_append,endSigned,stepEnd,actualLinearSquareBase432,actualLinearSquareAxis432] using ht

theorem actualFirstNativeReachSignedLift432(root:Site n)(p:List Step):
    endSigned root (canonicalRoute (signedNet p))=endSigned root p:=by
  apply actualSameLiftEnd
  intro i
  have h:=canonicalRoute_net (signedNet p) i
  change (List.count (.inl i) (canonicalRoute (signedNet p)):ℤ)-
    (List.count (.inr i) (canonicalRoute (signedNet p)):ℤ)=
    (List.count (.inl i) p:ℤ)-(List.count (.inr i) p:ℤ) at h
  omega

theorem actualFirstNativeCoverAtPath432(P:ℕ)(root:Site n)(p:List Step)(hp:p.length≤P):
    ActualFirstNativeCoverAt432 P root (endSigned root p) (signedNet p):=
  ⟨fun i=>(actualFirstSignedNetLength432 p i).trans (by exact_mod_cast hp),
    actualFirstNativeReachSignedLift432 root p⟩

theorem actualFirstNativeLocalCoverReadFromPath432(P:ℕ)(hP:2*P<n)
    (A:Cochain n)(root:Site n)(p:List Step)(hp:p.length+1≤P)
    (e:Link n)(he:e∈actualRouteReads root p)
    (C:ℝ)(hC:0≤C)
    (hCap:ActualLocalPrefixSquareCap432 A root (12*P+1) C):
    |(A-gradient (actualFirstNativeCoverPotential432 P A root)) e|≤
      ((12*P+1:ℕ):ℝ)^2*C:=by
  obtain ⟨q,hq,hx⟩:=actualFirstNativePathStoredBaseReach432 root p e he
  have hd:ActualFirstNativeCoverAt432 P root e.1 (signedNet q):=by
    rw [←hx]
    exact actualFirstNativeCoverAtPath432 P root q (by omega)
  have he':∀j,|signedNet q j+actualSignedStepLift432 (.inl e.2) j|≤(P:ℤ):=by
    intro j
    have h1:=actualFirstSignedNetLength432 q j
    have h2:|actualSignedStepLift432 (.inl e.2) j|≤1:=by
      by_cases hj:j=e.2 <;> simp [actualSignedStepLift432,Pi.single_apply,hj]
    have hh:(q.length:ℤ)+1≤(P:ℤ):=by exact_mod_cast (show q.length+1≤P by omega)
    exact (abs_add_le _ _).trans (by linarith)
  exact actualFirstNativeCoverGradientReadBound432 P hP A root e.1 e.2
    (signedNet q) hd he' C hC hCap

def actualFirstNativePathBall432(root:Site n)(R:ℕ):Finset (Site n):=by
  classical
  exact Finset.univ.image (fun q:Fin 4→Fin (2*R+1)=>
    endSigned root (canonicalRoute (fun i=>((q i).val:ℤ)-(R:ℤ))))

theorem actualFirstNativePathBallCard432(root:Site n)(R:ℕ):
    (actualFirstNativePathBall432 root R).card≤(2*R+1)^4:=by
  unfold actualFirstNativePathBall432
  calc
    _≤(Finset.univ:Finset (Fin 4→Fin (2*R+1))).card:=Finset.card_image_le
    _=_:=by simp [Fintype.card_fun]

theorem actualFirstNativePathBallMem432(root:Site n)(R:ℕ)(p:List Step)(hp:p.length≤R):
    endSigned root p∈actualFirstNativePathBall432 root R:=by
  classical
  let d:=signedNet p
  have hd(i:Fin 4):|d i|≤(R:ℤ):=(actualFirstSignedNetLength432 p i).trans (by exact_mod_cast hp)
  have hpos(i:Fin 4):0≤d i+(R:ℤ):=by have hh:=abs_le.mp (hd i);omega
  let q:Fin 4→Fin (2*R+1):=fun i=>⟨(d i+(R:ℤ)).toNat,by
    have hh:=abs_le.mp (hd i)
    have hc:((d i+(R:ℤ)).toNat:ℤ)=d i+(R:ℤ):=Int.toNat_of_nonneg (hpos i)
    omega⟩
  have he:(fun i:Fin 4=>((q i).val:ℤ)-(R:ℤ))=d:=by
    funext i
    change ((d i+(R:ℤ)).toNat:ℤ)-(R:ℤ)=d i
    rw [Int.toNat_of_nonneg (hpos i)]
    ring
  unfold actualFirstNativePathBall432
  apply Finset.mem_image.mpr
  refine ⟨q,Finset.mem_univ _,?_⟩
  rw [he]
  exact actualFirstNativeReachSignedLift432 root p

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativePathSquareCap432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeLocalCoverReadFromPath432
#print axioms Step17Source.Occupied.Marked.actualFirstNativePathBallCard432
#print axioms Step17Source.Occupied.Marked.actualFirstNativePathBallMem432
