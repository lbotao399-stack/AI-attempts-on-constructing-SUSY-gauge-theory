import ActualOldNativeFirstPathShapes432
import ActualCountablePathReadAgreement432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedPathStokes948
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
variable {agree:Read→Prop}
def actualOldNativeSmoothReadAgreement432(L:ℕ)(hL:0<L)(hn:n=L*m)(U V:Config n)
    (cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
    (h:∀e,(∀r∈rm e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualOldNativeSmoothColorColumn432 L hL hn U cut rm a)
      (actualOldNativeSmoothColorColumn432 L hL hn V cut rm a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    let route:=actualOldNativeSmoothPathRoute432 L p
    have hr:=actualTransportReads U V i.1 route (fun e he=>h e (fun r hr=>
      hp r (List.mem_flatMap.mpr ⟨e,he,hr⟩)))
    change (if _ then _ • (fun c d=>(adjColor (signedTransport U i.1 route) c d:ℂ)) else 0)=
      (if _ then _ • (fun c d=>(adjColor (signedTransport V i.1 route) c d:ℂ)) else 0)
    rw [hr] <;> rfl

def actualOldNativeBandTransportReadAgreement432(F:LiftVector→Fin 4→Fin 4→ℂ)(U V:Config n)
    (cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (h:∀e,(∀r∈rm e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualOldNativeBandTransport432 F U cut rm stride a)
      (actualOldNativeBandTransport432 F V cut rm stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have hr:=actualTransportReads U V i.1 (actualOldNativeBandRoute432 p) (fun e he=>h e (fun r hr=>
      hp r (List.mem_flatMap.mpr ⟨e,he,hr⟩)))
    change (if _ then _ • actualOldNativeAdjointBlock432 (signedTransport U i.1 (actualOldNativeBandRoute432 p)) else 0)=
      (if _ then _ • actualOldNativeAdjointBlock432 (signedTransport V i.1 (actualOldNativeBandRoute432 p)) else 0)
    rw [hr] <;> rfl

def actualOldNativeBandErrorReadAgreement432(F:LiftVector→Fin 4→Fin 4→ℂ)(U V:Config n)
    (cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (h:∀e,(∀r∈rm e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualOldNativeBandError432 F U cut η K rm stride a)
      (actualOldNativeBandError432 F V cut η K rm stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have hj:=actualTransportReads U V i.1 (actualOldNativeBandJoinedRoute432 p.1)
      (fun e he=>h e (fun r hr=>hp r (List.mem_flatMap.mpr ⟨e,List.mem_append.mpr (Or.inl he),hr⟩)))
    have hc:=actualTransportReads U V i.1 (actualOldNativeBandComparisonRoute432 p.1)
      (fun e he=>h e (fun r hr=>hp r (List.mem_flatMap.mpr ⟨e,List.mem_append.mpr (Or.inr he),hr⟩)))
    have hd:actualOldNativeBandCappedDifference432 U i.1 η K p.1=
      actualOldNativeBandCappedDifference432 V i.1 η K p.1:=by
      unfold actualOldNativeBandCappedDifference432 actualOldNativeBandColorDifference432
      rw [hj,hc]
    change (if _ then _ • actualOldNativeBandCappedDifference432 U i.1 η K p.1 else 0)=
      (if _ then _ • actualOldNativeBandCappedDifference432 V i.1 η K p.1 else 0)
    rw [hd] <;> rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothReadAgreement432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandTransportReadAgreement432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorReadAgreement432
