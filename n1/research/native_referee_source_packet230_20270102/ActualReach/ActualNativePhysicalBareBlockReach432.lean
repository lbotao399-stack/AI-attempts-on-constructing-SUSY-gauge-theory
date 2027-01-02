import ActualNativePhysicalPathReach432
import ActualOldNativeLocalPhysicalParentSupReach432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualNativePhysicalHullRadiusBound432(rad:ℕ):
    rad+3≤32*(2*rad+5)^4:=by
  have h1:1≤2*rad+5:=by omega
  have hp:2*rad+5≤(2*rad+5)^4:=by
    calc
      _= (2*rad+5)^1:=by simp
      _≤_:=pow_le_pow_right₀ h1 (by decide)
  omega

theorem actualNativePhysicalBareNonzeroRange432(A:Config n→Op n)(U:Config n)(rad:ℕ)
    (hr:ActualOldNativeBareBlockRange432 A rad)(rm:Link n→List Read)(a:ℝ)
    (i j:ActualOldNativeSpinSite432 n)(p:(actualOldNativeBarePhysicalBlockBank432 (A U) rad rm 1 a).Path i j)
    (hn:(actualOldNativeBarePhysicalBlockBank432 (A U) rad rm 1 a).coeff i j p≠0):
    actualOldNativeBareBlockDist432 i.1 j.1≤rad:=by
  by_contra h
  have hz:=hr.zero U i.1 j.1 (by omega)
  apply hn
  ext c d
  exact congrFun (congrFun hz (i.2,c)) (j.2,d)

def actualNativePhysicalBareBlockReach432(A:Config n→Op n)(U:Config n)(rad:ℕ)
    (hr:ActualOldNativeBareBlockRange432 A rad)(rm:Link n→List Read)(a:ℝ)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(s:Read→NativeSite m)
    (hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1):
    ActualNativePhysicalPathReach432 (actualOldNativeBarePhysicalBlockBank432 (A U) rad rm 1 a)
      (fun i=>nativeCenteredParent (m:=m) L i.1) (fun j=>nativeCenteredParent (m:=m) L j.1) s a where
  len _ _ _:=32*(2*rad+5)^4
  weight _ _ _:=by
    simp [actualOldNativeBarePhysicalBlockBank432]
  endpoints i j p hp:=by
    have h:=actualNativePhysicalBareNonzeroRange432 A U rad hr rm a i j p hp
    have hP:=actualOldNativeLocalPhysicalParentSupReach432 L hL hn i.1 j.1
    have hpD:=Nat.div_le_self (actualOldNativeBareBlockDist432 i.1 j.1) L
    have hB:=actualNativePhysicalHullRadiusBound432 rad
    omega
  left i j p hp r hr' :=by
    obtain ⟨e,he,her⟩:=List.mem_flatMap.mp hr'
    have he':actualOldNativeBareDistance432 i.1 e.1≤rad+2∨actualOldNativeBareDistance432 j.1 e.1≤rad+2:=by
      simpa [actualOldNativeBareHullRead432] using he
    rw [hs e r her]
    have h0:=actualNativePhysicalBareNonzeroRange432 A U rad hr rm a i j p hp
    have hB:=actualNativePhysicalHullRadiusBound432 rad
    have hIJ:=actualOldNativeLocalPhysicalParentSupReach432 L hL hn i.1 j.1
    have hIJd:=Nat.div_le_self (actualOldNativeBareBlockDist432 i.1 j.1) L
    rcases he' with he'|he'
    · rw [actualOldNativeBareDistanceEqBlockDist432] at he'
      have hE:=actualOldNativeLocalPhysicalParentSupReach432 L hL hn i.1 e.1
      have hEd:=Nat.div_le_self (actualOldNativeBareBlockDist432 i.1 e.1) L
      omega
    · rw [actualOldNativeBareDistanceEqBlockDist432] at he'
      have hE:=actualOldNativeLocalPhysicalParentSupReach432 L hL hn j.1 e.1
      have hEd:=Nat.div_le_self (actualOldNativeBareBlockDist432 j.1 e.1) L
      exact (actualOldNativeWeakSupTriangle432 _ (nativeCenteredParent L j.1) _).trans (by omega)
  right i j p hp r hr' :=by
    obtain ⟨e,he,her⟩:=List.mem_flatMap.mp hr'
    have he':actualOldNativeBareDistance432 i.1 e.1≤rad+2∨actualOldNativeBareDistance432 j.1 e.1≤rad+2:=by
      simpa [actualOldNativeBareHullRead432] using he
    rw [hs e r her]
    have h0:=actualNativePhysicalBareNonzeroRange432 A U rad hr rm a i j p hp
    have hB:=actualNativePhysicalHullRadiusBound432 rad
    have hIJ:=actualOldNativeLocalPhysicalParentSupReach432 L hL hn i.1 j.1
    have hIJd:=Nat.div_le_self (actualOldNativeBareBlockDist432 i.1 j.1) L
    rcases he' with he'|he'
    · rw [actualOldNativeBareDistanceEqBlockDist432] at he'
      have hE:=actualOldNativeLocalPhysicalParentSupReach432 L hL hn i.1 e.1
      have hEd:=Nat.div_le_self (actualOldNativeBareBlockDist432 i.1 e.1) L
      apply (actualOldNativeWeakSupTriangle432 _ (nativeCenteredParent L i.1) _).trans
      rw [actualOldNativeWeakSupSymm432 (nativeCenteredParent L j.1) (nativeCenteredParent L i.1)]
      omega
    · rw [actualOldNativeBareDistanceEqBlockDist432] at he'
      have hE:=actualOldNativeLocalPhysicalParentSupReach432 L hL hn j.1 e.1
      have hEd:=Nat.div_le_self (actualOldNativeBareBlockDist432 j.1 e.1) L
      omega
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBareBlockReach432
