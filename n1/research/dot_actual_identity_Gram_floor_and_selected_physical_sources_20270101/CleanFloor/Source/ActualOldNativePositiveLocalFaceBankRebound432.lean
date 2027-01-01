import ActualOldNativeProtectedRecordReadReachRebound432

/-! Literal finite positive physical face bank contains all
actual signed path-edit square bases at radius R+2. The sorted
axis-pair set has six orientations once; the site bank is bounded
by the true lifted coordinate image, independent of volume. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldLocalLiftBoxSites432(x:Site n)(B:ℕ):Finset (Site n):=
  Finset.univ.image (fun d:Fin 4→Fin (2*B+1)=>
    endSigned x (canonicalRoute (fun j=>((d j).val:ℤ)-(B:ℤ))))

theorem actualOldLocalLiftBoxCard432(x:Site n)(B:ℕ):
    (actualOldLocalLiftBoxSites432 x B).card≤(2*B+1)^4:=by
  unfold actualOldLocalLiftBoxSites432
  exact Finset.card_image_le.trans (by simp)

theorem actualOldLocalReachInLiftBox432(x y:Site n)(B:ℕ)
    (h:actualOldNativeReach432 x y B):y∈actualOldLocalLiftBoxSites432 x B:=by
  classical
  let z:=actualOldNativeShortLift432 x B y
  obtain ⟨hb,hc⟩:=actualOldNativeShortLiftSpec432 x B y h
  have hz (j:Fin 4):0≤z j+(B:ℤ):=by have h0:=abs_le.mp (hb j); change -((B:ℕ):ℤ)≤z j∧_ at h0; omega
  have hlt (j:Fin 4):(z j+(B:ℤ)).toNat<2*B+1:=by
    have h0:=abs_le.mp (hb j)
    have h1:Int.ofNat (z j+(B:ℤ)).toNat=z j+(B:ℤ):=Int.toNat_of_nonneg (hz j)
    change _∧z j≤(B:ℤ) at h0
    omega
  let d:Fin 4→Fin (2*B+1):=fun j=>⟨(z j+(B:ℤ)).toNat,hlt j⟩
  have he:(fun j=>((d j).val:ℤ)-(B:ℤ))=z:=by
    funext j
    change ((z j+(B:ℤ)).toNat:ℤ)-(B:ℤ)=z j
    rw [Int.toNat_of_nonneg (hz j)]
    omega
  unfold actualOldLocalLiftBoxSites432
  exact Finset.mem_image.mpr ⟨d,Finset.mem_univ _,by rw [he]; exact actualOldNativeCanonicalEndEq432 _ _ _ hc⟩

def actualOldNativePositiveOrient432:Finset (Fin 4×Fin 4):=
  Finset.univ.filter (fun p=>p.1<p.2)

theorem actualOldNativePositiveOrientCard432:actualOldNativePositiveOrient432.card=6:=by decide

def actualOldNativePositiveLocalFaceBank432(x:Site n)(R:ℕ):Finset (Site n×Fin 4×Fin 4):=
  (actualOldLocalLiftBoxSites432 x (R+2)).product actualOldNativePositiveOrient432

theorem actualOldNativePositiveLocalFaceBankCard432(x:Site n)(R:ℕ):
    (actualOldNativePositiveLocalFaceBank432 x R).card≤6*(2*(R+2)+1)^4:=by
  unfold actualOldNativePositiveLocalFaceBank432
  calc
    _=(actualOldLocalLiftBoxSites432 x (R+2)).card*actualOldNativePositiveOrient432.card:=by simp
    _≤_:=by
      rw [actualOldNativePositiveOrientCard432,mul_comm]
      exact Nat.mul_le_mul_left _ (actualOldLocalLiftBoxCard432 x (R+2))

theorem actualOldNativeSignedSquareBaseReach432(x:Site n)(p:List Step)(s t:Step):
    actualOldNativeReach432 x (actualLinearSquareBase432 (endSigned x p) s t) (p.length+2):=by
  rcases s with j|j <;> rcases t with i|i
  · exact ⟨p,by omega,rfl⟩
  · refine ⟨p++[Sum.inr i],by simp,?_⟩
    rw [endSigned_append]
    rfl
  · refine ⟨p++[Sum.inr j],by simp,?_⟩
    rw [endSigned_append]
    rfl
  · refine ⟨p++[Sum.inr j,Sum.inr i],by simp,?_⟩
    rw [endSigned_append]
    rfl

theorem actualOldNativePositiveLocalFaceBankRead432(x:Site n)(R:ℕ):
    ∀p:List Step,p.length≤R→∀s t:Step,
      actualLinearSquareAxis432 s≠actualLinearSquareAxis432 t→
      (actualLinearSquareBase432 (endSigned x p) s t,
       min (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t),
       max (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t))∈actualOldNativePositiveLocalFaceBank432 x R:=by
  intro p hp s t h
  apply Finset.mem_product.mpr
  constructor
  · apply actualOldLocalReachInLiftBox432
    exact actualOldNativeReachMonotone432 _ _ _ _ (actualOldNativeSignedSquareBaseReach432 x p s t) (by omega)
  · simp [actualOldNativePositiveOrient432,min_lt_max.mpr h]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePositiveLocalFaceBankRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativePositiveLocalFaceBankCard432
