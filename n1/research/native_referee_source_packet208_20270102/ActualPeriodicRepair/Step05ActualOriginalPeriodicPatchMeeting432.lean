import Step05ActualOriginalRepairShiftEquiv432

/-! Actual local extraction of all periodic parents meeting a bounded
window, exact equality of meeting lists after common lift. Original
N≫100H. This proves the finite query dependency, not a replacement
lattice grid. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
noncomputable section
variable {n:ℕ}[NeZero n]

def queryWindowRect432 (x:Site n)(D:ℕ):Rect where
  lo:=fun j=>(x j).val-(D:ℤ)
  hi:=fun j=>(x j).val+(D:ℤ)
  ordered := by
    intro j
    have h : 0 ≤ (D : ℤ) := by positivity
    omega

def periodicWindowLifts432 {H:ℕ}(x:Site n)(D:ℕ)(P:PeriodicRect432 n H):Finset Rect:=by
  classical
  exact ((Finset.univ:Finset (Fin 4 → Fin 3)).image
    (fun t=>shiftRect432 (standardRectLift432 P)
      (fun j=>(n:ℤ)*(((t j).val:ℤ)-1)))).filter
       (meets (queryWindowRect432 x D))

def periodicWindowParents432 {H:ℕ}(parents:Finset (PeriodicRect432 n H))
    (x:Site n)(D:ℕ):Finset Rect:=
  parents.biUnion (periodicWindowLifts432 x D)

theorem actualWindowShiftRange432 {H:ℕ}(x:Site n)(D:ℕ)(hD:D+4*H<n)
    (P:PeriodicRect432 n H)(t:Index)
    (h:meets (queryWindowRect432 x D)
      (shiftRect432 (standardRectLift432 P) (periodShiftVector432 n t))):
    ∀j,-1≤t j∧t j≤1:=by
  intro j
  have hp:=standardLoBounds432 P j
  have hw:=standardWidthBound432 P j
  have hx:((x j).val:ℤ)<(n:ℤ):=by exact_mod_cast ZMod.val_lt (x j)
  have hx0:0≤((x j).val:ℤ):=by positivity
  have hd:(D:ℤ)+4*H<(n:ℤ):=by exact_mod_cast hD
  have hN:0<(n:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hm:=h j
  change ((x j).val:ℤ)-(D:ℤ)≤
      (standardRectLift432 P).hi j+(n:ℤ)*t j ∧
    (standardRectLift432 P).lo j+(n:ℤ)*t j≤((x j).val:ℤ)+(D:ℤ) at hm
  constructor
  · by_contra! hne
    have ht:t j≤-2:=by omega
    have hmul: (n:ℤ)*t j≤(n:ℤ)*(-2):=mul_le_mul_of_nonneg_left ht hN.le
    linarith
  · by_contra! hne
    have ht:2≤t j:=by omega
    have hmul:(n:ℤ)*2≤(n:ℤ)*t j:=mul_le_mul_of_nonneg_left ht hN.le
    linarith

theorem periodicWindowLiftComplete432 {H:ℕ}(x:Site n)(D:ℕ)(hD:D+4*H<n)
    (P:PeriodicRect432 n H)(t:Index)
    (h:meets (queryWindowRect432 x D)
      (shiftRect432 (standardRectLift432 P) (periodShiftVector432 n t))):
    shiftRect432 (standardRectLift432 P) (periodShiftVector432 n t)∈
      periodicWindowLifts432 x D P:=by
  classical
  have ht:=actualWindowShiftRange432 x D hD P t h
  let q:Fin 4 → Fin 3:=fun j=>⟨(t j+1).toNat,by have hh:=ht j;omega⟩
  have he:(fun j=>(n:ℤ)*(((q j).val:ℤ)-1))=periodShiftVector432 n t:=by
    funext j
    unfold q periodShiftVector432
    rw [Int.toNat_of_nonneg (by have hh:=ht j;omega)]
    ring
  unfold periodicWindowLifts432
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨q,Finset.mem_univ _,?_⟩,h⟩
  change shiftRect432 (standardRectLift432 P) (fun j=>(n:ℤ)*(((q j).val:ℤ)-1)) =
    shiftRect432 (standardRectLift432 P) (periodShiftVector432 n t)
  rw [he]

theorem periodicWindowLiftUnpack432 {H:ℕ}(x:Site n)(D:ℕ)
    (P:PeriodicRect432 n H)(R:Rect)(hR:R∈periodicWindowLifts432 x D P):
    ∃t:Index,R=shiftRect432 (standardRectLift432 P) (periodShiftVector432 n t)∧
      meets (queryWindowRect432 x D) R:=by
  classical
  unfold periodicWindowLifts432 at hR
  obtain ⟨t,_,he⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hR).1
  exact ⟨fun j=>((t j).val:ℤ)-1,he.symm,(Finset.mem_filter.mp hR).2⟩

theorem periodShiftAdd432 (u v:Index):
    periodShiftVector432 n (u+v)=periodShiftVector432 n u+periodShiftVector432 n v:=by
  funext j
  simp [periodShiftVector432,Pi.add_apply,mul_add]

theorem shiftRectAdd432 (P:Rect)(u v:Index):
    shiftRect432 (shiftRect432 P u) v=shiftRect432 P (u+v):=by
  apply subrect_antisymm
  all_goals intro j;simp [shiftRect432,Pi.add_apply,add_assoc]

theorem actualWindowNeighbor432 (x:Site n)(d D H:ℕ)(hD:d+4*H≤D)
    (P Q:Rect)(hP:∀j,P.hi j-P.lo j≤(4*H:ℤ))
    (hWin:meets (queryWindowRect432 x d) P)(hM:meets P Q):
    meets (queryWindowRect432 x D) Q:=by
  intro j
  have hw:=hWin j
  have hm:=hM j
  have hp:=hP j
  have hd:(d:ℤ)+4*H≤(D:ℤ):=by exact_mod_cast hD
  change ((x j).val:ℤ)-(d:ℤ)≤P.hi j ∧
    P.lo j≤((x j).val:ℤ)+(d:ℤ) at hw
  change ((x j).val:ℤ)-(D:ℤ)≤Q.hi j ∧
    Q.lo j≤((x j).val:ℤ)+(D:ℤ)
  omega

/-- Exact meeting-list equality at arbitrary localized periodic
parent, including every candidate outside the smaller query window
but touching that parent. All parent candidates on the left are true
periodic parents, never synthetic substitutes. -/
theorem actualPeriodicWindowMeetingSet432 {H:ℕ}
    (parents:Finset (PeriodicRect432 n H))(x:Site n)(d D:ℕ)
    (hD:d+4*H≤D)(hN:D+4*H<n)(hlarge:8*H<n)
    (P:PeriodicRect432 n H)(k:Index)
    (hP:meets (queryWindowRect432 x d)
      (shiftRect432 (standardRectLift432 P) (periodShiftVector432 n k))):
    actualMeetingParents432 (periodicWindowParents432 parents x D)
      (shiftRect432 (standardRectLift432 P) (periodShiftVector432 n k))=
    shiftParentList432 (periodicParentLifts432 parents P) (periodShiftVector432 n k):=by
  classical
  let t:=periodShiftVector432 n k
  let P0:=standardRectLift432 P
  let P1:=shiftRect432 P0 t
  ext Q
  constructor
  · intro hQ
    have hQQ:=Finset.mem_filter.mp hQ
    obtain ⟨S,hS,hQlift⟩:=Finset.mem_biUnion.mp hQQ.1
    obtain ⟨l,he,_⟩:=periodicWindowLiftUnpack432 x D S Q hQlift
    let Q0:=shiftRect432 (standardRectLift432 S) (periodShiftVector432 n (l-k))
    have hQ0:shiftRect432 Q0 t=Q:=by
      rw [he,shiftRectAdd432,←periodShiftAdd432]
      have hE:l-k+k=l:=sub_add_cancel _ _
      rw [hE]
    have hmeet:meets P0 Q0:=(shiftRectMeets432 P0 Q0 t).mp (by
      rw [hQ0]
      simpa [P0,t] using hQQ.2)
    have hLocal:Q0∈periodicLocalLifts432 P S:=
      actualLocalLiftCompleteness432 hlarge P S (l-k) hmeet
    exact Finset.mem_image.mpr ⟨Q0,Finset.mem_biUnion.mpr ⟨S,hS,hLocal⟩,hQ0⟩
  · intro hQ
    obtain ⟨Q0,hQ0,hshift⟩:=Finset.mem_image.mp hQ
    obtain ⟨S,hS,hLocal⟩:=Finset.mem_biUnion.mp hQ0
    obtain ⟨l,_,he⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hLocal).1
    let l0:Index:=fun j=>((l j).val:ℤ)-1
    have hQl:Q=shiftRect432 (standardRectLift432 S) (periodShiftVector432 n (l0+k)):=by
      rw [←hshift,←he,shiftRectAdd432,periodShiftAdd432]
      rfl
    have hm0:meets P0 Q0:=(Finset.mem_filter.mp hLocal).2
    have hm1:meets P1 Q:=by
      rw [←hshift]
      exact (shiftRectMeets432 P0 Q0 t).mpr hm0
    have hw:∀j,P1.hi j-P1.lo j≤(4*H:ℤ):=by
      intro j
      have hh:=standardWidthBound432 P j
      change P0.hi j-P0.lo j≤(4*H:ℤ) at hh
      change P0.hi j+t j-(P0.lo j+t j)≤(4*H:ℤ)
      omega
    have hWin:meets (queryWindowRect432 x D) Q:=
      actualWindowNeighbor432 x d D H hD P1 Q hw hP hm1
    have hPwin:Q∈periodicWindowLifts432 x D S:=by
      rw [hQl] at hWin ⊢
      exact periodicWindowLiftComplete432 x D hN S (l0+k) hWin
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨S,hS,hPwin⟩,hm1⟩

#print axioms actualWindowNeighbor432
#print axioms actualPeriodicWindowMeetingSet432
end
end XuGap.ActualRepairRectCuts432
