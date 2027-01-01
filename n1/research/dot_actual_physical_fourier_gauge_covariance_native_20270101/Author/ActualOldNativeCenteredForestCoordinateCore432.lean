import ActualOldNativeFineCenterCore432
import ActualOldReplicaCoordAdvanceCore432

/-! Literal ordinary old one-grid auxiliary forest, directly on
the original centered native parent coordinates. No hard16
expansion and no substitute siteEquiv. The per-block axis order
is the actual chosen ordinary tag. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativePathEdit948
noncomputable section
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]

def actualOldNativeCoord432(x:Site n)(j:Fin 4):ZMod n:=((coord x j).val:ZMod n)

theorem actualOldNativeCoordAdvance432(x:Site n)(i j:Fin 4):
    actualOldNativeCoord432 (advance x i) j=
      actualOldNativeCoord432 x j+if i=j then 1 else 0:=by
  unfold actualOldNativeCoord432
  rw [coordAdvance]
  by_cases h:i=j
  · subst j
    simp [Fin.val_add,Fin.val_one,ZMod.natCast_mod]
  · simp [h]

theorem actualOldNativeCoordRetreat432(x:Site n)(i j:Fin 4):
    actualOldNativeCoord432 (retreat x i) j=
      actualOldNativeCoord432 x j-(if i=j then 1 else 0):=by
  have h:=actualOldNativeCoordAdvance432 (retreat x i) i j
  rw [advance_retreat] at h
  exact eq_sub_of_add_eq h.symm

theorem actualOldNativeCoordEndSigned432(x:Site n)(p:List Step)(j:Fin 4):
    actualOldNativeCoord432 (endSigned x p) j=
      actualOldNativeCoord432 x j+(signedNet p j:ZMod n):=by
  induction p generalizing x with
  | nil => simp [endSigned,signedNet]
  | cons s p ih =>
    change actualOldNativeCoord432 (endSigned (stepEnd x s) p) j=_
    rw [ih]
    cases s with
    | inl i =>
      rw [show stepEnd x (.inl i)=advance x i from rfl,actualOldNativeCoordAdvance432]
      by_cases h:i=j <;> simp [signedNet,h,List.count_cons] <;> push_cast <;> ring
    | inr i =>
      rw [show stepEnd x (.inr i)=retreat x i from rfl,actualOldNativeCoordRetreat432]
      by_cases h:i=j <;> simp [signedNet,h,List.count_cons] <;> push_cast <;> ring

def actualOldNativeCenteredOffset432(L:ℕ)(x:Site n):LiftVector:=
  fun j=>(((coord x j).val+(L-1)/2)%L:ℕ)-(((L-1)/2:ℕ):ℤ)

def actualOldNativeCenteredRoot432(L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n):Site n:=
  fineCenter L hL hn (physicalParent L x)

theorem actualOldNativeParentCoord432(L:ℕ)(x:Site n)(j:Fin 4):
    (coord (physicalParent (m:=m) L x) j).val=
      (((coord x j).val+(L-1)/2)/L)%m:=by
  have h:=fromNativeSiteCoord (nativeCenteredParent (m:=m) L x) j
  have hh:=congrArg ZMod.val h
  change ((coord (physicalParent (m:=m) L x) j).val:ZMod m).val=
    (nativeCenteredParent (m:=m) L x j).val at hh
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (coord (physicalParent (m:=m) L x) j).isLt,
    nativeCenteredParentVal] at hh
  exact hh

/-- Exact modular identity of genuine native old centered parent
and offset; includes the wrap without changing the physical root. -/
theorem actualOldNativeRootOffset432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(j:Fin 4):
    actualOldNativeCoord432 (actualOldNativeCenteredRoot432 L hL hn x) j+
      (actualOldNativeCenteredOffset432 L x j:ZMod n)=actualOldNativeCoord432 x j:=by
  unfold actualOldNativeCoord432 actualOldNativeCenteredRoot432 actualOldNativeCenteredOffset432
  rw [fineCenterCoord,actualOldNativeParentCoord432]
  let a:ℕ:=(coord x j).val
  let c:ℕ:=(L-1)/2
  let q:ℕ:=(a+c)/L
  let r:ℕ:=(a+c)%L
  change ((L*(q%m):ℕ):ZMod n)+(((r:ℤ)-(c:ℤ):ℤ):ZMod n)=(a:ZMod n)
  have hqm:=Nat.mod_add_div q m
  have hqr:=Nat.mod_add_div (a+c) L
  have hqcast:=congrArg (fun v:ℕ=>(v:ZMod n)) hqm
  have hrcast:=congrArg (fun v:ℕ=>(v:ZMod n)) hqr
  push_cast at hqcast hrcast ⊢
  have hz:(L:ZMod n)*(m:ZMod n)=0:=by
    rw [←Nat.cast_mul,←hn]
    exact ZMod.natCast_self _
  have hv:(L:ZMod n)*((q%m:ℕ):ZMod n)=(L:ZMod n)*(q:ZMod n):=by
    calc
      _=(L:ZMod n)*(((q%m:ℕ):ZMod n)+(m:ZMod n)*((q/m:ℕ):ZMod n)):=by
        rw [mul_add,←mul_assoc,hz,zero_mul,add_zero]
      _=_:=by rw [hqcast]
  rw [hv]
  change (L:ZMod n)*(q:ZMod n)+((r:ZMod n)-(c:ZMod n))=(a:ZMod n)
  linear_combination hrcast


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoordEndSigned432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootOffset432
