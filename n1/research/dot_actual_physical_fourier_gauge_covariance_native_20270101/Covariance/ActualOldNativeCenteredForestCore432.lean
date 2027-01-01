import OriginalActualRepairCompatiblePair851
import ActualOrderedLiftRouteCore432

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
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {n m:ℕ}[NeZero n][NeZero m]

def actualOldNativeCoord432(x:Site n)(j:Fin 4):ZMod n:=((coord x j).val:ZMod n)

theorem actualOldNativeCoordAdvance432(x:Site n)(i j:Fin 4):
    actualOldNativeCoord432 (advance x i) j=
      actualOldNativeCoord432 x j+if i=j then 1 else 0:=by
  unfold actualOldNativeCoord432
  rw [coordAdvance]
  by_cases h:i=j
  · subst j
    simp [Fin.val_add,ZMod.natCast_mod]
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
      by_cases h:i=j <;> simp [signedNet,h] <;> ring
    | inr i =>
      rw [show stepEnd x (.inr i)=retreat x i from rfl,actualOldNativeCoordRetreat432]
      by_cases h:i=j <;> simp [signedNet,h] <;> ring

def actualOldNativeCenteredOffset432(L:ℕ)(x:Site n):LiftVector:=
  fun j=>(((coord x j).val+(L-1)/2)%L:ℕ)-(((L-1)/2:ℕ):ℤ)

def actualOldNativeCenteredRoot432(L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n):Site n:=
  fineCenter L hL hn (physicalParent L x)

theorem actualOldNativeParentCoord432(L:ℕ)(x:Site n)(j:Fin 4):
    (coord (physicalParent (m:=m) L x) j).val=
      (((coord x j).val+(L-1)/2)/L)%m:=by
  have h:=fromNativeSiteCoord (nativeCenteredParent (m:=m) L x) j
  have hh:=congrArg ZMod.val h
  have hlt := (coord (fromNativeSite (nativeCenteredParent (m:=m) L x)) j).isLt
  have hh' : (coord (fromNativeSite (nativeCenteredParent (m:=m) L x)) j).val % m =
      (((coord x j).val+(L-1)/2)/L)%m := by
    simpa [nativeCenteredParent,ZMod.val_natCast] using hh
  rw [Nat.mod_eq_of_lt hlt] at hh'
  exact hh'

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
  rw [←add_sub_assoc]
  linear_combination hrcast

/-- One actual native block axis order per physical parent. -/
def actualOldNativeTreeRoute432(L:ℕ)(tag:Site m→FrameOrder)(x:Site n):List Step:=
  actualOrderedLiftRoute (tag (physicalParent L x)) (actualOldNativeCenteredOffset432 L x)

theorem actualOldNativeTreeRouteEnd432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder)(x:Site n):
    endSigned (actualOldNativeCenteredRoot432 L hL hn x) (actualOldNativeTreeRoute432 L tag x)=x:=by
  apply siteCoordInjective
  intro j
  change actualOldNativeCoord432 (endSigned _ _) j=actualOldNativeCoord432 x j
  rw [actualOldNativeCoordEndSigned432,actualOldNativeTreeRoute432,actualOrderedLiftNet]
  exact actualOldNativeRootOffset432 L hL hn x j

theorem actualOldNativeOffsetBound432(L:ℕ)(hL:0<L)(x:Site n)(j:Fin 4):
    (actualOldNativeCenteredOffset432 L x j).natAbs≤L-1:=by
  unfold actualOldNativeCenteredOffset432
  have h:=Nat.mod_lt ((coord x j).val+(L-1)/2) hL
  omega

theorem actualOldNativeTreeRouteLen432
    (L:ℕ)(hL:0<L)(tag:Site m→FrameOrder)(x:Site n):
    (actualOldNativeTreeRoute432 L tag x).length≤4*(L-1):=by
  unfold actualOldNativeTreeRoute432 actualOrderedLiftRoute
  simp only [List.length_append]
  have h(j:Fin 4):
      (axisRoute j (actualOldNativeCenteredOffset432 L x j)).length≤L-1:=by
    unfold axisRoute
    split <;> simp [actualOldNativeOffsetBound432 L hL x j]
  have h0:=h (tag (physicalParent L x) 0)
  have h1:=h (tag (physicalParent L x) 1)
  have h2:=h (tag (physicalParent L x) 2)
  have h3:=h (tag (physicalParent L x) 3)
  omega

theorem actualOldNativeRootFineCenter432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(y:Site m):
    actualOldNativeCenteredRoot432 L hL hn (fineCenter L hL hn y)=fineCenter L hL hn y:=by
  unfold actualOldNativeCenteredRoot432
  rw [fineCenterParent]

theorem actualOldNativeRouteAtFineCenter432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder)(y:Site m):
    actualOldNativeTreeRoute432 L tag (fineCenter L hL hn y)=[]:=by
  have hc:(L-1)/2<L:=by omega
  have hz:actualOldNativeCenteredOffset432 L (fineCenter L hL hn y)=(fun _=>0):=by
    funext j
    unfold actualOldNativeCenteredOffset432
    rw [fineCenterCoord]
    simp [Nat.mod_eq_of_lt hc]
  simp [actualOldNativeTreeRoute432,hz,actualOrderedLiftRoute,axisRoute]


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeTreeRouteEnd432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRouteAtFineCenter432
