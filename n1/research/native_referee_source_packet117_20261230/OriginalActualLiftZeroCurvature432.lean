import OriginalActualNativeSignedPathStokes948
import Mathlib.Tactic

/-! Exact based group-valued bubble of a signed elementary lattice step.
Unlike a chord bound, retains every actual plaquette factor with its
physical corner, prefix and order. No path independence or global
gauge fixing; winding words are not cancelled. -/
namespace OriginalActualBasedPathBubble432
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {n:ℕ}[NeZero n]

def positiveSquare (U:Config n)(x:Site n)(i j:Fin 4):SU2:=
  U (x,i)*U (advance x i,j)*(U (advance x j,i))⁻¹*(U (x,j))⁻¹

def signedSquare (U:Config n)(x:Site n)(s t:Step):SU2:=
  (stepUnit U x s*stepUnit U (stepEnd x s) t)*
    (stepUnit U x t*stepUnit U (stepEnd x t) s)⁻¹

theorem actualPositiveSquare (U:Config n)(x:Site n)(i j:Fin 4):
    fundamental (positiveSquare U x i j)=plaquette U x i j:=rfl

theorem actualSignedSquare_pospos (U:Config n)(x:Site n)(i j:Fin 4):
    signedSquare U x (.inl i) (.inl j)=positiveSquare U x i j:=by
  unfold signedSquare positiveSquare stepUnit stepEnd
  group

theorem actualSignedSquare_posneg (U:Config n)(x:Site n)(i j:Fin 4):
    let z:=retreat x j
    signedSquare U x (.inl i) (.inr j)=
      (U (z,j))⁻¹*(positiveSquare U z i j)⁻¹*U (z,j):=by
  dsimp only
  unfold signedSquare positiveSquare
  simp only [stepUnit,stepEnd,advance_retreat,advance_retreat_comm]
  group

theorem actualSignedSquare_negpos (U:Config n)(x:Site n)(i j:Fin 4):
    let z:=retreat x i
    signedSquare U x (.inr i) (.inl j)=
      (U (z,i))⁻¹*(positiveSquare U z i j)⁻¹*U (z,i):=by
  dsimp only
  unfold signedSquare positiveSquare
  simp only [stepUnit,stepEnd,advance_retreat,advance_retreat_comm]
  group

theorem actualSignedSquare_negneg (U:Config n)(x:Site n)(i j:Fin 4):
    let z:=retreat (retreat x i) j
    let g:SU2:=(U (retreat x i,i))⁻¹*(U (z,j))⁻¹
    signedSquare U x (.inr i) (.inr j)=g*positiveSquare U z i j*g⁻¹:=by
  dsimp only
  have ha:advance (retreat (retreat x i) j) i=retreat x j:=by
    rw [retreat_comm x i j,advance_retreat]
  have hb:advance (retreat (retreat x i) j) j=retreat x i:=advance_retreat _ _
  unfold signedSquare positiveSquare
  simp only [stepUnit,stepEnd,ha,hb,retreat_comm x j i]
  group

structure BasedSquare (n:ℕ) where
  pre:List Step
  corner:Site n
  first:Step
  second:Step

def bubbleRoster (x:Site n)(s:Step):List Step→List (BasedSquare n)
  | []=>[]
  | t::p=>⟨[],x,s,t⟩::(bubbleRoster (stepEnd x t) s p).map
      (fun q=>⟨t::q.pre,q.corner,q.first,q.second⟩)

def evalSquare (U:Config n)(x:Site n)(q:BasedSquare n):SU2:=
  let g:=signedTransport U x q.pre
  g*signedSquare U q.corner q.first q.second*g⁻¹

def bubbleProduct (U:Config n)(x:Site n)(s:Step)(p:List Step):SU2:=
  ((bubbleRoster x s p).map (evalSquare U x)).prod

theorem actualBubbleRoster_length (x:Site n)(s:Step)(p:List Step):
    (bubbleRoster x s p).length=p.length:=by
  induction p generalizing x with
  | nil=>rfl
  | cons t p ih=>simp [bubbleRoster,ih]

theorem actualBubbleRoster_corner (x:Site n)(s:Step)(p:List Step):
    ∀q∈bubbleRoster x s p,endSigned x q.pre=q.corner:=by
  induction p generalizing x with
  | nil=>simp [bubbleRoster]
  | cons t p ih=>
    intro q hq
    simp only [bubbleRoster,List.mem_cons,List.mem_map] at hq
    rcases hq with rfl|⟨q,hq,rfl⟩
    · rfl
    · exact ih (stepEnd x t) q hq

theorem actualBubbleRoster_prefix (x:Site n)(s:Step)(p:List Step):
    ∀q∈bubbleRoster x s p,q.pre.length≤p.length:=by
  induction p generalizing x with
  | nil=>simp [bubbleRoster]
  | cons t p ih=>
    intro q hq
    simp only [bubbleRoster,List.mem_cons,List.mem_map] at hq
    rcases hq with rfl|⟨q,hq,rfl⟩
    · simp
    · simpa using Nat.succ_le_succ (ih (stepEnd x t) q hq)

theorem conjugatedListProduct (g:SU2)(v:List SU2):
    (v.map (fun z=>g*z*g⁻¹)).prod=g*v.prod*g⁻¹:=by
  induction v with
  | nil=>simp
  | cons a p ih=>
    simp only [List.map_cons,List.prod_cons,ih]
    group

theorem actualBubbleProduct_cons (U:Config n)(x:Site n)(s t:Step)(p:List Step):
    bubbleProduct U x s (t::p)=
      signedSquare U x s t*stepUnit U x t*
        bubbleProduct U (stepEnd x t) s p*(stepUnit U x t)⁻¹:=by
  unfold bubbleProduct
  simp only [bubbleRoster,List.map_cons,List.prod_cons,List.map_map]
  have h (q:BasedSquare n):
      evalSquare U x ⟨t::q.pre,q.corner,q.first,q.second⟩=
      stepUnit U x t*evalSquare U (stepEnd x t) q*(stepUnit U x t)⁻¹:=by
    unfold evalSquare
    rw [signedTransport]
    group
  change evalSquare U x ⟨[],x,s,t⟩ *
    ((bubbleRoster (stepEnd x t) s p).map (fun q=>
      evalSquare U x ⟨t::q.pre,q.corner,q.first,q.second⟩)).prod = _
  simp_rw [h]
  have hm:((bubbleRoster (stepEnd x t) s p).map (fun q=>
      stepUnit U x t*evalSquare U (stepEnd x t) q*(stepUnit U x t)⁻¹)) =
      (((bubbleRoster (stepEnd x t) s p).map (evalSquare U (stepEnd x t))).map
        (fun z=>stepUnit U x t*z*(stepUnit U x t)⁻¹)):=by
    simp [List.map_map,Function.comp_def]
  rw [hm,conjugatedListProduct]
  simp [evalSquare,signedTransport,mul_assoc]

/-- Exact based bubble product on the actual signed U01 lattice path.
Each square factor has its true prefix and corner, and is present once. -/
theorem actualBubbleTransport (U:Config n)(x:Site n)(s:Step)(p:List Step):
    stepUnit U x s*signedTransport U (stepEnd x s) p=
      bubbleProduct U x s p*signedTransport U x p*stepUnit U (endSigned x p) s:=by
  induction p generalizing x with
  | nil=>simp [signedTransport,endSigned,bubbleProduct,bubbleRoster]
  | cons t p ih=>
    rw [actualBubbleProduct_cons]
    simp only [signedTransport,endSigned]
    rw [signed_step_comm x s t]
    have h:=ih (stepEnd x t)
    have hh:signedTransport U (stepEnd (stepEnd x t) s) p=
        (stepUnit U (stepEnd x t) s)⁻¹*
          (bubbleProduct U (stepEnd x t) s p*signedTransport U (stepEnd x t) p*
            stepUnit U (endSigned (stepEnd x t) p) s):=by
      rw [←h]
      group
    rw [hh,signedSquare]
    group

end
end OriginalActualBasedPathBubble432

namespace OriginalActualBasedPathBubble432
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {n:ℕ}[NeZero n]

def axis : Step→Fin 4
  | .inl i=>i
  | .inr i=>i

def insertAxis (s:Step):List Step→List Step
  | []=>[s]
  | t::p=>if axis s≤axis t then s::t::p else t::insertAxis s p

def axisSort : List Step→List Step
  | []=>[]
  | s::p=>insertAxis s (axisSort p)

def extendSquare (s:Step)(q:BasedSquare n):BasedSquare n:=
  ⟨s::q.pre,q.corner,q.first,q.second⟩

def insertRoster (x:Site n)(s:Step):List Step→List (BasedSquare n)
  | []=>[]
  | t::p=>if axis s≤axis t then [] else
      ⟨[],x,s,t⟩::(insertRoster (stepEnd x t) s p).map (extendSquare t)

def sortRoster (x:Site n):List Step→List (BasedSquare n)
  | []=>[]
  | s::p=>(sortRoster (stepEnd x s) p).map (extendSquare s)++
      insertRoster x s (axisSort p)

def rosterProduct (U:Config n)(x:Site n)(q:List (BasedSquare n)):SU2:=
  (q.map (evalSquare U x)).prod

theorem actualRosterPrefix (U:Config n)(x:Site n)(s:Step)(q:List (BasedSquare n)):
    rosterProduct U x (q.map (extendSquare s))=
      stepUnit U x s*rosterProduct U (stepEnd x s) q*(stepUnit U x s)⁻¹:=by
  unfold rosterProduct
  rw [List.map_map]
  have h (q:BasedSquare n):evalSquare U x (extendSquare s q)=
      stepUnit U x s*evalSquare U (stepEnd x s) q*(stepUnit U x s)⁻¹:=by
    unfold extendSquare evalSquare
    rw [signedTransport]
    group
  change (q.map (fun q=>evalSquare U x (extendSquare s q))).prod=_
  simp_rw [h]
  have hm:(q.map (fun q=>stepUnit U x s*evalSquare U (stepEnd x s) q*
      (stepUnit U x s)⁻¹))=((q.map (evalSquare U (stepEnd x s))).map
      (fun z=>stepUnit U x s*z*(stepUnit U x s)⁻¹)):=by
    simp [List.map_map,Function.comp_def]
  rw [hm,conjugatedListProduct]

theorem actualInsertAxisLength (s:Step)(p:List Step):
    (insertAxis s p).length=p.length+1:=by
  induction p with
  | nil=>rfl
  | cons t p ih=>
    unfold insertAxis
    split <;> simp [ih]

theorem actualAxisSortLength (p:List Step):
    (axisSort p).length=p.length:=by
  induction p with
  | nil=>rfl
  | cons s p ih=>simp [axisSort,actualInsertAxisLength,ih]

theorem actualInsertRosterLength (x:Site n)(s:Step)(p:List Step):
    (insertRoster x s p).length≤p.length:=by
  induction p generalizing x with
  | nil=>rfl
  | cons t p ih=>
    unfold insertRoster
    split
    · simp
    · simpa using Nat.succ_le_succ (ih (stepEnd x t))

theorem actualSortRosterLength (x:Site n)(p:List Step):
    (sortRoster x p).length≤p.length^2:=by
  induction p generalizing x with
  | nil=>simp [sortRoster]
  | cons s p ih=>
    have h:=ih (stepEnd x s)
    have h' :=actualInsertRosterLength x s (axisSort p)
    rw [actualAxisSortLength] at h'
    simp only [sortRoster,List.length_append,List.length_map,List.length_cons]
    nlinarith

theorem actualInsertRosterTransport (U:Config n)(x:Site n)(s:Step)(p:List Step):
    signedTransport U x (s::p)=rosterProduct U x (insertRoster x s p)*
      signedTransport U x (insertAxis s p):=by
  induction p generalizing x with
  | nil=>simp [insertRoster,insertAxis,rosterProduct]
  | cons t p ih=>
    unfold insertRoster insertAxis
    split
    · simp [rosterProduct]
    · have h:=ih (stepEnd x t)
      have hh : rosterProduct U x (⟨[],x,s,t⟩::
          (insertRoster (stepEnd x t) s p).map (extendSquare t))=
          signedSquare U x s t*stepUnit U x t*
            rosterProduct U (stepEnd x t) (insertRoster (stepEnd x t) s p)*
              (stepUnit U x t)⁻¹:=by
        simp only [rosterProduct,List.map_cons,List.prod_cons]
        change evalSquare U x ⟨[],x,s,t⟩*
          rosterProduct U x ((insertRoster (stepEnd x t) s p).map (extendSquare t))=_
        rw [actualRosterPrefix]
        simp [evalSquare,signedTransport,mul_assoc,rosterProduct]
      rw [hh]
      simp only [signedTransport] at h ⊢
      rw [signed_step_comm x s t]
      calc
        _ = signedSquare U x s t*stepUnit U x t*(stepUnit U (stepEnd x t) s * signedTransport U (stepEnd (stepEnd x t) s) p) := by unfold signedSquare; group
        _ = _ := by rw [h]; group

theorem actualSortedTransport (U:Config n)(x:Site n)(p:List Step):
    signedTransport U x p=rosterProduct U x (sortRoster x p)*
      signedTransport U x (axisSort p):=by
  induction p generalizing x with
  | nil=>simp [sortRoster,axisSort,rosterProduct,signedTransport]
  | cons s p ih=>
    have h:=ih (stepEnd x s)
    have hr := actualInsertRosterTransport U x s (axisSort p)
    change signedTransport U x (s::p)=rosterProduct U x ((sortRoster (stepEnd x s) p).map (extendSquare s)++insertRoster x s (axisSort p))*signedTransport U x (insertAxis s (axisSort p))
    have hp:rosterProduct U x ((sortRoster (stepEnd x s) p).map (extendSquare s)++
        insertRoster x s (axisSort p))=
        (stepUnit U x s*rosterProduct U (stepEnd x s) (sortRoster (stepEnd x s) p)*
        (stepUnit U x s)⁻¹)*rosterProduct U x (insertRoster x s (axisSort p)):=by
      unfold rosterProduct
      rw [List.map_append,List.prod_append]
      change rosterProduct U x ((sortRoster (stepEnd x s) p).map (extendSquare s))*
        rosterProduct U x (insertRoster x s (axisSort p))=_
      rw [actualRosterPrefix]
      rfl
    rw [hp]
    simp only [signedTransport] at hr ⊢
    rw [h]
    calc
      _ = (stepUnit U x s*rosterProduct U (stepEnd x s) (sortRoster (stepEnd x s) p)*(stepUnit U x s)⁻¹)*(stepUnit U x s*signedTransport U (stepEnd x s) (axisSort p)) := by group
      _ = _ := by rw [hr]; group

theorem actualInsertPerm (s:Step)(p:List Step):
    (insertAxis s p).Perm (s::p):=by
  induction p with
  | nil=>rfl
  | cons t p ih=>
    simp only [insertAxis]
    split
    · rfl
    · exact (List.Perm.cons t ih).trans (List.Perm.swap s t p)

theorem actualSortedPerm (p:List Step):
    (axisSort p).Perm p:=by
  induction p with
  | nil=>rfl
  | cons s p ih=>exact (actualInsertPerm s (axisSort p)).trans (List.Perm.cons s ih)

theorem actualInsertSorted (s:Step)(p:List Step)
    (hp:p.Pairwise (fun a b=>axis a≤axis b)):
    (insertAxis s p).Pairwise (fun a b=>axis a≤axis b):=by
  induction p with
  | nil=>simp [insertAxis]
  | cons t p ih=>
    rw [List.pairwise_cons] at hp
    simp only [insertAxis]
    split
    · rw [List.pairwise_cons]
      constructor
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · assumption
        · exact le_trans (by assumption) (hp.1 b hb)
      · exact List.pairwise_cons.mpr hp
    · rw [List.pairwise_cons]
      constructor
      · intro b hb
        have hh := (actualInsertPerm s p).mem_iff.mp hb
        rcases List.mem_cons.mp hh with rfl|hh
        · exact le_of_lt (lt_of_not_ge (by assumption))
        · exact hp.1 b hh
      · exact ih hp.2

theorem actualAxisSorted (p:List Step):
    (axisSort p).Pairwise (fun a b=>axis a≤axis b):=by
  induction p with
  | nil=>simp [axisSort]
  | cons s p ih=>exact actualInsertSorted s (axisSort p) ih

theorem actualInsertCorners (x:Site n)(s:Step)(p:List Step):
    ∀q∈insertRoster x s p,endSigned x q.pre=q.corner:=by
  induction p generalizing x with
  | nil=>simp [insertRoster]
  | cons t p ih=>
    unfold insertRoster
    split
    · simp
    · intro q hq
      simp only [List.mem_cons,List.mem_map] at hq
      rcases hq with rfl|⟨q,hq,rfl⟩
      · rfl
      · exact ih (stepEnd x t) q hq

theorem actualInsertPrefixes (x:Site n)(s:Step)(p:List Step):
    ∀q∈insertRoster x s p,q.pre.length≤p.length:=by
  induction p generalizing x with
  | nil=>simp [insertRoster]
  | cons t p ih=>
    unfold insertRoster
    split
    · simp
    · intro q hq
      simp only [List.mem_cons,List.mem_map] at hq
      rcases hq with rfl|⟨q,hq,rfl⟩
      · simp
      · simpa [extendSquare] using Nat.succ_le_succ (ih (stepEnd x t) q hq)

theorem actualSortCorners (x:Site n)(p:List Step):
    ∀q∈sortRoster x p,endSigned x q.pre=q.corner:=by
  induction p generalizing x with
  | nil=>simp [sortRoster]
  | cons s p ih=>
    intro q hq
    simp only [sortRoster,List.mem_append,List.mem_map] at hq
    rcases hq with ⟨q,hq,rfl⟩|hq
    · exact ih (stepEnd x s) q hq
    · exact actualInsertCorners x s (axisSort p) q hq

theorem actualSortPrefixes (x:Site n)(p:List Step):
    ∀q∈sortRoster x p,q.pre.length≤p.length:=by
  induction p generalizing x with
  | nil=>simp [sortRoster]
  | cons s p ih=>
    intro q hq
    simp only [sortRoster,List.mem_append,List.mem_map] at hq
    rcases hq with ⟨q,hq,rfl⟩|hq
    · simpa [extendSquare] using Nat.succ_le_succ (ih (stepEnd x s) q hq)
    · have h:=actualInsertPrefixes x s (axisSort p) q hq
      rw [actualAxisSortLength] at h
      exact h.trans (Nat.le_succ _)

end
end OriginalActualBasedPathBubble432


namespace OriginalActualBasedPathBubble432
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {n:ℕ}[NeZero n]

def opposite:Step→Step
  | .inl i=>.inr i
  | .inr i=>.inl i

local instance : BEq Step := ⟨fun a b=>decide (a=b)⟩
local instance : LawfulBEq Step where
  eq_of_beq := of_decide_eq_true
  rfl := by simp [BEq.beq]

def liftNet (p:List Step)(i:Fin 4):ℤ:=
  (p.count (.inl i):ℤ)-(p.count (.inr i):ℤ)

theorem actualOppositeAxis (s:Step):axis (opposite s)=axis s:=by cases s<;>rfl

theorem actualStepUndo (x:Site n)(s:Step):stepEnd (stepEnd x s) (opposite s)=x:=by
  cases s <;> simp [opposite,stepEnd,retreat_advance,advance_retreat]

theorem actualUnitUndo (U:Config n)(x:Site n)(s:Step):
    stepUnit U x s*stepUnit U (stepEnd x s) (opposite s)=1:=by
  cases s <;> simp [opposite,stepEnd,stepUnit,retreat_advance]

theorem actualTransportAppend (U:Config n)(x:Site n)(v w:List Step):
    signedTransport U x (v++w)=signedTransport U x v*signedTransport U (endSigned x v) w:=by
  induction v generalizing x with
  | nil=>simp [signedTransport,endSigned]
  | cons s v ih=>simp [signedTransport,endSigned,ih,mul_assoc]

theorem actualCancelAdjacent (U:Config n)(x:Site n)(s:Step)(p:List Step):
    signedTransport U x (s::opposite s::p)=signedTransport U x p:=by
  simp only [signedTransport,actualStepUndo]
  rw [←mul_assoc,actualUnitUndo,one_mul]

theorem actualSameAxisSquare (U:Config n)(x:Site n)(s t:Step)
    (h:axis s=axis t):signedSquare U x s t=1:=by
  cases s with
  | inl i=>
    cases t with
    | inl j=>
      change i=j at h
      subst j
      simp [signedSquare]
    | inr j=>
      change i=j at h
      subst j
      have h1:=actualUnitUndo U x (.inl i)
      have h2:=actualUnitUndo U x (.inr i)
      simp only [opposite] at h1 h2
      unfold signedSquare
      rw [h1,h2]
      simp
  | inr i=>
    cases t with
    | inl j=>
      change i=j at h
      subst j
      have h1:=actualUnitUndo U x (.inr i)
      have h2:=actualUnitUndo U x (.inl i)
      simp only [opposite] at h1 h2
      unfold signedSquare
      rw [h1,h2]
      simp
    | inr j=>
      change i=j at h
      subst j
      simp [signedSquare]

theorem actualBubbleSameAxis (U:Config n)(x:Site n)(s:Step)(p:List Step)
    (h:∀t∈p,axis s=axis t):bubbleProduct U x s p=1:=by
  induction p generalizing x with
  | nil=>simp [bubbleProduct,bubbleRoster]
  | cons t p ih=>
    rw [actualBubbleProduct_cons,actualSameAxisSquare U x s t (h t (by simp)),
      ih (stepEnd x t) (fun v hv=>h v (by simp [hv]))]
    simp

theorem actualEndPass (x:Site n)(s:Step)(v:List Step):
    endSigned (stepEnd x s) v=stepEnd (endSigned x v) s:=by
  induction v generalizing x with
  | nil=>rfl
  | cons t v ih=>
    simp only [endSigned]
    rw [signed_step_comm x s t]
    exact ih (stepEnd x t)

theorem actualSameAxisPass (U:Config n)(x:Site n)(s:Step)(v w:List Step)
    (h:∀t∈v,axis s=axis t):
    signedTransport U x (s::(v++opposite s::w))=signedTransport U x (v++w):=by
  have hb:=actualBubbleTransport U x s v
  rw [actualBubbleSameAxis U x s v h,one_mul] at hb
  simp only [signedTransport,actualTransportAppend]
  rw [←mul_assoc,hb,mul_assoc,actualEndPass]
  have hcancel:=actualCancelAdjacent U (endSigned x v) s w
  simp only [signedTransport] at hcancel
  rw [hcancel]

theorem actualLiftPerm (p q:List Step)(h:p.Perm q)(i:Fin 4):
    liftNet p i=liftNet q i:=by
  unfold liftNet
  rw [h.count_eq,h.count_eq]

theorem actualNetHeadOpposite (s:Step)(p:List Step)
    (h:∀i,liftNet (s::p) i=0):opposite s∈p:=by
  have h0:=h (axis s)
  cases s with
  | inl i=>
    simp [axis,liftNet] at h0
    apply List.count_pos_iff.mp
    change 0<List.count (.inr i) p
    omega
  | inr i=>
    simp [axis,liftNet] at h0
    apply List.count_pos_iff.mp
    change 0<List.count (.inl i) p
    omega

theorem actualNetRemoveOpposite (s:Step)(v w:List Step)(i:Fin 4):
    liftNet (s::(v++opposite s::w)) i=liftNet (v++w) i:=by
  unfold liftNet
  simp only [List.count_cons,List.count_append]
  cases s with
  | inl j => by_cases h:j=i <;> simp [opposite,beq_iff_eq,h]; omega
  | inr j => by_cases h:j=i <;> simp [opposite,beq_iff_eq,h]; omega

theorem actualSortedLiftZero (U:Config n)(x:Site n)(p:List Step)
    (hs:p.Pairwise (fun a b=>axis a≤axis b))
    (hz:∀i,liftNet p i=0):signedTransport U x p=1:=by
  induction hlen:p.length using Nat.strong_induction_on generalizing p x with
  | h k ih=>
    cases p with
    | nil=>rfl
    | cons s p=>
      obtain ⟨v,w,hp⟩:=List.append_of_mem (actualNetHeadOpposite s p hz)
      subst p
      have hs0:=List.pairwise_cons.mp hs
      have hpv:=List.pairwise_append.mp hs0.2
      have hh:∀t∈v,axis s=axis t:=by
        intro t ht
        apply le_antisymm
        · exact hs0.1 t (List.mem_append_left _ ht)
        · have h:=hpv.2.2 t ht (opposite s) (by simp)
          simpa [actualOppositeAxis] using h
      rw [actualSameAxisPass U x s v w hh]
      apply ih (v++w).length
      · simp at hlen ⊢
        omega
      · exact List.Pairwise.sublist ((List.Sublist.refl v).append ((List.Sublist.refl w).cons (opposite s))) hs0.2
      · intro i
        rw [←actualNetRemoveOpposite s v w i]
        exact hz i
      · rfl

/-- A true lift-zero signed physical word is exactly a product of its actual
based plaquette factors. Torus endpoint equality alone is NOT enough. -/
theorem actualLiftZeroCurvatureProduct (U:Config n)(x:Site n)(p:List Step)
    (hz:∀i,liftNet p i=0):
    signedTransport U x p=rosterProduct U x (sortRoster x p):=by
  rw [actualSortedTransport]
  have h:∀i,liftNet (axisSort p) i=0:=by
    intro i
    rw [actualLiftPerm _ _ (actualSortedPerm p)]
    exact hz i
  rw [actualSortedLiftZero U x _ (actualAxisSorted p) h,mul_one]

end
end OriginalActualBasedPathBubble432
#print axioms OriginalActualBasedPathBubble432.actualOppositeAxis
#print axioms OriginalActualBasedPathBubble432.actualStepUndo
#print axioms OriginalActualBasedPathBubble432.actualUnitUndo
#print axioms OriginalActualBasedPathBubble432.actualTransportAppend
#print axioms OriginalActualBasedPathBubble432.actualCancelAdjacent
#print axioms OriginalActualBasedPathBubble432.actualSameAxisSquare
#print axioms OriginalActualBasedPathBubble432.actualBubbleSameAxis
#print axioms OriginalActualBasedPathBubble432.actualEndPass
#print axioms OriginalActualBasedPathBubble432.actualSameAxisPass
#print axioms OriginalActualBasedPathBubble432.actualLiftPerm
#print axioms OriginalActualBasedPathBubble432.actualNetHeadOpposite
#print axioms OriginalActualBasedPathBubble432.actualNetRemoveOpposite
#print axioms OriginalActualBasedPathBubble432.actualSortedLiftZero
#print axioms OriginalActualBasedPathBubble432.actualLiftZeroCurvatureProduct
