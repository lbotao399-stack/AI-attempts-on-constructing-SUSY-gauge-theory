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
#print axioms OriginalActualBasedPathBubble432.actualPositiveSquare
#print axioms OriginalActualBasedPathBubble432.actualSignedSquare_pospos
#print axioms OriginalActualBasedPathBubble432.actualSignedSquare_posneg
#print axioms OriginalActualBasedPathBubble432.actualSignedSquare_negpos
#print axioms OriginalActualBasedPathBubble432.actualSignedSquare_negneg
#print axioms OriginalActualBasedPathBubble432.actualBubbleRoster_length
#print axioms OriginalActualBasedPathBubble432.actualBubbleRoster_corner
#print axioms OriginalActualBasedPathBubble432.actualBubbleRoster_prefix
#print axioms OriginalActualBasedPathBubble432.actualBubbleProduct_cons
#print axioms OriginalActualBasedPathBubble432.actualBubbleTransport
