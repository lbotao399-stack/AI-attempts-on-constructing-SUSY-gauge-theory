import ActualFirstNativeScalarReanchor432

/-! Strengthened actual native permutation-chain witness: only
adjacent swaps and local complete swept plaquette roster.
Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def firstEditOnlySwap {p q:List Step}:Edit p q→Prop
  | .swap _ _ _ _=>True
  | .cancel _ _ _=>False
  | .insert _ _ _=>False

def firstChainOnlySwaps {p q:List Step}:Chain p q→Prop
  | .nil _=>True
  | .cons e t=>firstEditOnlySwap e∧firstChainOnlySwaps t

theorem firstPrependChainOnlySwaps (s:Step){p q:List Step}(t:Chain p q)
    (h:firstChainOnlySwaps t):firstChainOnlySwaps (prependChain s t):=by
  induction t with
  | nil => trivial
  | cons e t ih =>
    exact ⟨by cases e <;> exact h.1,ih h.2⟩

theorem firstChainTransOnlySwaps {p q r:List Step}(t:Chain p q)(u:Chain q r)
    (ht:firstChainOnlySwaps t)(hu:firstChainOnlySwaps u):
    firstChainOnlySwaps (chainTrans t u):=by
  induction t with
  | nil=>exact hu
  | cons e t ih=>exact ⟨ht.1,ih ht.2⟩

theorem firstBubbleOnlySwaps (s:Step)(a b:List Step):
    firstChainOnlySwaps (bubble s a b):=by
  induction a with
  | nil => trivial
  | cons u a ih =>
    exact firstChainTransOnlySwaps _ _
      (firstPrependChainOnlySwaps u _ ih) ⟨trivial,trivial⟩

theorem firstPermSwapChain (p q:List Step)(h:p.Perm q):
    ∃ t:Chain p q,chainSwaps t≤p.length^2∧firstChainOnlySwaps t :=by
  induction q generalizing p with
  | nil=>
    have he:p=[]:=List.length_eq_zero_iff.mp (by simpa using h.length_eq)
    subst p
    exact ⟨.nil [],by simp [chainSwaps],trivial⟩
  | cons s q ih=>
    have hm:s∈p:=h.mem_iff.mpr (by simp)
    obtain ⟨a,b,rfl⟩:=List.append_of_mem hm
    have hq:(a++b).Perm q:=(List.perm_middle.symm.trans h).cons_inv
    obtain ⟨t,ht,honly⟩:=ih (a++b) hq
    refine ⟨chainTrans (bubble s a b) (prependChain s t),?_,
      firstChainTransOnlySwaps _ _ (firstBubbleOnlySwaps s a b)
        (firstPrependChainOnlySwaps s _ honly)⟩
    rw [chainTrans_swaps,prependChain_swaps,bubble_swaps]
    calc
      _≤a.length+(a++b).length^2:=Nat.add_le_add_left ht _
      _≤(a++s::b).length^2:=by
        simp only [List.length_append,List.length_cons]
        rw [show a.length+(b.length+1)=a.length+b.length+1 by omega,
          show (a.length+b.length+1)^2=(a.length+b.length)^2+2*(a.length+b.length)+1 by ring]
        omega

/-- Exact lower positive square anchor, with actual negative
predecessors; retain the ordered axes even for a null swap. -/
def firstLocalSquare (x:Site n):Step→Step→Site n×Fin 4×Fin 4
  | .inl j,.inl i=>(x,j,i)
  | .inr j,.inl i=>(retreat x j,j,i)
  | .inl j,.inr i=>(retreat x i,j,i)
  | .inr j,.inr i=>(retreat (retreat x j) i,j,i)

def firstEditSquare (x:Site n){p q:List Step}:Edit p q→List (Site n×Fin 4×Fin 4)
  | .swap prefix _ s t=>[firstLocalSquare (endSigned x prefix) s t]
  | .cancel _ _ _=>[]
  | .insert _ _ _=>[]

def firstChainSquares (x:Site n){p q:List Step}:Chain p q→List (Site n×Fin 4×Fin 4)
  | .nil _=>[]
  | .cons e t=>firstEditSquare x e++firstChainSquares x t

def firstSquareReads (s:Site n×Fin 4×Fin 4):List (Link n):=
  [(s.1,s.2.1),(advance s.1 s.2.1,s.2.2),
    (advance s.1 s.2.2,s.2.1),(s.1,s.2.2)]

def firstChainSquareReads (x:Site n){p q:List Step}(t:Chain p q):List (Link n):=
  (firstChainSquares x t).flatMap firstSquareReads

theorem firstChainSquaresCount (x:Site n){p q:List Step}(t:Chain p q):
    (firstChainSquares x t).length=chainSwaps t:=by
  induction t with
  | nil=>rfl
  | cons e t ih=>cases e <;> simp [firstChainSquares,chainSwaps,firstEditSquare,editSwaps,ih]

local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup

def firstSquareActualPrice (U:Config n)(s:Site n×Fin 4×Fin 4):ℝ :=
  ‖plaquette U s.1 s.2.1 s.2.2-1‖

theorem firstSquarePriceExact (U:Config n)(x:Site n)(s t:Step):
    firstSquareActualPrice U (firstLocalSquare x s t)=squarePrice U x s t:=by
  rcases s with i|i <;> rcases t with j|j <;> rfl

theorem firstChainPriceReadExact (U:Config n)(x:Site n){p q:List Step}(t:Chain p q):
    chainPrice U x t=((firstChainSquares x t).map (firstSquareActualPrice U)).sum:=by
  induction t with
  | nil=>rfl
  | cons e t ih=>
    cases e with
    | swap a b s u=>
      simp [chainPrice,firstChainSquares,firstEditSquare,editPrice,
        firstSquarePriceExact,ih]
    | cancel a b s=>simp [chainPrice,firstChainSquares,firstEditSquare,editPrice,ih]
    | insert a b s=>simp [chainPrice,firstChainSquares,firstEditSquare,editPrice,ih]

/-- Every intermediate full word length of this witness is fixed,
so no hidden insert/cancel detour can enlarge the geometry. -/
theorem firstSwapChainLength {p q:List Step}(t:Chain p q)
    (h:firstChainOnlySwaps t):p.length=q.length:=by
  induction t with
  | nil=>rfl
  | cons e t ih=>
    have h0:=ih h.2
    cases e with
    | swap a b s u=>simpa using h0
    | cancel _ _ _=>exact False.elim h.1
    | insert _ _ _=>exact False.elim h.1

def firstNativeReanchorOnlySwapChain (u v:ActualOldNativeEllColumn432):
    Chain ((actualOldNativeEllColumnPath432 u++
      actualOldNativeEllColumnPath432 (firstNativeReanchorColumn u v))++
      padding (actualOldNativeEllColumnPath432 v))
    (actualOldNativeEllColumnPath432 v++
      padding (actualOldNativeEllColumnPath432 u++
        actualOldNativeEllColumnPath432 (firstNativeReanchorColumn u v))) :=
  Classical.choose (firstPermSwapChain _ _ (padding_perm _ _ (firstNativeReanchorSameLift u v)))

theorem firstNativeReanchorOnlySwapChain_property (u v:ActualOldNativeEllColumn432):
    firstChainOnlySwaps (firstNativeReanchorOnlySwapChain u v) :=
  (Classical.choose_spec (firstPermSwapChain _ _ (padding_perm _ _
    (firstNativeReanchorSameLift u v)))).2

theorem firstNativeReanchorOnlySwapChain_count (u v:ActualOldNativeEllColumn432):
    chainSwaps (firstNativeReanchorOnlySwapChain u v) ≤
      ((actualOldNativeEllColumnPath432 u++
        actualOldNativeEllColumnPath432 (firstNativeReanchorColumn u v))++
        padding (actualOldNativeEllColumnPath432 v)).length^2 :=
  (Classical.choose_spec (firstPermSwapChain _ _ (padding_perm _ _
    (firstNativeReanchorSameLift u v)))).1

def firstActualReanchorSweptReads (x:Site n)(u v:ActualOldNativeEllColumn432):List (Link n):=
  firstChainSquareReads x (firstNativeReanchorOnlySwapChain u v)

theorem firstActualReanchorSweptChord (U:Config n)(x:Site n)(u v:ActualOldNativeEllColumn432):
    XuGap.ActualNativeNonabelianPathStokes948.chord
      (signedTransport U x (actualOldNativeEllColumnPath432 u++
        actualOldNativeEllColumnPath432 (firstNativeReanchorColumn u v)))
      (signedTransport U x (actualOldNativeEllColumnPath432 v)) ≤
      chainPrice U x (firstNativeReanchorOnlySwapChain u v):=by
  have h:=chainChord U x (firstNativeReanchorOnlySwapChain u v)
  rw [pad_transport,pad_transport] at h
  exact h

end Step17Source.Occupied.Marked.OlderReferenceFirst
