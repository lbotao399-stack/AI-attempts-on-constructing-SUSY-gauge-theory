import B7ActualOldTopPhiCubeConvolution432
import OriginalActualNativePermPath948

/-! Actual OLD top canonical ell route correction: same true
unexpanded left/phi/right occurrence, signed predecessor/
successor route, and actual same-lift canonical path.
Each actual path edit yields TWO matrix chord terms using
the genuine raw native transport/color projection. Padded
inverse pairs transport identically; the constructive
permutation source is restricted to SWAP-only chain.
No off-physical fake curvature or assumed full short lift.
Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators Matrix

/-- Actual unexpanded d2^sharp φ d2 signed column occurrence,
before evaluating cube completion. Both finite exterior
incidences use the actual same HistFace differential. -/
structure ActualOldTopPhiLeafKey432 where
  I:HistThree
  leftAxis:Fin 4
  leftShift:Bool
  v:LiftVector
  J':HistTwo
  rightAxis:Fin 4
  rightShift:Bool

def actualOldTopPhiLeafCoeff432(row:ActualOrdinaryRowConstants)
    (J:HistTwo)(q:ActualOldTopPhiLeafKey432):ℝ:=
  (actualHistD2Coeff432 q.I J q.leftAxis:ℝ)*
    (if q.leftShift then 1 else -1)*actualOldTopPhiCoeff432 row q.v*
    (actualHistD2Coeff432 q.I q.J' q.rightAxis:ℝ)*
    (if q.rightShift then 1 else -1)

def actualOldTopPhiLeafConcat432(q:ActualOldTopPhiLeafKey432):List Step:=
  (if q.leftShift then [Sum.inr q.leftAxis] else [])++
    canonicalRoute q.v++
    (if q.rightShift then [Sum.inl q.rightAxis] else [])

def actualOldTopPhiLeafCanonical432(q:ActualOldTopPhiLeafKey432):List Step:=
  canonicalRoute (signedNet (actualOldTopPhiLeafConcat432 q))

theorem actualOldTopPhiLeafSameLift432(q:ActualOldTopPhiLeafKey432):
    SameLift (actualOldTopPhiLeafConcat432 q) (actualOldTopPhiLeafCanonical432 q):=by
  intro j
  have h:=canonicalRoute_net (signedNet (actualOldTopPhiLeafConcat432 q)) j
  unfold signedNet at h
  unfold actualOldTopPhiLeafCanonical432
  omega

/-- Strengthen the existing actual constructive bubble/
permutation proof by retaining that each instruction is
a swap. This guarantees linear intermediate length, not
merely a bound on swaps allowing arbitrary insertions. -/
def actualOldTopOnlySwaps432 {p q:List Step}:Chain p q→Prop
  | .nil _=>True
  | .cons (.swap _ _ _ _) t=>actualOldTopOnlySwaps432 t
  | .cons (.cancel _ _ _) _=>False
  | .cons (.insert _ _ _) _=>False

theorem actualOldTopPrependPure432(s:Step){p q:List Step}(t:Chain p q)
    (h:actualOldTopOnlySwaps432 t):
    actualOldTopOnlySwaps432 (prependChain s t):=by
  induction t with
  | nil=>trivial
  | cons e t ih=>cases e <;> simp_all [actualOldTopOnlySwaps432,prependChain,prependEdit]

theorem actualOldTopTransPure432{p q r:List Step}(t:Chain p q)(u:Chain q r)
    (ht:actualOldTopOnlySwaps432 t)(hu:actualOldTopOnlySwaps432 u):
    actualOldTopOnlySwaps432 (chainTrans t u):=by
  induction t with
  | nil=>simpa [chainTrans] using hu
  | cons e t ih=>cases e <;> simp_all [actualOldTopOnlySwaps432,chainTrans]

theorem actualOldTopBubblePure432(s:Step)(a b:List Step):
    actualOldTopOnlySwaps432 (bubble s a b):=by
  induction a with
  | nil=>trivial
  | cons u a ih=>
    unfold bubble
    exact actualOldTopTransPure432 _ _
      (actualOldTopPrependPure432 u _ ih) (by trivial)

theorem actualOldTopPermPure432(p q:List Step)(h:p.Perm q):
    ∃ t:Chain p q, actualOldTopOnlySwaps432 t ∧ chainSwaps t≤p.length^2:=by
  induction q generalizing p with
  | nil=>
    have he:p=[]:=List.length_eq_zero_iff.mp (by simpa using h.length_eq)
    subst p
    exact ⟨.nil [],by trivial,by simp [chainSwaps]⟩
  | cons s q ih=>
    have hm:s∈p:=h.mem_iff.mpr (by simp)
    obtain ⟨a,b,rfl⟩:=List.append_of_mem hm
    have hq:(a++b).Perm q:=(List.perm_middle.symm.trans h).cons_inv
    obtain ⟨t,ht,hn⟩:=ih (a++b) hq
    refine ⟨chainTrans (bubble s a b) (prependChain s t),
      actualOldTopTransPure432 _ _ (actualOldTopBubblePure432 s a b)
        (actualOldTopPrependPure432 s t ht),?_⟩
    rw [chainTrans_swaps,prependChain_swaps,bubble_swaps]
    calc
      _≤a.length+(a++b).length^2:=Nat.add_le_add_left hn _
      _≤(a++s::b).length^2:=by
        simp only [List.length_append,List.length_cons]
        rw [show a.length+(b.length+1)=a.length+b.length+1 by omega,
          show (a.length+b.length+1)^2=(a.length+b.length)^2+2*(a.length+b.length)+1 by ring]
        omega

/-- Padded counterpart permutation, exactly the original
actual same-lift source; choose from strengthened constructive
swap-only theorem. This selection depends ONLY on true lifted
path labels, not numerical U, guard or fitted output. -/
def actualOldTopPhiLeafSwapChain432(q:ActualOldTopPhiLeafKey432):
    Chain (actualOldTopPhiLeafConcat432 q++padding (actualOldTopPhiLeafCanonical432 q))
      (actualOldTopPhiLeafCanonical432 q++padding (actualOldTopPhiLeafConcat432 q)):=
  Classical.choose (actualOldTopPermPure432 _ _
    (padding_perm _ _ (actualOldTopPhiLeafSameLift432 q)))

theorem actualOldTopPhiLeafSwapChainPure432(q:ActualOldTopPhiLeafKey432):
    actualOldTopOnlySwaps432 (actualOldTopPhiLeafSwapChain432 q) ∧
      chainSwaps (actualOldTopPhiLeafSwapChain432 q)≤
        (actualOldTopPhiLeafConcat432 q++padding (actualOldTopPhiLeafCanonical432 q)).length^2:=
  Classical.choose_spec (actualOldTopPermPure432 _ _
    (padding_perm _ _ (actualOldTopPhiLeafSameLift432 q)))

/-- One true ordered edit ticket retaining both original
complete paths and original indexed edit, two algebraic
split terms. List order distinguishes repeated edits. -/
structure ActualOldTopRouteTicket432 where
  p:List Step
  q:List Step
  edit:Edit p q
  firstTerm:Bool

def actualOldTopChainTickets432{p q:List Step}:Chain p q→List ActualOldTopRouteTicket432
  | .nil _=>[]
  | @Chain.cons p q r e t=>
    ⟨p,q,e,false⟩::⟨p,q,e,true⟩::actualOldTopChainTickets432 t

theorem actualOldTopPureTicketCount432{p q:List Step}(t:Chain p q)
    (hp:actualOldTopOnlySwaps432 t):
    (actualOldTopChainTickets432 t).length=2*chainSwaps t:=by
  induction t with
  | nil=>simp [actualOldTopChainTickets432,chainSwaps]
  | cons e t ih=>
    cases e <;> simp_all [actualOldTopOnlySwaps432,actualOldTopChainTickets432,
      chainSwaps,editSwaps] <;> omega

theorem actualOldTopPureTicketLengths432{p q:List Step}(t:Chain p q)
    (hp:actualOldTopOnlySwaps432 t)(e:ActualOldTopRouteTicket432)
    (he:e∈actualOldTopChainTickets432 t):
    e.p.length=p.length ∧ e.q.length=p.length:=by
  induction t with
  | nil=>simp [actualOldTopChainTickets432] at he
  | @cons p q r e0 t ih=>
    cases e0 with
    | swap pre suff s tt=>
      have hlen:(pre++s::tt::suff).length=(pre++tt::s::suff).length:=by simp
      simp only [actualOldTopChainTickets432,List.mem_cons] at he
      rcases he with rfl|rfl|he
      · exact ⟨rfl,hlen.symm⟩
      · exact ⟨rfl,hlen.symm⟩
      · obtain ⟨h1,h2⟩:=ih hp _ he
        exact ⟨h1.trans hlen.symm,h2.trans hlen.symm⟩
    | cancel=>exact False.elim hp
    | insert=>exact False.elim hp

theorem actualOldTopPhiLeafTicketCount432(q:ActualOldTopPhiLeafKey432):
    (actualOldTopChainTickets432 (actualOldTopPhiLeafSwapChain432 q)).length≤
      2*(actualOldTopPhiLeafConcat432 q++padding (actualOldTopPhiLeafCanonical432 q)).length^2:=by
  rw [actualOldTopPureTicketCount432 _ (actualOldTopPhiLeafSwapChainPure432 q).1]
  exact Nat.mul_le_mul_left _ (actualOldTopPhiLeafSwapChainPure432 q).2

variable {n:ℕ}[NeZero n]

/-- Actual incoming physical face curvature matrix on native
raw U; use native actual chord/curvature convention. -/
def actualOldTopLeafCurvature432
    (U:Config n)(y:Site n)(J:HistTwo):Mat2:=
  let P:=actualOldCubePlaquetteGroup432 U y (orderedFaceAxis J 0) (orderedFaceAxis J 1)
  ∑ a:Fin 3,(curvature P a:ℂ)•colorBasis a

def actualOldTopAdMatrix432(R:SU2)(K:Mat2):Mat2:=
  fundamental R*K*star (fundamental R)

/-- Two exact terms for Ad(Gnew)K−Ad(Gold)K. Q=Gnew Gold⁻¹
is the actual single physical plaquette conjugated to the
row root on the selected swap instruction; not a new test.
B is the transported true leaf curvature from the OLD route.
Each term contains one Q−I (or Q*−I) and original K. -/
def actualOldTopRouteTicketMatrix432
    (U:Config n)(x:Site n)(K:Mat2)(ticket:ActualOldTopRouteTicket432):Mat2:=
  let old:=signedTransport U x ticket.p
  let new:=signedTransport U x ticket.q
  let Q:=fundamental (new*old⁻¹)
  let B:=actualOldTopAdMatrix432 old K
  if ticket.firstTerm then B*(star Q-1) else (Q-1)*B*star Q

/-- Actual leaf coefficient and one true signed edit-ticket
color contribution. All final native physical reads use
both current padded paths and the one actual leaf face. -/
def actualOldTopPhiLeafRouteCorrection432(row:ActualOrdinaryRowConstants)
    (U:Config n)(x:Site n)(J:HistTwo)(a:Fin 3)
    (q:ActualOldTopPhiLeafKey432)(ticket:ActualOldTopRouteTicket432):ℝ:=
  let y:=endSigned x (actualOldTopPhiLeafCanonical432 q)
  actualOldTopPhiLeafCoeff432 row J q*
    colorCoeff (actualOldTopRouteTicketMatrix432 U x (actualOldTopLeafCurvature432 U y q.J') ticket) a

def actualOldTopPhiLeafRouteCorrectionReads432(x:Site n)
    (q:ActualOldTopPhiLeafKey432)(ticket:ActualOldTopRouteTicket432):Finset (Link n):=
  let y:=endSigned x (actualOldTopPhiLeafCanonical432 q)
  let i:=orderedFaceAxis q.J' 0
  let j:=orderedFaceAxis q.J' 1
  (routeStoredLinks x ticket.p).toFinset∪(routeStoredLinks x ticket.q).toFinset∪
    {(y,i),(advance y i,j),(advance y j,i),(y,j)}

/-- Exact two matrix products for each genuine edit, on
the same actual transported leaf curvature. -/
theorem actualOldTopRouteTicketPair432(U:Config n)(x:Site n)(K:Mat2)
    {p q:List Step}(e:Edit p q):
    actualOldTopRouteTicketMatrix432 U x K ⟨p,q,e,false⟩+
      actualOldTopRouteTicketMatrix432 U x K ⟨p,q,e,true⟩=
    actualOldTopAdMatrix432 (signedTransport U x q) K-
      actualOldTopAdMatrix432 (signedTransport U x p) K:=by
  let old:=signedTransport U x p
  let new:=signedTransport U x q
  let Q:=fundamental (new*old⁻¹)
  have hn:fundamental new=Q*fundamental old:=by
    unfold Q
    rw [←fund_mul,mul_assoc,inv_mul_cancel,one_mul]
  change (Q-1)*actualOldTopAdMatrix432 old K*star Q+
    actualOldTopAdMatrix432 old K*(star Q-1)=
    actualOldTopAdMatrix432 new K-actualOldTopAdMatrix432 old K
  unfold actualOldTopAdMatrix432
  rw [hn,star_mul]
  noncomm_ring

/-- Signed sum of every original ordered edit pair is the
actual full transported-curvature difference; no positive
path estimate used as equality. -/
theorem actualOldTopChainTicketSum432(U:Config n)(x:Site n)(K:Mat2)
    {p q:List Step}(t:Chain p q):
    ((actualOldTopChainTickets432 t).map (actualOldTopRouteTicketMatrix432 U x K)).sum=
      actualOldTopAdMatrix432 (signedTransport U x q) K-
        actualOldTopAdMatrix432 (signedTransport U x p) K:=by
  induction t with
  | nil=>simp [actualOldTopChainTickets432]
  | @cons p q r e t ih=>
    simp only [actualOldTopChainTickets432,List.map_cons,List.sum_cons]
    rw [←add_assoc,actualOldTopRouteTicketPair432,ih]
    abel

/-- The actual padded permutation endpoints have exactly
the unpadded transports (original pad_transport). This
recovers canonical-minus-concatenated for THIS old leaf. -/
theorem actualOldTopPhiLeafRouteTicketSum432
    (U:Config n)(x:Site n)(K:Mat2)(q:ActualOldTopPhiLeafKey432):
    ((actualOldTopChainTickets432 (actualOldTopPhiLeafSwapChain432 q)).map
      (actualOldTopRouteTicketMatrix432 U x K)).sum=
    actualOldTopAdMatrix432 (signedTransport U x (actualOldTopPhiLeafCanonical432 q)) K-
      actualOldTopAdMatrix432 (signedTransport U x (actualOldTopPhiLeafConcat432 q)) K:=by
  rw [actualOldTopChainTicketSum432,pad_transport,pad_transport]

theorem actualOldTopRouteLeafCurvatureReadEq432
    (U V:Config n)(y:Site n)(J:HistTwo)
    (h:∀e∈({(y,orderedFaceAxis J 0),(advance y (orderedFaceAxis J 0),orderedFaceAxis J 1),
      (advance y (orderedFaceAxis J 1),orderedFaceAxis J 0),(y,orderedFaceAxis J 1)}:Finset (Link n)),
      U e=V e):
    actualOldTopLeafCurvature432 U y J=actualOldTopLeafCurvature432 V y J:=by
  have h0:=h (y,orderedFaceAxis J 0) (by simp)
  have h1:=h (advance y (orderedFaceAxis J 0),orderedFaceAxis J 1) (by simp)
  have h2:=h (advance y (orderedFaceAxis J 1),orderedFaceAxis J 0) (by simp)
  have h3:=h (y,orderedFaceAxis J 1) (by simp)
  simp [actualOldTopLeafCurvature432,actualOldCubePlaquetteGroup432,h0,h1,h2,h3]

/-- Every numeric correction ticket uses exactly the two
actual padded route supports plus the true leaf face, no
other raw completion. Original selector guards separate. -/
theorem actualOldTopPhiLeafRouteCorrectionReadEq432(row:ActualOrdinaryRowConstants)
    (U V:Config n)(x:Site n)(J:HistTwo)(a:Fin 3)(q:ActualOldTopPhiLeafKey432)
    (ticket:ActualOldTopRouteTicket432)
    (h:∀e∈actualOldTopPhiLeafRouteCorrectionReads432 x q ticket,U e=V e):
    actualOldTopPhiLeafRouteCorrection432 row U x J a q ticket=
      actualOldTopPhiLeafRouteCorrection432 row V x J a q ticket:=by
  let y:=endSigned x (actualOldTopPhiLeafCanonical432 q)
  have hp:=actualOldTopRawRouteReadEq432 U V x ticket.p
    (fun e he=>h e (by
      unfold actualOldTopPhiLeafRouteCorrectionReads432
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr he))))
  have hq:=actualOldTopRawRouteReadEq432 U V x ticket.q
    (fun e he=>h e (by
      unfold actualOldTopPhiLeafRouteCorrectionReads432
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr he))))
  have hk:=actualOldTopRouteLeafCurvatureReadEq432 U V y q.J'
    (fun e he=>h e (by unfold actualOldTopPhiLeafRouteCorrectionReads432
      exact Finset.mem_union_right _ he))
  change actualOldTopPhiLeafCoeff432 row J q*
    colorCoeff (actualOldTopRouteTicketMatrix432 U x (actualOldTopLeafCurvature432 U y q.J') ticket) a=
    actualOldTopPhiLeafCoeff432 row J q*
    colorCoeff (actualOldTopRouteTicketMatrix432 V x (actualOldTopLeafCurvature432 V y q.J') ticket) a
  rw [hk]
  simp only [actualOldTopRouteTicketMatrix432,hp,hq]

end Step17Source.Occupied.Marked
