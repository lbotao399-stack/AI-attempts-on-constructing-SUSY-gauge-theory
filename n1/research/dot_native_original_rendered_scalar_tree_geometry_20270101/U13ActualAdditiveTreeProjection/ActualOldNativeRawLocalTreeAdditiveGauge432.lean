import ActualOldNativeRawLocalTreePrefixEndpoint432
/-! Additive version of the exact original signed tree transport.
For any abelian group of edge increments, the rooted additive gauge
is a true projection to the literal tree-zero slice. Distinct orders
share the same actual coarse roots. No claim about a physical Hessian
or determinant until a later actual quadratic-form comparison. -/
noncomputable section
set_option maxHeartbeats 2500000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeGroupedPathPrice851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {G:Type*}[AddCommGroup G]

def actualOldRawSignedAddStep432(A:Link N.val→G)(x:Site N.val):Step→G
  | .inl j=>A (x,j)
  | .inr j=>-A (retreat x j,j)

def actualOldRawSignedAddSum432(A:Link N.val→G)(x:Site N.val):List Step→G
  | []=>0
  | s::p=>actualOldRawSignedAddStep432 A x s+actualOldRawSignedAddSum432 A (stepEnd x s) p

theorem actualOldRawSignedAddAppend432(A:Link N.val→G)(x:Site N.val)(p q:List Step):
    actualOldRawSignedAddSum432 A x (p++q)=
      actualOldRawSignedAddSum432 A x p+actualOldRawSignedAddSum432 A (endSigned x p) q:=by
  induction p generalizing x with
  | nil=>simp [actualOldRawSignedAddSum432,endSigned]
  | cons s p ih=>simp only [List.cons_append,actualOldRawSignedAddSum432,endSigned];rw [ih,add_assoc]

theorem actualOldRawSignedAddReads432(A B:Link N.val→G)(x:Site N.val)(p:List Step)
    (h:∀e∈actualRouteReads x p,A e=B e):
    actualOldRawSignedAddSum432 A x p=actualOldRawSignedAddSum432 B x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualRouteReads,List.mem_cons] at h
    have hs:=h (stepStoredLink x s) (Or.inl rfl)
    have hstep:actualOldRawSignedAddStep432 A x s=actualOldRawSignedAddStep432 B x s:=by
      cases s with
      | inl j=>exact hs
      | inr j=>exact congrArg Neg.neg hs
    simp only [actualOldRawSignedAddSum432,hstep]
    rw [ih _ (fun e he=>h e (Or.inr he))]

theorem actualOldRawSignedAddZero432(x:Site N.val)(p:List Step):
    actualOldRawSignedAddSum432 (fun _:Link N.val=>(0:G)) x p=0:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>cases s <;> simp [actualOldRawSignedAddSum432,actualOldRawSignedAddStep432,ih]

theorem actualOldRawSignedAddSub432(A B:Link N.val→G)(x:Site N.val)(p:List Step):
    actualOldRawSignedAddSum432 (fun e=>A e-B e) x p=
      actualOldRawSignedAddSum432 A x p-actualOldRawSignedAddSum432 B x p:=by
  induction p generalizing x with
  | nil=>simp [actualOldRawSignedAddSum432]
  | cons s p ih=>
    cases s <;> simp only [actualOldRawSignedAddSum432,actualOldRawSignedAddStep432,ih] <;> abel

def actualOldRawAddGradient432(F:Site N.val→G)(e:Link N.val):G:=
  F (advance e.1 e.2)-F e.1

theorem actualOldRawSignedAddGradient432(F:Site N.val→G)(x:Site N.val)(p:List Step):
    actualOldRawSignedAddSum432 (actualOldRawAddGradient432 F) x p=F (endSigned x p)-F x:=by
  induction p generalizing x with
  | nil=>simp [actualOldRawSignedAddSum432,endSigned]
  | cons s p ih=>
    simp only [actualOldRawSignedAddSum432,endSigned,ih]
    cases s <;> simp [actualOldRawSignedAddStep432,actualOldRawAddGradient432,stepEnd,advance_retreat] <;> abel

variable (step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
variable (tag:Site M.val→FrameOrder)
local notation "C" => actualOldNativeCenteredRoot432 step.L step.hL hn
local notation "R" => actualOldNativeRawLocalTreeRoute432 step.L tag
local notation "Mask" => actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag

def actualOldRawLocalTreeAddPotential432(A:Link N.val→G)(x:Site N.val):G:=
  actualOldRawSignedAddSum432 A (C x) (R x)

def actualOldRawLocalTreeAddGauge432(A:Link N.val→G)(e:Link N.val):G:=
  A e-actualOldRawAddGradient432 (actualOldRawLocalTreeAddPotential432 step hn tag A) e

theorem actualOldRawLocalTreeAddPotentialPrefix432(A:Link N.val→G)(x:Site N.val)(p q:List Step)
    (h:R x=p++q):
    actualOldRawLocalTreeAddPotential432 step hn tag A (endSigned (C x) p)=
      actualOldRawSignedAddSum432 A (C x) p:=by
  unfold actualOldRawLocalTreeAddPotential432
  rw [actualOldRawLocalPrefixRoot432 step hn tag x p q h,
    actualOldRawLocalPrefixCanonicalRoute432 step hn tag x p q h]

theorem actualOldRawLocalTreeAddPotentialRootZero432(A:Link N.val→G)(x:Site N.val):
    actualOldRawLocalTreeAddPotential432 step hn tag A (C x)=0:=by
  have h:=actualOldRawLocalTreeAddPotentialPrefix432 step hn tag A x [] (R x) rfl
  simpa [endSigned,actualOldRawSignedAddSum432] using h

theorem actualOldRawLocalTreeAddGaugeMaskZero432(A:Link N.val→G)(e:Link N.val)(he:Mask e=true):
    actualOldRawLocalTreeAddGauge432 step hn tag A e=0:=by
  classical
  have hm:∃x:Site N.val,e∈actualRouteReads (C x) (R x):=by
    simpa [actualOldNativeRawLocalTreeMask432] using he
  obtain ⟨x,hx⟩:=hm
  let r:=C x
  obtain ⟨p,s,q,hshape,hread⟩:=actualOldRawLocalStoredRouteReadSplit432 r _ e hx
  have hshape':R x=(p++[s])++q:=by simpa [List.append_assoc] using hshape
  have hp:=actualOldRawLocalTreeAddPotentialPrefix432 step hn tag A x p (s::q) hshape
  have hp':=actualOldRawLocalTreeAddPotentialPrefix432 step hn tag A x (p++[s]) q hshape'
  change actualOldRawLocalTreeAddPotential432 step hn tag A (endSigned r p)=actualOldRawSignedAddSum432 A r p at hp
  change actualOldRawLocalTreeAddPotential432 step hn tag A (endSigned r (p++[s]))=actualOldRawSignedAddSum432 A r (p++[s]) at hp'
  rw [actualOldRawSignedAddAppend432,endSigned_append] at hp'
  simp only [endSigned,actualOldRawSignedAddSum432,add_zero] at hp'
  unfold actualOldRawLocalTreeAddGauge432 actualOldRawAddGradient432
  subst e
  cases s with
  | inl j=>
    simp only [stepStoredLink,actualOldRawSignedAddStep432,stepEnd] at hp' ⊢
    rw [hp,hp']
    abel
  | inr j=>
    simp only [stepStoredLink,actualOldRawSignedAddStep432,stepEnd,advance_retreat] at hp' ⊢
    rw [hp,hp']
    abel

theorem actualOldRawLocalTreeAddGaugeFixed432(A:Link N.val→G)(h:∀e,Mask e=true→A e=0):
    actualOldRawLocalTreeAddGauge432 step hn tag A=A:=by
  have h0(x:Site N.val):actualOldRawLocalTreeAddPotential432 step hn tag A x=0:=by
    unfold actualOldRawLocalTreeAddPotential432
    rw [actualOldRawSignedAddReads432 A (fun _=>0) _ _ (fun e he=>h e (by
      classical
      simp only [actualOldNativeRawLocalTreeMask432,decide_eq_true_eq]
      exact ⟨x,he⟩)),actualOldRawSignedAddZero432]
  funext e
  simp [actualOldRawLocalTreeAddGauge432,actualOldRawAddGradient432,h0]

theorem actualOldRawLocalTreeAddGaugeRootZeroGradient432(A:Link N.val→G)(F:Site N.val→G)
    (h:∀x:Site N.val,F (C x)=0):
    actualOldRawLocalTreeAddGauge432 step hn tag (fun e=>A e-actualOldRawAddGradient432 F e)=
      actualOldRawLocalTreeAddGauge432 step hn tag A:=by
  have hp(x:Site N.val):
      actualOldRawLocalTreeAddPotential432 step hn tag (fun e=>A e-actualOldRawAddGradient432 F e) x=
      actualOldRawLocalTreeAddPotential432 step hn tag A x-F x:=by
    unfold actualOldRawLocalTreeAddPotential432
    rw [actualOldRawSignedAddSub432,actualOldRawSignedAddGradient432,
      actualOldNativeRawLocalTreeRouteEnd432,h x,sub_zero]
  funext e
  let B:Link N.val→G:=fun e=>A e-actualOldRawAddGradient432 F e
  change B e-(actualOldRawLocalTreeAddPotential432 step hn tag B (advance e.1 e.2)-
      actualOldRawLocalTreeAddPotential432 step hn tag B e.1)=
    A e-(actualOldRawLocalTreeAddPotential432 step hn tag A (advance e.1 e.2)-
      actualOldRawLocalTreeAddPotential432 step hn tag A e.1)
  have h1:actualOldRawLocalTreeAddPotential432 step hn tag B (advance e.1 e.2)=
    actualOldRawLocalTreeAddPotential432 step hn tag A (advance e.1 e.2)-F (advance e.1 e.2):=hp _
  have h2:actualOldRawLocalTreeAddPotential432 step hn tag B e.1=
    actualOldRawLocalTreeAddPotential432 step hn tag A e.1-F e.1:=hp _
  rw [h1,h2]
  unfold B actualOldRawAddGradient432
  abel

theorem actualOldRawLocalTreeAddGaugeAbsorb432(tag₂:Site M.val→FrameOrder)(A:Link N.val→G):
    actualOldRawLocalTreeAddGauge432 step hn tag (actualOldRawLocalTreeAddGauge432 step hn tag₂ A)=
      actualOldRawLocalTreeAddGauge432 step hn tag A:=
  actualOldRawLocalTreeAddGaugeRootZeroGradient432 step hn tag A
    (actualOldRawLocalTreeAddPotential432 step hn tag₂ A)
    (actualOldRawLocalTreeAddPotentialRootZero432 step hn tag₂ A)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeAddGaugeMaskZero432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeAddGaugeFixed432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeAddGaugeAbsorb432
