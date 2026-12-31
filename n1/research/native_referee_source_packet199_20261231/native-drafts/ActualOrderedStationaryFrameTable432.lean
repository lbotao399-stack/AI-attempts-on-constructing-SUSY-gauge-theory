import ActualPhysicalStationaryFrameSupport432
import OriginalActualNativeCanonicalLiftPath851
import OriginalActualNativePermPath948

/-! Literal primary §7.1 24 coordinate-order pair paths and all
24 preliminary axial test paths. Analytic protected frame chooses
one actual preliminary order sigma, while guard reads retain ALL
candidate orders without differentiating the discrete choice.
Actual lifted coordinates, not shortest torus paths. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators

abbrev FrameOrder:=Equiv.Perm (Fin 4)

def actualOrderedLiftRoute (σ:FrameOrder)(z:LiftVector):List Step:=
  axisRoute (σ 0) (z (σ 0))++axisRoute (σ 1) (z (σ 1))++
  axisRoute (σ 2) (z (σ 2))++axisRoute (σ 3) (z (σ 3))

theorem actualOrderedLiftNet (σ:FrameOrder)(z:LiftVector)(j:Fin 4):
    signedNet (actualOrderedLiftRoute σ z) j=z j:=by
  calc
    _=∑k:Fin 4,if σ k=j then z (σ k) else 0:=by
      simp [actualOrderedLiftRoute,signedNet_append,axisRoute_net,Fin.sum_univ_four,add_assoc]
    _=∑k:Fin 4,if k=j then z k else 0:=σ.sum_comp (fun k:Fin 4=>if k=j then z k else 0)
    _=_:=by simp

theorem actualOrderedLiftSame (σ:FrameOrder)(z:LiftVector):
    SameLift (actualOrderedLiftRoute σ z) (canonicalRoute z):=by
  intro j
  have h:(signedNet (actualOrderedLiftRoute σ z) j)=signedNet (canonicalRoute z) j:=by
    rw [actualOrderedLiftNet,canonicalRoute_net]
  unfold signedNet at h
  omega

theorem reverseGaugeRouteAppend (p q:List Step):
    reverseGaugeRoute (p++q)=reverseGaugeRoute q++reverseGaugeRoute p:=by
  induction p with
  | nil=>simp [reverseGaugeRoute]
  | cons s p ih=>simp [reverseGaugeRoute,ih,List.append_assoc]

theorem reverseGaugeRouteReplicate (k:ℕ)(s:Step):
    reverseGaugeRoute (List.replicate k s)=List.replicate k (reverseStep s):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [List.replicate_succ,reverseGaugeRoute,ih,List.replicate_succ']

theorem actualReverseAxisRoute (j:Fin 4)(z:ℤ):
    reverseGaugeRoute (axisRoute j z)=axisRoute j (-z):=by
  unfold axisRoute
  rw [reverseGaugeRouteReplicate]
  by_cases hz:z=0
  · subst z; simp
  · by_cases hn:z<0
    · have hp:¬ -z<0:=by omega
      simp [hn,hp,reverseStep,Int.natAbs_neg]
    · have hp:-z<0:=by omega
      simp [hn,hp,reverseStep,Int.natAbs_neg]

def reverseOrder4:FrameOrder:=
  (Equiv.swap (0:Fin 4) 3).trans (Equiv.swap (1:Fin 4) 2)
@[simp] theorem reverseOrder4_0:reverseOrder4 0=3:=by decide
@[simp] theorem reverseOrder4_1:reverseOrder4 1=2:=by decide
@[simp] theorem reverseOrder4_2:reverseOrder4 2=1:=by decide
@[simp] theorem reverseOrder4_3:reverseOrder4 3=0:=by decide

def actualReverseOrder (σ:FrameOrder):FrameOrder:=reverseOrder4.trans σ

theorem actualOrderedRouteReverse (σ:FrameOrder)(z:LiftVector):
    reverseGaugeRoute (actualOrderedLiftRoute σ z)=
      actualOrderedLiftRoute (actualReverseOrder σ) (-z):=by
  simp [actualOrderedLiftRoute,actualReverseOrder,reverseGaugeRouteAppend,
    actualReverseAxisRoute,List.append_assoc]

theorem actualOrderedRouteSelf (σ:FrameOrder):actualOrderedLiftRoute σ 0=[]:=by
  simp [actualOrderedLiftRoute,axisRoute]

variable {n:ℕ}[NeZero n]

theorem actualEditEnd (x:Site n){p q:List Step}(e:Edit p q):
    endSigned x p=endSigned x q:=by
  cases e with
  | swap a b s t=>
    rw [endSigned_append,endSigned_append]
    simp only [endSigned,signed_step_comm]
  | cancel a b s=>
    rw [endSigned_append,endSigned_append]
    simp only [endSigned,cancel_end]
  | insert a b s=>
    rw [endSigned_append,endSigned_append]
    simp only [endSigned,cancel_end]

theorem actualChainEnd (x:Site n){p q:List Step}(t:Chain p q):
    endSigned x p=endSigned x q:=by
  induction t with
  | nil=>rfl
  | cons e t ih=>exact (actualEditEnd x e).trans ih

theorem actualPaddingEnd (x:Site n)(p:List Step):endSigned x (padding p)=x:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    cases s with
    | inl j=>
      simp only [padding,endSigned]
      rw [cancel_end]
      exact ih x
    | inr j=>exact ih x

theorem actualSameLiftEnd (x:Site n)(p q:List Step)(h:SameLift p q):
    endSigned x p=endSigned x q:=by
  obtain ⟨t,_⟩:=perm_chain_count _ _ (padding_perm p q h)
  have he:=actualChainEnd x t
  rw [endSigned_append,endSigned_append,actualPaddingEnd,actualPaddingEnd] at he
  exact he

theorem actualOrderedRouteEndpoint (x:Site n)(σ:FrameOrder)(z:LiftVector):
    endSigned x (actualOrderedLiftRoute σ z)=endSigned x (canonicalRoute z):=
  actualSameLiftEnd x _ _ (actualOrderedLiftSame σ z)

theorem actualOrderedRelativeEndpoint (x:Site n)(σ:FrameOrder)(a b:LiftVector):
    endSigned (endSigned x (canonicalRoute a)) (actualOrderedLiftRoute σ (b-a))=
      endSigned x (canonicalRoute b):=by
  rw [actualOrderedRouteEndpoint,←endSigned_append]
  have h: a+(b-a)=b:=by abel
  apply actualSameLiftEnd
  have ht:=actualCanonicalProductSameLift a (b-a)
  rw [show (fun i=>a i+(b-a) i)=b from h] at ht
  exact ht

/-- Actual finite patch lift and chosen actual preliminary sigma;
physical coordinates generated by lifted site root chart. If the
actual field chooses a different sigma, only that analytic
preliminary changes; the all-order test bank below stays full. -/
variable {I:Type}[Fintype I]
def actualOrderedFrameTable (root:Site n)(lift:I→LiftVector)(σ:FrameOrder):
    ActualFramePairRoutes n I FrameOrder where
  root:=root
  site x:=endSigned root (canonicalRoute (lift x))
  preliminary x:=actualOrderedLiftRoute σ (lift x)
  pair x u o:=actualOrderedLiftRoute o (lift u-lift x)
  weight _:=1/24

def actualAllOrderPreliminaryReads (root:Site n)(lift:I→LiftVector):Finset (Link n):=
  Finset.univ.biUnion (fun x:I=>Finset.univ.biUnion
    (fun σ:FrameOrder=>(actualRouteReads root (actualOrderedLiftRoute σ (lift x))).toFinset))

def actualAllOrderPairReads (root:Site n)(lift:I→LiftVector):Finset (Link n):=
  Finset.univ.biUnion (fun x:I=>Finset.univ.biUnion (fun u:I=>Finset.univ.biUnion
    (fun π:FrameOrder=>(actualRouteReads (endSigned root (canonicalRoute (lift x)))
       (actualOrderedLiftRoute π (lift u-lift x))).toFinset)))

/-- Selection/test support contains all preliminary σ and pair π
reads, even if the protected numerical Y uses only chosen sigma.
Connector/root read support is supplied from the actual separate
bond selection, not inferred from this frame table. -/
def actualFrameAllOrderTestReads (root:Site n)(lift:I→LiftVector):Finset (Link n):=
  actualAllOrderPreliminaryReads root lift∪actualAllOrderPairReads root lift

/-- Actual original all-σ,π strict pair branch guard. These are
the fixed candidate tests, not Taylor coefficients of the chosen
minimizing numerical frame. -/
def actualAllOrderFrameGuard (U:Config n)(root:Site n)(lift:I→LiftVector)(δ:ℝ):Prop:=
  ∀σ π:FrameOrder,∀x u:I,
    XuGap.ActualNativeCurvatureChord851.chord
      (signedTransport U root (actualOrderedLiftRoute σ (lift x))*
       signedTransport U (endSigned root (canonicalRoute (lift x)))
          (actualOrderedLiftRoute π (lift u-lift x))*
       (signedTransport U root (actualOrderedLiftRoute σ (lift u)))⁻¹)<δ

theorem actualAllOrderPreliminaryLinkMem (root:Site n)(lift:I→LiftVector)
    (x:I)(σ:FrameOrder)(l:Link n)(hl:l∈actualRouteReads root (actualOrderedLiftRoute σ (lift x))):
    l∈actualFrameAllOrderTestReads root lift:=by
  classical
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨σ,Finset.mem_univ _,List.mem_toFinset.mpr hl⟩⟩)

theorem actualAllOrderPairLinkMem (root:Site n)(lift:I→LiftVector)
    (x u:I)(π:FrameOrder)(l:Link n)
    (hl:l∈actualRouteReads (endSigned root (canonicalRoute (lift x)))
        (actualOrderedLiftRoute π (lift u-lift x))):
    l∈actualFrameAllOrderTestReads root lift:=by
  classical
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨π,Finset.mem_univ _,List.mem_toFinset.mpr hl⟩⟩⟩)

theorem actualAllOrderFrameGuardLocal (U V:Config n)(root:Site n)(lift:I→LiftVector)(δ:ℝ)
    (h:∀l∈actualFrameAllOrderTestReads root lift,U l=V l):
    actualAllOrderFrameGuard U root lift δ↔actualAllOrderFrameGuard V root lift δ:=by
  have he0:∀σ x,signedTransport U root (actualOrderedLiftRoute σ (lift x))=
      signedTransport V root (actualOrderedLiftRoute σ (lift x)):=by
    intro σ x
    exact actualTransportReads U V root _ (fun l hl=>
      h l (actualAllOrderPreliminaryLinkMem root lift x σ l hl))
  have he1:∀π x u,signedTransport U (endSigned root (canonicalRoute (lift x)))
        (actualOrderedLiftRoute π (lift u-lift x))=
      signedTransport V (endSigned root (canonicalRoute (lift x)))
        (actualOrderedLiftRoute π (lift u-lift x)):=by
    intro π x u
    exact actualTransportReads U V _ _ (fun l hl=>
      h l (actualAllOrderPairLinkMem root lift x u π l hl))
  unfold actualAllOrderFrameGuard
  simp only [he0,he1]

theorem actualReverseStoredLink (x:Site n)(s:Step):
    stepStoredLink (stepEnd x s) (reverseStep s)=stepStoredLink x s:=by
  cases s <;> simp [stepStoredLink,stepEnd,reverseStep,retreat_advance]

theorem actualReverseRouteReadList (x:Site n)(p:List Step):
    actualRouteReads (endSigned x p) (reverseGaugeRoute p)=(actualRouteReads x p).reverse:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [endSigned,reverseGaugeRoute,routeReads_append,actualGaugeReverseEnd,
      actualRouteReads,List.reverse_cons]
    rw [ih,actualReverseStoredLink]

variable [Nonempty I][DecidableEq I]

def actualOrderedFrameRouteCertificate (root:Site n)(lift:I→LiftVector)(σ:FrameOrder):
    ActualFrameRouteCertificate (actualOrderedFrameTable root lift σ) where
  preliminaryEnds x:=actualOrderedRouteEndpoint root σ (lift x)
  pairEnds x u o:=actualOrderedRelativeEndpoint root o (lift x) (lift u)
  reversePair:=
    { toFun:=actualReverseOrder
      invFun:=actualReverseOrder
      left_inv:=by
        intro p; ext i; fin_cases i <;> simp [actualReverseOrder]
      right_inv:=by
        intro p; ext i; fin_cases i <;> simp [actualReverseOrder] }
  reversePaths x u o:=by
    change actualOrderedLiftRoute (actualReverseOrder o) (lift x-lift u)=
      reverseGaugeRoute (actualOrderedLiftRoute o (lift u-lift x))
    rw [actualOrderedRouteReverse]
    congr 1
    abel
  selfPaths x o:=by
    change actualOrderedLiftRoute o (lift x-lift x)=[]
    rw [sub_self,actualOrderedRouteSelf]
  weightReverse _:=rfl
  weightNonneg _:=by norm_num [actualOrderedFrameTable]
  weightNormalized:=by norm_num [actualOrderedFrameTable,Fintype.card_perm]

/-- Chosen analytic frame's complete numerical reads are contained
in the all-order guard read bank (same physical reverse links).
Connector reads for Q_b remain the separately registered actual
bond test/read source. -/
theorem actualSelectedFrameReadsInAllOrderGuard (root:Site n)(lift:I→LiftVector)(σ:FrameOrder):
    actualFrameFullReadLinks (actualOrderedFrameTable root lift σ)⊆
      actualFrameAllOrderTestReads root lift:=by
  classical
  intro l hl
  obtain ⟨x,_,hl⟩:=Finset.mem_biUnion.mp hl
  obtain ⟨u,_,hl⟩:=Finset.mem_biUnion.mp hl
  obtain ⟨o,_,hl⟩:=Finset.mem_biUnion.mp hl
  simp only [actualFramePairReadLinks,actualOrderedFrameTable,Finset.mem_union,List.mem_toFinset] at hl
  rcases hl with (hp|hq)|hr
  · exact actualAllOrderPreliminaryLinkMem root lift x σ l hp
  · exact actualAllOrderPairLinkMem root lift x u o l hq
  · rw [actualReverseRouteReadList,List.mem_reverse] at hr
    exact actualAllOrderPreliminaryLinkMem root lift u σ l hr

#print axioms actualOrderedLiftSame
#print axioms actualOrderedRouteReverse
#print axioms actualOrderedRouteEndpoint
#print axioms actualOrderedRelativeEndpoint
#print axioms actualOrderedFrameRouteCertificate
#print axioms actualAllOrderFrameGuardLocal
#print axioms actualReverseRouteReadList
#print axioms actualSelectedFrameReadsInAllOrderGuard
end Step17Source.Occupied.HardTwo
