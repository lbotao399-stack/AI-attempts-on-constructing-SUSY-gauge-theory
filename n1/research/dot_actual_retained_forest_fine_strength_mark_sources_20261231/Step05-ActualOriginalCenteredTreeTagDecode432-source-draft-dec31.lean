import Step05ActualOriginalCenteredForestLift432

/-! Deterministic decoder of the SAME retained original centered
rooted-tree tag, represented by its original parent edge and depth.
No new tag draw, no canonical axis path, no change of Haar law.
The producer must identify this table with the literal original
§118.3 selected tree record. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaParent851
  XuGap.ActualNativeFaceSelectorBall851
variable {n m:ℕ}[NeZero n][NeZero m]

/-- Actual predecessor edge of the original selected tree. The
negative step uses its true stored positive predecessor. -/
def actualCenteredStepInternal432(L:ℕ)(x:ActualFiniteSU2OverlapU01.Site n):Step→Prop
  | .inl j=>¬crosses L x j
  | .inr j=>¬crosses L (retreat x j) j

theorem actualCenteredStepReverseInternal432(L:ℕ)(x:ActualFiniteSU2OverlapU01.Site n)
    (s:Step)(h:actualCenteredStepInternal432 L x s):
    actualCenteredStepInternal432 L (stepEnd x s) (reverseStep s):=by
  cases s with
  | inl j=>simpa [actualCenteredStepInternal432,stepEnd,reverseStep,retreat_advance] using h
  | inr j=>simpa [actualCenteredStepInternal432,stepEnd,reverseStep] using h

theorem actualCenteredStepParentSame432(L:ℕ)(hn:n=L*m)
    (x:ActualFiniteSU2OverlapU01.Site n)(s:Step)(h:actualCenteredStepInternal432 L x s):
    nativeCenteredParent (m:=m) L (stepEnd x s)=nativeCenteredParent (m:=m) L x:=by
  cases s with
  | inl j=>
    funext i
    rw [show stepEnd x (.inl j)=advance x j from rfl,parentAdvance L hn]
    simp [actualCenteredStepInternal432] at h
    simp [h]
  | inr j=>
    funext i
    have hh:=parentAdvance (m:=m) L hn (retreat x j) j i
    rw [advance_retreat] at hh
    simp [actualCenteredStepInternal432] at h
    simpa [stepEnd,h] using hh.symm

/-- Actual original §118.3 retained rooted-tree encoding. Every
non-root site has its selected parent step, depth decreases by one,
and original tree stays in its centered cell. A retained parent
table may be Borel-tag dependent; this decoder is pointwise only. -/
structure ActualOriginalCenteredTreeTag432 (L:ℕ) where
  back:ActualFiniteSU2OverlapU01.Site n→Step
  depth:ActualFiniteSU2OverlapU01.Site n→ℕ
  depthCap:∀x,depth x≤4*L
  rootIff:∀x,depth x=0↔x=actualCenteredRoot432 (n:=n) L (nativeCenteredParent (m:=m) L x)
  backInternal:∀x,0<depth x→actualCenteredStepInternal432 L x (back x)
  depthBack:∀x,0<depth x→depth (stepEnd x (back x))+1=depth x

variable (L:ℕ)(T:ActualOriginalCenteredTreeTag432 (n:=n)(m:=m) L)

def actualOriginalTreeRouteByDepth432:
    ℕ→ActualFiniteSU2OverlapU01.Site n→List Step
  | 0,_=>[]
  | k+1,x=>actualOriginalTreeRouteByDepth432 k (stepEnd x (T.back x))++[reverseStep (T.back x)]

theorem actualCenteredRouteAppend432(L:ℕ)(x:ActualFiniteSU2OverlapU01.Site n)
    (p q:List Step)(hp:actualCenteredRouteInternal432 L x p)
    (hq:actualCenteredRouteInternal432 L (endSigned x p) q):
    actualCenteredRouteInternal432 L x (p++q):=by
  induction p generalizing x with
  | nil=>exact hq
  | cons s p ih=>
    cases s <;> exact ⟨hp.1,ih _ hp.2 hq⟩

/-- Actual original parent-step decoder follows unique root-to-site
route, by decreasing true original depth, without drawing new path. -/
theorem actualOriginalTreeRouteDecode432(hn:n=L*m)
    (k:ℕ)(x:ActualFiniteSU2OverlapU01.Site n)(hk:T.depth x=k):
    let r:=actualCenteredRoot432 (n:=n) L (nativeCenteredParent (m:=m) L x)
    let p:=actualOriginalTreeRouteByDepth432 L T k x
    endSigned r p=x∧actualCenteredRouteInternal432 L r p∧p.length=k:=by
  induction k generalizing x with
  | zero=>
    have hroot: x=actualCenteredRoot432 (n:=n) L (nativeCenteredParent (m:=m) L x):=
      (T.rootIff x).mp hk
    simp [actualOriginalTreeRouteByDepth432,endSigned,actualCenteredRouteInternal432,hroot.symm]
  | succ k ih=>
    have hpos:0<T.depth x:=by omega
    let s:=T.back x
    let y:=stepEnd x s
    have hy:T.depth y=k:=by have hh:=T.depthBack x hpos;omega
    have hi:=T.backInternal x hpos
    have hp:=actualCenteredStepParentSame432 L hn x s hi
    obtain ⟨hyEnd,hyInside,hyLen⟩:=ih y hy
    change endSigned (actualCenteredRoot432 (n:=n) L (nativeCenteredParent (m:=m) L x))
      (actualOriginalTreeRouteByDepth432 L T (k+1) x)=x∧_∧_
    simp only [actualOriginalTreeRouteByDepth432]
    have hRoot:actualCenteredRoot432 (n:=n) L (nativeCenteredParent (m:=m) L y)=
      actualCenteredRoot432 L (nativeCenteredParent (m:=m) L x):=by rw [hp]
    rw [hRoot] at hyEnd hyInside
    refine ⟨?_,?_,?_⟩
    · rw [endSigned_append,hyEnd]
      exact cancel_end x s
    · apply actualCenteredRouteAppend432 L _ _ _ hyInside
      rw [hyEnd]
      cases hs:s <;> exact ⟨actualCenteredStepReverseInternal432 L x s hi,trivial⟩
    · simp [hyLen]

/-- Exactly the actual original tag's rooted paths. No independent
random choices introduced by the decoder. -/
def actualOriginalTreeForest432(hn:n=L*m):ActualAuxiliaryForestPaths n where
  root x:=actualCenteredRoot432 (n:=n) L (nativeCenteredParent (m:=m) L x)
  route x:=actualOriginalTreeRouteByDepth432 L T (T.depth x) x
  endpoint x:=(actualOriginalTreeRouteDecode432 L T hn (T.depth x) x rfl).1
  rootPath x hx:=by
    have hh:(T.depth x)=0:=(T.rootIff x).mpr hx.symm
    rw [hh]
    rfl
  bound:=4*L
  length_bound x:=by
    rw [(actualOriginalTreeRouteDecode432 L T hn (T.depth x) x rfl).2.2]
    exact T.depthCap x

theorem actualOriginalTreeForestReceipt432(hn:n=L*m):
    ActualOriginalCenteredForestReceipt432 (m:=m) L (actualOriginalTreeForest432 L T hn) where
  centered _:=rfl
  internal x:=(actualOriginalTreeRouteDecode432 L T hn (T.depth x) x rfl).2.1
  depth:=le_rfl

end Step17Source.Occupied.Marked
