import XuGap.OriginalShortTagPathSlice851
namespace XuGap.NativeSchwartz
noncomputable section
/-- Actual forest paths in each complete cell rooted at the SAME
physical root sites. Every bond is oriented along its literal path. -/
structure OriginalShortTagForest851 (Site Root Bond:Type)
    (rt:Site→Root)(root:Root→Site)(src dst:Bond→Site) where
  edge:Site→Site→Prop
  bond:Site→Site→Bond
  path:Site→List Bond
  reach:∀ x,Relation.ReflTransGen edge x (root (rt x))
  rootPath:∀ r,path (root r)=[]
  next:∀ x y,edge x y→path x=bond x y::path y
  orient:∀ x y,edge x y→src (bond x y)=x∧dst (bond x y)=y
variable {S R B:Type}{rt:S→R}{root:R→S}{src dst:B→S}
def originalShortTagGradient851 (φ:S→ℝ)(b:B):ℝ:=φ (dst b)-φ (src b)
def OriginalShortTagForest851.slice (T:OriginalShortTagForest851 S R B rt root src dst)(u:B→ℝ):Prop:=
  ∀ x y,T.edge x y→u (T.bond x y)=0
def OriginalShortTagForest851.move (T:OriginalShortTagForest851 S R B rt root src dst)(u:B→ℝ):B→ℝ:=
  fun b=>u b+originalShortTagGradient851 (src:=src) (dst:=dst) (originalShortTagPath851 T.path u) b
theorem originalShortTagForestMoveSlice851
    (T:OriginalShortTagForest851 S R B rt root src dst)(u:B→ℝ):T.slice (T.move u):=by
  intro x y h
  have hh:=originalShortTagPathEdge851 T.path u x y (T.bond x y) (T.next x y h)
  unfold OriginalShortTagForest851.move originalShortTagGradient851
  rw [(T.orient x y h).1,(T.orient x y h).2]
  linarith
/-- Moving from one actual complete forest slice to the other and
back is literally the identity, by unique zero-root gradient.
No assumption that their marginal window restrictions agree. -/
theorem originalShortTagForestInverse851
    (T U:OriginalShortTagForest851 S R B rt root src dst)(u:B→ℝ)(hu:T.slice u):
    T.move (U.move u)=u:=by
  let φ:=originalShortTagPath851 U.path u
  let ψ:=originalShortTagPath851 T.path (U.move u)
  have hh:∀ x y,T.edge x y→(φ x+ψ x)=(φ y+ψ y):=by
    intro x y h
    have h0:=hu x y h
    have h1:=originalShortTagForestMoveSlice851 T (U.move u) x y h
    unfold OriginalShortTagForest851.move at h1
    unfold originalShortTagGradient851 at h1
    rw [(T.orient x y h).1,(T.orient x y h).2] at h1
    change u (T.bond x y)+ (φ y-φ x)+(ψ y-ψ x)=0 at h1
    linarith
  have hr:∀ r,φ (root r)+ψ (root r)=0:=by
    intro r
    dsimp [φ,ψ]
    rw [originalShortTagPathRoot851 _ _ _ (U.rootPath r),originalShortTagPathRoot851 _ _ _ (T.rootPath r)]
    simp
  have hz:=originalShortTagRootUnique851 T.edge rt root T.reach (fun s=>φ s+ψ s) hh hr
  funext b
  change u b+(φ (dst b)-φ (src b))+(ψ (dst b)-ψ (src b))=u b
  have hdst:φ (dst b)+ψ (dst b)=0:=hz (dst b)
  have hsrc:φ (src b)+ψ (src b)=0:=hz (src b)
  linarith
/-- Actual complete forest slice bijection with exact inverse. -/
def originalShortTagForestEquiv851
    (T U:OriginalShortTagForest851 S R B rt root src dst):
    {u:B→ℝ//T.slice u}≃{u:B→ℝ//U.slice u} where
  toFun u:=⟨U.move u.1,originalShortTagForestMoveSlice851 U u.1⟩
  invFun u:=⟨T.move u.1,originalShortTagForestMoveSlice851 T u.1⟩
  left_inv u:=Subtype.ext (originalShortTagForestInverse851 T U u.1 u.2)
  right_inv u:=Subtype.ext (originalShortTagForestInverse851 U T u.1 u.2)
#print axioms originalShortTagForestMoveSlice851
#print axioms originalShortTagForestInverse851
#print axioms originalShortTagForestEquiv851
end
end XuGap.NativeSchwartz
