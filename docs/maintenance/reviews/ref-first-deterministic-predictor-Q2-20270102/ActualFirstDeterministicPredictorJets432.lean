import ActualProtectedRecordGeometryCore432
import OriginalActualNativeSignedRootedPredictor851

/-! Explicit actual flat physical complete-pair frame and normalized
connector jets.  The source note proves their equality to the
original complete minimizing analytic branch.  This is a direct
candidate evaluator for the fixed reference table, not an assertion
of equality to an opaque imported actualOrdinaryPredictorK2 or of
native elaboration. -/
noncomputable section
namespace Step17Source.Occupied.Marked.DeterministicPredictorJets
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators

abbrev Lie3 := Fin 3 → ℝ
abbrev ColorCochain (n:ℕ) := Fin 3 → Cochain n

/-- iPauli bracket: [iσ_i,iσ_j]=−2 ε_ijk iσ_k. -/
def colorBracket (a b:Lie3):Lie3 :=
  ![-2*(a 1*b 2-a 2*b 1),-2*(a 2*b 0-a 0*b 2),-2*(a 0*b 1-a 1*b 0)]

variable {n:ℕ}[NeZero n]

def pathOne (A:ColorCochain n)(x:Site n)(p:List Step):Lie3 :=
  fun c=>sumSigned (A c) x p

def stepColor (A:ColorCochain n)(x:Site n)(s:Step):Lie3 :=
  fun c=>stepVal (A c) x s

/-- Actual ordered path logarithm degree two, including any supplied
physical degree-two stored link coefficient (zero for intrinsic
soft Q2). The negative step uses the native actual predecessor. -/
def pathTwo (A B:ColorCochain n)(x:Site n):List Step→Lie3
  | []=>0
  | s::p=>stepColor B x s+pathTwo A B (stepEnd x s) p+
      (1/2:ℝ) • colorBracket (stepColor A x s) (pathOne A (stepEnd x s) p)

variable {I O:Type}[Fintype I][Fintype O]

/-- Physical absolute mean-zero frame coefficient; preliminary
correction z is not necessarily this vector. -/
def frameOne (W:ActualFramePairRoutes n I O)(A:ColorCochain n)(x:I):Lie3 :=
  fun c=>frameResponse W.site W.pair W.weight (A c) x

def frameTwo (W:ActualFramePairRoutes n I O)(A B:ColorCochain n)(x:I):Lie3 :=
  fun c=>-(∑ y:I,∑ o:O,W.weight o*
      (pathTwo A B (W.site x) (W.pair x y o) c-
        (1/2:ℝ)*colorBracket (pathOne A (W.site x) (W.pair x y o))
          (frameOne W A y) c))/(Fintype.card I:ℝ)

def rootedOne (W:ActualFramePairRoutes n I O)(A:ColorCochain n)(r x:I):Lie3 :=
  frameOne W A x-frameOne W A r

def rootedTwo (W:ActualFramePairRoutes n I O)(A B:ColorCochain n)(r x:I):Lie3 :=
  frameTwo W A B x-frameTwo W A B r-
    (1/2:ℝ) • colorBracket (frameOne W A r) (frameOne W A x)

def connectorOne (uL p uR:Lie3):Lie3 := uL+p-uR

def connectorTwo (uL p uR vL q vR:Lie3):Lie3 :=
  vL+q-vR+(1/2:ℝ) •
    (colorBracket uL p-colorBracket uL uR-colorBracket p uR)

variable {J K D:Type}[Fintype J][Fintype K][Fintype D]

def predictorOne
    (WL:ActualFramePairRoutes n I J)(WR:ActualFramePairRoutes n K O)
    (A:ColorCochain n)(rL:I)(rR:K)(left:D→I)(right:D→K)
    (conn:D→List Step)(w:D→ℝ):Lie3 :=
  fun c=>∑d:D,w d*connectorOne (rootedOne WL A rL (left d))
    (pathOne A (WL.site (left d)) (conn d))
    (rootedOne WR A rR (right d)) c

def predictorTwo
    (WL:ActualFramePairRoutes n I J)(WR:ActualFramePairRoutes n K O)
    (A B:ColorCochain n)(rL:I)(rR:K)(left:D→I)(right:D→K)
    (conn:D→List Step)(w:D→ℝ):Lie3 :=
  fun c=>∑d:D,w d*connectorTwo (rootedOne WL A rL (left d))
    (pathOne A (WL.site (left d)) (conn d))
    (rootedOne WR A rR (right d))
    (rootedTwo WL A B rL (left d))
    (pathTwo A B (WL.site (left d)) (conn d))
    (rootedTwo WR A B rR (right d)) c

/-- Direct definitional first response, same original rootedBond.
The mathematical branch equality of predictorTwo is the physical
left-stationarity/root/normalization calculation in the note. -/
theorem predictorOne_eq_rootedBond
    (WL:ActualFramePairRoutes n I J)(WR:ActualFramePairRoutes n K O)
    (A:ColorCochain n)(rL:I)(rR:K)(left:D→I)(right:D→K)
    (conn:D→List Step)(w:D→ℝ)(c:Fin 3):
    predictorOne WL WR A rL rR left right conn w c=
      rootedBond WL.site WR.site WL.pair WR.pair WL.weight WR.weight
        rL rR left right conn w (A c):=by
  rfl

variable {N:ℕ+} [Nonempty I] [DecidableEq I] {L J0:ℕ}
local instance : NeZero N.val := ⟨N.ne_zero⟩

def actualRecordQ1 (R:ActualFirstProtectedBondRecord432 N (I:=I) L J0)
    (A:ColorCochain N.val):Lie3 :=
  predictorOne (actualOrderedFrameTable R.rootL R.lift R.σL)
    (actualOrderedFrameTable R.rootR R.lift R.σR)
    A R.r0 R.r0 R.member R.member
    (fun _=>List.replicate L (.inl R.axis))
    (fun _=>(1:ℝ)/(L:ℝ)^(4*J0))

def actualRecordQ2 (R:ActualFirstProtectedBondRecord432 N (I:=I) L J0)
    (A:ColorCochain N.val):Lie3 :=
  predictorTwo (actualOrderedFrameTable R.rootL R.lift R.σL)
    (actualOrderedFrameTable R.rootR R.lift R.σR)
    A 0 R.r0 R.r0 R.member R.member
    (fun _=>List.replicate L (.inl R.axis))
    (fun _=>(1:ℝ)/(L:ℝ)^(4*J0))

end Step17Source.Occupied.Marked.DeterministicPredictorJets
