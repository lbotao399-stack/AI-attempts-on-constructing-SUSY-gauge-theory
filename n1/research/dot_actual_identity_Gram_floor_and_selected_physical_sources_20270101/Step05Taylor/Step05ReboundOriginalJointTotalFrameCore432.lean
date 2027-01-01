import Step05ActualOriginalCenteredJointNoiseDirect432
import ActualOldNativeRawCenteredCoordinateUnified432
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Literal primary (9.5),(9.7)-(9.9),(9.22) finite physical
gauge completion for the direct original ordinary stationary
emitter. The root/frame member is read from the actual
registered geometry; its genuine existence/uniqueness and
protected centered branch are the original receipts, not a
new chosen numerical matrix. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Classical
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

abbrev RawTopOriginalJointTangent432(N M:ℕ+):Type:=
  (Link N.val×Fin 3)⊕(Site M.val×Fin 3)

def rawTopOriginalJointFine432
    (v:RawTopOriginalJointTangent432 N M→ℝ):RawTopPhysicalPotential432 N.val:=
  fun e c=>v (.inl (e,c))

def rawTopOriginalJointFrame432
    (v:RawTopOriginalJointTangent432 N M→ℝ):Site M.val→Fin 3→ℝ:=
  fun y c=>v (.inr (y,c))

variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:G.δQ≤1)

def rawTopOriginalJointParent432(step:ActualOrdinaryHistoryStep)(x:Site N.val):Site M.val:=
  actualA0OriginalNativeSiteOfCoord432 (actualA0OriginalNativeRegisteredParent432 (M:=M) step x)

/-- The member is the unique original physical site in the
actual parent patch, not an independently chosen path. -/
def rawTopOriginalJointMember432(step:ActualOrdinaryHistoryStep)(x:Site N.val):Patch:=by
  classical
  exact if h:∃!i:Patch,G.site (rawTopOriginalJointParent432 N M step x) i=x
    then Classical.choose h.exists else G.root (rawTopOriginalJointParent432 N M step x)

theorem rawTopOriginalJointMember_eq432(step:ActualOrdinaryHistoryStep)(x:Site N.val)
    (h:∃!i:Patch,G.site (rawTopOriginalJointParent432 N M step x) i=x):
    G.site (rawTopOriginalJointParent432 N M step x)
      (rawTopOriginalJointMember432 N M G step x)=x:=by
  unfold rawTopOriginalJointMember432
  rw [dif_pos h]
  exact Classical.choose_spec h.exists

/-- Original total frame h_x=PhiHat_y c_y h_rooted,y,x.
At the true flat field h_x=1; derivative of its physical
color coordinates gives X(0)=-h_x^-1 d h_x. -/
def rawTopOriginalJointTotalFrame432(step:ActualOrdinaryHistoryStep)
    (v:RawTopOriginalJointTangent432 N M→ℝ)(x:Site N.val)(s:ℝ):SU2:=
  let U:=rawTopOriginalPotentialGroup432 (rawTopOriginalJointFine432 N M v) s
  let Phi:=rawTopOriginalFrameGroup432 (rawTopOriginalJointFrame432 N M v) s
  let y:=rawTopOriginalJointParent432 N M step x
  Phi y*rawTopOriginalCenter432 G rad U y*
    rawRootedMin432 G U y (rawTopOriginalJointMember432 N M G step x)


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalJointMember_eq432
