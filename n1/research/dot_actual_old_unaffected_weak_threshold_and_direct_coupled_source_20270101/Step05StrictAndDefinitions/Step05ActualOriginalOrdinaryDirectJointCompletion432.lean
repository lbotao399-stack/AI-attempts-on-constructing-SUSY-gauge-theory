import Step05ActualOriginalOrdinaryDirectJointClassicalJet432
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

abbrev RawTopOriginalGaugeSite432(N:ℕ+):Type:=Site N.val×Fin 3
abbrev RawTopOriginalFineSlot432(N:ℕ+):Type:=Link N.val×Fin 3

def rawTopOriginalRfine432:
    Matrix (RawTopOriginalFineSlot432 N) (RawTopOriginalGaugeSite432 N) ℝ:=
  fun e q=>if e.2=q.2 then
    (if e.1.1=q.1 then 1 else 0)-
      (if advance e.1.1 e.1.2=q.1 then 1 else 0)
    else 0

def rawTopOriginalPfine432:
    Matrix (RawTopOriginalFineSlot432 N) (RawTopOriginalJointTangent432 N M) ℝ:=
  fun e j=>if j=.inl e then 1 else 0

def rawTopOriginalG0432(step:ActualOrdinaryHistoryStep):
    Matrix (RawTopOriginalGaugeSite432 N) (RawTopOriginalGaugeSite432 N) ℝ:=
  (rawTopOriginalRfine432 N)ᵀ*rawTopOriginalRfine432 N+
    ((step.L:ℝ)⁻¹)^2 • 1

def rawTopOriginalT0432(step:ActualOrdinaryHistoryStep):
    Matrix (RawTopOriginalGaugeSite432 N) (RawTopOriginalGaugeSite432 N) ℝ:=
  ((step.L:ℝ)⁻¹)^2 • (rawTopOriginalG0432 N step)⁻¹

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

def rawTopOriginalX0432(step:ActualOrdinaryHistoryStep):
    Matrix (RawTopOriginalGaugeSite432 N) (RawTopOriginalJointTangent432 N M) ℝ:=
  fun q j=>-(fderiv ℝ (fun s:ℝ=>colorCoeff
    (fundamental (rawTopOriginalJointTotalFrame432 N M G rad step
      (rawTopOriginalNativeUnit432 N M j) q.1 s)) q.2) 0 1)

def rawTopOriginalRtot432:
    Matrix (RawTopOriginalJointTangent432 N M) (RawTopOriginalGaugeSite432 N) ℝ:=
  fun j q=>match j with
    | .inl e=>rawTopOriginalRfine432 N e q
    | .inr (y,c)=>-(if c=q.2 then
      (∑d:Fin JN→Box,if G.site y (rawTopOriginalCenterSample432 G y d)=q.1
        then (1:ℝ) else 0)/(Fintype.card (Fin JN→Box):ℝ) else 0)

/-- Literal primary jtail=3. Original X0 uses the exact
genuine total-frame derivative, never a generic independent
numerical completion row. -/
def rawTopOriginalL0432(step:ActualOrdinaryHistoryStep):
    Matrix (RawTopOriginalGaugeSite432 N) (RawTopOriginalJointTangent432 N M) ℝ:=
  let T:=rawTopOriginalT0432 N step
  (1+T+T^2+T^3)*(rawTopOriginalRfine432 N)ᵀ*rawTopOriginalPfine432 N M+
    ((step.L:ℝ)⁻¹)^2 • (T^3*rawTopOriginalX0432 N M G rad step)

def rawTopOriginalQ0432(steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N):
    Matrix (RawTopOriginalJointTangent432 N M) (RawTopOriginalJointTangent432 N M) ℝ:=
  let L0:=rawTopOriginalL0432 N M G rad step
  rawTopOriginalNativeJointq432 N M G rad a b hδ steps step row cut+L0ᵀ*L0

/-- The exact original physical exchange scalar is evaluated
on the actual same A0, completed original Q0 and true cubic
force. Invertibility/neutrality and stationary matching on
the genuine geometry are the actual (9.20)-(9.22) receipts. -/
def rawTopOriginalNativeOutputCubic432(steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(B:RawTopPhysicalPotential432 M.val):ℝ:=
  rawTopOriginalNativeJointP3_432 N M G rad a b hδ steps step row cut old3
    (rawTopOriginalNativeStationaryTangent432 N M steps step B) B

def rawTopOriginalNativeOutputQuartic432(steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)
    (B:RawTopPhysicalPotential432 M.val):ℝ:=
  let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
  let f:=rawTopOriginalNativeCubicForce432 N M G rad a b hδ steps step row cut old3 B
  let Q:=rawTopOriginalQ0432 N M G rad a b hδ steps step row cut
  rawTopOriginalNativeJointP4_432 N M G rad a b hδ steps step row cut old3 old4 v B-
    (1/2:ℝ)*dotProduct f (Q⁻¹ *ᵥ f)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalJointMember_eq432
