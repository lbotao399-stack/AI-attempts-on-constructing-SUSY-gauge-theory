import OriginalActualRepairPathCompatibility851
import ActualOldNativeOriginalRepairLocalNet432
import OriginalActualNativeQuaternionChord851

/-! Exact compact SU2 ratio and adjusted-frame errors on the
actual native stored link. This is the original boundary-face
extension primitive before finite missed-point stereo. No abstract
metric surrogate or independent boundary-fit assumption. -/
namespace XuGap.ActualRepairPathCompatibility851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
noncomputable section
variable {n:ℕ}[NeZero n]

def actualRepairFrameRatio432 (g g':Site n→SU2)(x:Site n):SU2:=g' x*(g x)⁻¹

theorem actualRepairRatioEdge432 (U:Config n)(g g':Site n→SU2)(e:Link n)
    (a b:ℝ)(h:chord (g e.1*U e*(g (advance e.1 e.2))⁻¹)≤a)
    (h':chord (g' e.1*U e*(g' (advance e.1 e.2))⁻¹)≤b):
    chord (actualRepairFrameRatio432 g g' e.1*
      (actualRepairFrameRatio432 g g' (advance e.1 e.2))⁻¹)≤a+b:=by
  let x:=e.1
  let y:=advance e.1 e.2
  let A:=g x*U e*(g y)⁻¹
  let B:=g' x*U e*(g' y)⁻¹
  let R:=actualRepairFrameRatio432 g g'
  have he:R x*(R y)⁻¹=B*(R y*A⁻¹*(R y)⁻¹):=by
    dsimp [R,A,B,actualRepairFrameRatio432]
    group
  change chord (R x*(R y)⁻¹)≤a+b
  rw [he]
  calc
    chord (B*(R y*A⁻¹*(R y)⁻¹))≤chord B+chord (R y*A⁻¹*(R y)⁻¹):=
      nativeChordMul _ _
    _=chord B+chord A:=by rw [chordConj,chordInv]
    _≤a+b:=by dsimp [A,B,x,y] at *;linarith

theorem actualRepairAdjustedFrameEdge432 (U:Config n)(g R:Site n→SU2)(e:Link n)
    (a b:ℝ)(h:chord (g e.1*U e*(g (advance e.1 e.2))⁻¹)≤a)
    (hR:chord (R e.1*(R (advance e.1 e.2))⁻¹)≤b):
    chord ((R e.1*g e.1)*U e*(R (advance e.1 e.2)*g (advance e.1 e.2))⁻¹)≤a+b:=by
  let x:=e.1
  let y:=advance e.1 e.2
  let A:=g x*U e*(g y)⁻¹
  have he:(R x*g x)*U e*(R y*g y)⁻¹=
    (R x*A*(R x)⁻¹)*(R x*(R y)⁻¹):=by
    dsimp [A]
    group
  change chord ((R x*g x)*U e*(R y*g y)⁻¹)≤a+b
  rw [he]
  calc
    chord ((R x*A*(R x)⁻¹)*(R x*(R y)⁻¹))≤
      chord (R x*A*(R x)⁻¹)+chord (R x*(R y)⁻¹):=nativeChordMul _ _
    _=chord A+chord (R x*(R y)⁻¹):=by rw [chordConj]
    _≤a+b:=by dsimp [A,x,y] at *;linarith

/-- Same exact ratio bound in the actual compact group quaternion
metric. This is the source for boundary mesh global Lipschitz. -/
theorem actualRepairRatioEdgeEuclidean432 (U:Config n)(g g':Site n→SU2)(e:Link n)
    (a b:ℝ)(h:chord (g e.1*U e*(g (advance e.1 e.2))⁻¹)≤a)
    (h':chord (g' e.1*U e*(g' (advance e.1 e.2))⁻¹)≤b):
    ‖qvec (actualRepairFrameRatio432 g g' e.1)-
      qvec (actualRepairFrameRatio432 g g' (advance e.1 e.2))‖≤a+b:=by
  rw [relativeChordEuclidean]
  exact actualRepairRatioEdge432 U g g' e a b h h'

#print axioms actualRepairRatioEdge432
#print axioms actualRepairAdjustedFrameEdge432
#print axioms actualRepairRatioEdgeEuclidean432
end
end XuGap.ActualRepairPathCompatibility851
