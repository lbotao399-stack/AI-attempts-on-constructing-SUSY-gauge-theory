import LiteralPatch.Cost

/-! The two endpoint frames transform with the same physical tag tuple, cancelling the fine gauge rotations on the straight link. No branch change is possible at the strict site test. -/
namespace XuGap.LiteralPatch
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualRepairCompatiblePair851 ActualFrameCompletedProjector851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open ActualNativeSignedPathStokes948
open PatchGap (gauge)
open ActualNativeCurvatureChord851 (chord)
open ActualRepairPathCompatibility851 (chordConj)
open ActualFrameRowMinimizer851
open ActualPredictorTrueMean851
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
variable {n m : ℕ} [NeZero n]
variable {Patch Order TagA TagB Box Edge Face : Type} {JN : ℕ}
variable (G : RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (D : Endpoints G)
variable (g : Site n → SU2) (U : Config n)
variable [Fintype Patch] [Fintype Order] [Nonempty Order]

include D in
theorem frame (a : Site m → TagA) (y : Site m) (i : Patch) :
    rawSelectedFrame432 G (gauge g U) a y i =
    induced G g y * rawSelectedFrame432 G U a y i * (g (G.site y i))⁻¹ := by
  classical
  by_cases ok : rawSiteOK432 G U y
  · simp only [rawSelectedFrame432,test G D g U,if_pos ok,minimized G D g U y ok,transform]
  simp only [rawSelectedFrame432,test G D g U,if_neg ok,axial G D g U]

variable [NeZero m] (G₀ : Aligned G) (a : Site m → TagA) (e : Link m)

def rotateBond (q : SU2) := induced G g e.1 * q * (induced G g (advance e.1 e.2))⁻¹

omit [NeZero n] [Fintype Patch] [Fintype Order] [Nonempty Order] in
theorem bond_onto (q : SU2) : ∃ p, rotateBond G g e p = q := by
  refine ⟨(induced G g e.1)⁻¹*q*induced G g (advance e.1 e.2),?_⟩
  unfold rotateBond
  group

include G₀ in
theorem connector (b : TagB) :
    rawConnector432 G (gauge g U) a e b = rotateBond G g e (rawConnector432 G U a e b) := by
  simp only [rawConnector432,frame G G₀.toEndpoints g U,rotate_path,G₀.bond,rotateBond]
  group

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.frame
#print axioms XuGap.LiteralPatch.rotateBond
#print axioms XuGap.LiteralPatch.bond_onto
#print axioms XuGap.LiteralPatch.connector
