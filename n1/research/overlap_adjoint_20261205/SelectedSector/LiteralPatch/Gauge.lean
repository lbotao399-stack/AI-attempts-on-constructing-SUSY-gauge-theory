import LiteralPatch.Endpoints

/-! Fine gauge transformations of the numerical path array and the induced transformation at each coarse root. The conditions refer only to endpoints of the original lifted lists. -/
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

structure Endpoints : Prop extends NativeTags.Paired G where
  preliminary : ∀ y i o, endSigned (G.site y (G.root y)) (G.rootPath y i o) = G.site y i
  axial : ∀ y a i, endSigned (G.axialRoot y a) (G.axialPath y a i) = G.site y i
  internal : ∀ y e, G.site y (G.edgeEnd y e) =
      advance (G.site y (G.edgeStart y e)) (G.edgeAxis y e)

structure Aligned [NeZero m] : Prop extends Endpoints G where
  bond : ∀ e b, endSigned (G.site e.1 (G.sampleLeft e b)) (List.replicate G.L (.inl e.2)) =
      G.site (advance e.1 e.2) (G.sampleRight e b)

variable (g : Site n → SU2) (U : Config n)

def induced (y : Site m) := g (G.site y (G.root y))

theorem rotate_path (x : Site n) (p : List Step) :
    signedTransport (gauge g U) x p = g x * signedTransport U x p * (g (endSigned x p))⁻¹ := by
  induction p generalizing x with
  | nil => simp [signedTransport,endSigned]
  | cons s p ih =>
    rw [signedTransport,signedTransport,endSigned,ih]
    cases s <;> simp [stepEnd,stepUnit,PatchGap.gauge,advance_retreat,mul_assoc]

theorem rotate_face (x : Site n) (i j : Fin 4) :
    chord (plaquetteGroup (gauge g U) x i j) = chord (plaquetteGroup U x i j) := by
  have a : plaquetteGroup (gauge g U) x i j =
      g x * plaquetteGroup U x i j * (g x)⁻¹ := by
    simp only [plaquetteGroup,PatchGap.gauge,ActualNativeAdditiveAxialCurl851.advance_comm x i j]
    group
  rw [a,chordConj]

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.Endpoints
#print axioms XuGap.LiteralPatch.Aligned
#print axioms XuGap.LiteralPatch.induced
#print axioms XuGap.LiteralPatch.rotate_path
#print axioms XuGap.LiteralPatch.rotate_face
