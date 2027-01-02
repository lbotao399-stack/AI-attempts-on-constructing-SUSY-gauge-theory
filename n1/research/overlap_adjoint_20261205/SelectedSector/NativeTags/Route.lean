import NativeTags.Compact

/-! Finite list conditions for the original order array. Lifted labels may have coincident periodic endpoints. The reversal acts on labels, and the backward read uses the preceding edge. -/
namespace XuGap.NativeTags
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
open ActualFrameRowMinimizer851 ActualPredictorTrueMean851 ActualNativeQuaternionChord851
open ActualNativeSignedPathStokes948 ActualNativeSignedRootedPredictor851
open ActualOldReverseRawTaggedPredictor432 ActualRepairReferenceMeasurable851
variable {n m : ℕ}
variable {Patch Order TagA TagB Box Edge Face : Type} {JN : ℕ}
variable (G : RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

open ActualNativePathEdit948
open AxialCopies (retrace return_end)
variable [NeZero n]

structure Paired : Prop where
  small : 0 < 1/2 - 20*G.δF^2
  loop : ∀ y i o, G.pairPath y i i o = []
  reach : ∀ y i j o, endSigned (G.site y i) (G.pairPath y i j o) = G.site y j
  opposite : ∃ rev : Order ≃ Order,
    ∀ y i j o, G.pairPath y j i (rev o) = retrace (G.pairPath y i j o)

theorem back (U : Config n) (x : Site n) (p : List Step) :
    signedTransport U (endSigned x p) (retrace p) = (signedTransport U x p)⁻¹ := by
  induction p generalizing x with
  | nil => simp [signedTransport,retrace]
  | cons s p ih =>
    rw [endSigned,show retrace (s::p) = retrace p ++ [reverseStep s] by simp [retrace],
      signedTransport_append,ih,return_end,signedTransport,signedTransport,signedTransport,
      mul_one,mul_inv_rev]
    congr 1
    cases s <;> simp [stepUnit,stepEnd,reverseStep,retreat_advance]

theorem along (x : Site n) (p : List Step) : Continuous fun U : Config n =>
    signedTransport U x p := by
  induction p generalizing x with
  | nil => exact continuous_const
  | cons s p ih =>
    simp only [signedTransport]
    refine Continuous.mul ?_ (ih _)
    cases s
    · exact continuous_apply _
    · exact (continuous_apply _).inv

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.Paired
#print axioms XuGap.NativeTags.back
#print axioms XuGap.NativeTags.along
