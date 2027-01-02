import AxialSupply.Route

/-! Open axial transport in identity order agrees with each link along the last active coordinate, including the step to the root coordinate from below. -/
namespace XuGap.AxialSupply
noncomputable section
open scoped BigOperators

open Function (update)
variable {p : ℕ}
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851
open ActualNativeSignedPathStokes948 (signedTransport stepUnit)
open ActualNativePathEdit948 (signedTransport_append)
open ActualNativeCurvatureChord851 (chord)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
open Step17Source.Occupied.Marked (actualOldRawPatchUnit432 ActualOldRawPatchEdge432 ActualOldRawPatchFace432)
variable {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (U : Config n)

def frame (a x : Box p) := signedTransport U (site R b a) (canonicalRoute (lift R x - lift R a))

theorem endpoint (a x : Box p) :
    endSigned (site R b a) (canonicalRoute (lift R x - lift R a)) = site R b x :=
  Step17Source.Occupied.HardTwo.actualOrderedRelativeEndpoint b 1 (lift R a) (lift R x)

theorem aligned {a x : Box p} {j : Fin 4} (h : room x j)
    (tail : ∀ i, j < i → x i = a i) :
    frame R b U a (up x j) = frame R b U a x * U (site R b x,j) := by
  let v := lift R x - lift R a
  let w := lift R (up x j) - lift R a
  have before : ∀ i, i ≠ j → w i = v i := by
    intro i hi
    simp [w,v,lift,stay x hi]
  have after : ∀ i, j < i → v i = 0 := by
    intro i hi
    simp [v,lift,tail i hi]
  have inc : w j = v j + 1 := by
    simp only [v,w,Pi.sub_apply,lift,rise h]
    omega
  change signedTransport U (site R b a) (canonicalRoute w) =
    signedTransport U (site R b a) (canonicalRoute v) * _
  rcases le_or_gt 0 (v j) with hz|hz
  · have e := append_last before after (s:=.inl j) (by rw [inc,axis_more j _ hz])
    rw [e,signedTransport_append,endpoint]
    simp [signedTransport,stepUnit]
  · have e := append_last (j:=j) (v:=w) (w:=v) (s:=.inr j)
      (fun i hi => (before i hi).symm)
      (fun i hi => (before i hi.ne').trans (after i hi))
      (by rw [inc,axis_less j _ hz])
    rw [e,signedTransport_append,endpoint,reaches R b h]
    simp [signedTransport,stepUnit,retreat_advance,mul_assoc]

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.frame
#print axioms XuGap.AxialSupply.endpoint
#print axioms XuGap.AxialSupply.aligned
