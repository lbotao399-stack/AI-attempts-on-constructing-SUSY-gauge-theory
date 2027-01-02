import PatchPaths.Append

/-! For every order, an appended step on the last active axis cancels exactly or extends the native transport at its correct periodic endpoint. -/
namespace XuGap.PatchPaths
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
open AxialSupply (Box room up site lift rise stay axis_more axis_less reaches)
open Step17Source.Occupied.HardTwo (FrameOrder actualOrderedLiftRoute actualOrderedRelativeEndpoint)
open scoped Classical
variable {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (U : Config n)
variable (g : Box p → SU2) (σ : FrameOrder)

def word (a x : Box p) :=
  signedTransport U (site R b a) (actualOrderedLiftRoute σ (lift R x - lift R a))

theorem endpoint (a x : Box p) :
    endSigned (site R b a) (actualOrderedLiftRoute σ (lift R x - lift R a)) = site R b x :=
  actualOrderedRelativeEndpoint b σ (lift R a) (lift R x)

theorem aligned {a x : Box p} {j : Fin 4} (h : room x (σ j))
    (tail : ∀ i, j < i → x (σ i) = a (σ i)) :
    word R b U σ a (up x (σ j)) = word R b U σ a x * U (site R b x,σ j) := by
  let v := lift R x - lift R a
  let w := lift R (up x (σ j)) - lift R a
  have before : ∀ i, i ≠ j → w (σ i) = v (σ i) := by
    intro i hi
    simp [w,v,lift,stay x (σ.injective.ne hi)]
  have after : ∀ i, j < i → v (σ i) = 0 := by
    intro i hi
    simp [v,lift,tail i hi]
  have inc : w (σ j) = v (σ j) + 1 := by
    simp only [v,w,Pi.sub_apply,lift,rise h]
    omega
  change signedTransport U (site R b a) (actualOrderedLiftRoute σ w) =
    signedTransport U (site R b a) (actualOrderedLiftRoute σ v) * _
  rcases le_or_gt 0 (v (σ j)) with hz|hz
  · have e := append_last σ before after (s:=.inl (σ j)) (by rw [inc,axis_more _ _ hz])
    rw [e,signedTransport_append,endpoint]
    simp [signedTransport,stepUnit]
  · have e := append_last σ (j:=j) (v:=w) (w:=v) (s:=.inr (σ j))
      (fun i hi => (before i hi).symm)
      (fun i hi => (before i hi.ne').trans (after i hi))
      (by rw [inc,axis_less _ _ hz])
    rw [e,signedTransport_append,endpoint,reaches R b h]
    simp [signedTransport,stepUnit,retreat_advance,mul_assoc]

end
end XuGap.PatchPaths
#print axioms XuGap.PatchPaths.word
#print axioms XuGap.PatchPaths.endpoint
#print axioms XuGap.PatchPaths.aligned
