import ActualIntrinsicRemoteEMarginJan02
import Step05ReboundCompactLogCore432

/-! Convert the actual original remote ideal stationary
tree-slice field (on each complete fixed-L face/guard patch)
to the exact held native relative coordinate receipt. Uses
literal SU2 compact log/exp inverse on the original chord<2
branch. This introduces no new fitted or integrated field.
The analytic ideal curvature and mean comparison are exactly
original Lemma 10.8; their native installation remains a
separate input, not inferred from the geometric chart alone.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I RR E K:Type}
 [Fintype I][DecidableEq I][Fintype RR][DecidableEq E][DecidableEq K]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)(mult:E→ℕ)(Klocal:Finset K)
variable (R:ActualIntrinsicPriorGuardJan02 A mult Klocal)
local notation "Copy"=>Σe:E,Fin(mult e)
local notation "Face"=>RegisteredFace N.val
local notation "G"=>actualIntrinsicPriorGuardGeometryJan02 A mult Klocal R
local notation "incident" c f=>∃x∈G.ESupport c,x∈actualOldIncomingFaceVertices432 f
variable (t cchart ε:ℝ)
variable (Uface:Copy→Face→Config N.val)(Ubroad:Copy→Link N.val→Config N.val)
local notation "rel" U l=>actualOldCompactLogVector432 (U l*(A.Ubar l)⁻¹)

theorem actualIntrinsicRemoteEIdealLogLinkJan02(U:Config N.val)(l:Link N.val)
    (h:chord (U l*(A.Ubar l)⁻¹)<2):
    actualRemoteEIdealFieldJan02 A (fun l=>rel U l) l=U l:=by
  unfold actualRemoteEIdealFieldJan02
  rw [actualOldCompactLogExp432 _ h]
  simp [mul_assoc]

/-- Exact original whole four stored positive links, including
the inverse occurrences of the oriented plaquette. No independent
value for repeated links. -/
theorem actualIntrinsicRemoteEIdealLogFaceJan02(U:Config N.val)(f:Face)
    (h:∀l∈actualOldIncomingFaceLinks432 f,chord (U l*(A.Ubar l)⁻¹)<2):
    plaquetteGroup (actualRemoteEIdealFieldJan02 A (fun l=>rel U l)) f.1
      (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)=
    plaquetteGroup U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1):=by
  have he:∀l∈actualOldIncomingFaceLinks432 f,
      actualRemoteEIdealFieldJan02 A (fun l=>rel U l) l=U l:=
    fun l hl=>actualIntrinsicRemoteEIdealLogLinkJan02 A U l (h l hl)
  unfold plaquetteGroup
  simp [he,actualOldIncomingFaceLinks432]

variable (hFaceChord:∀c,G.remote c=true→∀f:Face,incident c f→
    chord (plaquetteGroup (Uface c f) f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))≤t/4)
variable (hFaceRelative:∀c,G.remote c=true→∀f:Face,incident c f→
    ∀l∈actualOldIncomingFaceLinks432 f,chord (Uface c f l*(A.Ubar l)⁻¹)<2)
variable (hMean:∀c,G.remote c=true→∀f:Face,incident c f→
    ∀l∈actualOldIncomingFaceLinks432 f,∀k,|actualCOuterHeldA A 0 (l,k)-rel (Uface c f) l k|≤ε)
variable (hBroad:∀c,G.remote c=true→∀l∈G.Ehard c,∑k:Fin 3,|rel (Ubroad c l) l k|≤cchart*t)
variable (hBroadMean:∀c,G.remote c=true→∀l∈G.Ehard c,∀k,
    |actualCOuterHeldA A 0 (l,k)-rel (Ubroad c l) l k|≤ε)

def actualIntrinsicRemoteEStationaryFromLiteralIdealJan02:
    ActualIntrinsicRemoteEStationaryReceiptJan02 A mult Klocal R t cchart ε where
  relative c f l k:=rel (Uface c f) l k
  broadRelative c l l' k:=rel (Ubroad c l) l' k
  face c hc f hf:=by
    rw [actualIntrinsicRemoteEIdealLogFaceJan02 A (Uface c f) f
      (hFaceRelative c hc f hf)]
    exact hFaceChord c hc f hf
  mean:=hMean
  broad:=hBroad
  broadMean:=hBroadMean

end
end Step17Source.Occupied.Marked
