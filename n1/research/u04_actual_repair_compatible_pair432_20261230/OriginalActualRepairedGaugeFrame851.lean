import OriginalActualRepairPathCompatibility851
import Mathlib.Tactic

/-! Undoing actual fine-cell tree gauge. The auxiliary link array
uses native endpoint frames; the stored inverse edge has the
opposite frame order. Native plaquette and root-to-root transport
therefore preserve their literal chord bounds when tree roots are
fixed. No transformation of the physical integration is asserted. -/
namespace XuGap.ActualRepairedGaugeFrame851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
 ActualRepairPathCompatibility851 ActualNativeCurvatureChord851
noncomputable section
variable {n:ℕ}[NeZero n]

def gaugeFrame (g:Site n→SU2)(U:Config n):Config n:=
  fun e=>g e.1 * U e * (g (advance e.1 e.2))⁻¹

theorem gaugeFrameStep (g:Site n→SU2)(U:Config n)(x:Site n)(s:Step):
    stepUnit (gaugeFrame g U) x s =
       g x*stepUnit U x s*(g (stepEnd x s))⁻¹:=by
  cases s with
  | inl j=>rfl
  | inr j=>
    simp only [stepUnit,stepEnd,gaugeFrame,advance_retreat]
    group

theorem gaugeFrameRoute (g:Site n→SU2)(U:Config n)(x:Site n)(p:List Step):
    signedTransport (gaugeFrame g U) x p =
      g x*signedTransport U x p*(g (endSigned x p))⁻¹:=by
  induction p generalizing x with
  | nil=>simp [signedTransport,endSigned]
  | cons s p ih=>
    simp only [signedTransport,endSigned,gaugeFrameStep,ih]
    group

theorem plaquetteRouteEnd (x:Site n)(j i:Fin 4):
    endSigned x (physicalPlaquetteRoute j i)=x:=by
  unfold physicalPlaquetteRoute
  simp only [endSigned,stepEnd]
  rw [ActualNativeAdditiveAxialCurl851.advance_comm x j i,retreat_advance,retreat_advance]

theorem gaugeFramePlaquetteChord (g:Site n→SU2)(U:Config n)(x:Site n)(j i:Fin 4):
    chord (plaquetteGroup (gaugeFrame g U) x j i)=chord (plaquetteGroup U x j i):=by
  rw [←actualPlaquetteTransport,←actualPlaquetteTransport,gaugeFrameRoute,plaquetteRouteEnd,chordConj]

theorem gaugeFrameRootRoute (g:Site n→SU2)(U:Config n)(x:Site n)(p:List Step)
    (h1:g x=1)(h2:g (endSigned x p)=1):
    signedTransport (gaugeFrame g U) x p=signedTransport U x p:=by
  simp only [gaugeFrameRoute,h1,h2,one_mul,inv_one,mul_one]

end
end XuGap.ActualRepairedGaugeFrame851
#print axioms XuGap.ActualRepairedGaugeFrame851.gaugeFrameStep
#print axioms XuGap.ActualRepairedGaugeFrame851.gaugeFrameRoute
#print axioms XuGap.ActualRepairedGaugeFrame851.gaugeFramePlaquetteChord
#print axioms XuGap.ActualRepairedGaugeFrame851.gaugeFrameRootRoute
