import ActualOldRawConnectorSignedPhysical432
import ActualOldReverseRawPredictorSharedLiftGeometry432
import ActualOldWeakPathReadRadius432

/-! Actual old native gauge transformation of a physical positive
stored field; all its true signed transport reads telescope without
path replacement. This arbitrary gauge is a proof comparison only,
not a change of the original held labels/law. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldLocalGaugeField432(g:Site n→SU2)(U:Config n):Config n:=
  fun e=>g e.1*U e*(g (advance e.1 e.2))⁻¹

theorem actualOldLocalGaugeStep432(g:Site n→SU2)(U:Config n)(x:Site n)(s:Step):
    signedTransport (actualOldLocalGaugeField432 g U) x [s]=
      g x*signedTransport U x [s]*(g (stepEnd x s))⁻¹:=by
  cases s with
  | inl i=>simp [signedTransport,actualOldLocalGaugeField432,stepEnd]
  | inr i=>
    simp [signedTransport,actualOldLocalGaugeField432,stepEnd,advance_retreat]
    group

theorem actualOldLocalGaugeTransport432(g:Site n→SU2)(U:Config n)(x:Site n)(p:List Step):
    signedTransport (actualOldLocalGaugeField432 g U) x p=
      g x*signedTransport U x p*(g (endSigned x p))⁻¹:=by
  induction p generalizing x with
  | nil=>simp [signedTransport,endSigned]
  | cons s p ih=>
    rw [show s::p=[s]++p by rfl,signedTransport_append,signedTransport_append,
      actualOldLocalGaugeStep432]
    simp only [endSigned]
    rw [ih]
    group

theorem actualOldLocalGaugePlaquette432(g:Site n→SU2)(U:Config n)(x:Site n)(i j:Fin 4):
    plaquetteGroup (actualOldLocalGaugeField432 g U) x i j=
      g x*plaquetteGroup U x i j*(g x)⁻¹:=by
  unfold plaquetteGroup actualOldLocalGaugeField432
  rw [advance_comm]
  group

theorem actualOldLocalGaugePlaquetteChord432(g:Site n→SU2)(U:Config n)(x:Site n)(i j:Fin 4):
    chord (plaquetteGroup (actualOldLocalGaugeField432 g U) x i j)=chord (plaquetteGroup U x i j):=by
  rw [actualOldLocalGaugePlaquette432,actualOldRawChordConjugate432]

end
end Step17Source.Occupied.Marked
