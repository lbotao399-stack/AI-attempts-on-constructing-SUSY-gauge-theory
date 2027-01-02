import ActualOldNativePhysicalWickTransportAgreement432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {n:ℕ}[NeZero n]{Read:Type}{agree:Read→Prop}
def actualOldNativeBandProjectionRead432(F:LiftVector→Fin 4→Fin 4→ℂ)(U V:Config n)
    (cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (h:∀e,(∀r∈rm e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualOldNativeBandProjection432 F U cut η K rm stride a)
      (actualOldNativeBandProjection432 F V cut η K rm stride a) agree :=
  ActualCountablePathReadAgreement432.scale (1/2)
    (ActualCountablePathReadAgreement432.add (ActualCountablePathReadAgreement432.refl _)
      (ActualCountablePathReadAgreement432.mul
        (actualOldNativeBandTransportReadAgreement432 F U V cut rm stride a h)
        (ActualCountablePathReadAgreement432.series actualOldNativeBandBinomialCoefficient432
          (ActualCountablePathReadAgreement432.pow
             (actualOldNativeBandErrorReadAgreement432 F U V cut η K rm stride a h)))))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandProjectionRead432
