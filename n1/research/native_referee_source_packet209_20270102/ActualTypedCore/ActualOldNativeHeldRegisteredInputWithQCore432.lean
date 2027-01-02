import ActualOldNativeInputRawReplacementCore432
import ActualOldNativeRegisteredFineSecondaryRead432
/-! Exact registered raw input update. The original Q supplied by the
physical positive chart is transported before this receiver, never
re-selected in signed space. Isolate all large proof consumers. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m:ℕ}[NeZero n][NeZero m]{C K:Type}
 [Fintype C][Fintype K][DecidableEq C]

def actualOldNativeHeldRegisteredInputWithQ432
    (X:@XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace n) (Link m) C K n m)
    (Fell:FlatSymbol HistTwo HistTwo)(R:ℕ)(U:Config n)(Q:Config m):
    @XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace n) (Link m) C K n m:=
  actualOldNativeInputRawReplacement432 X U Q Prod.fst
    (fun p:RegisteredFace n=>orderedFaceAxis p.2 0)
    (fun p:RegisteredFace n=>orderedFaceAxis p.2 1) id registeredFaceDistance
    (actualOldNativeRegisteredFineEll432 Fell U R)

theorem actualOldNativeRegisteredFixedRowsWithQ432
    (X:@XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace n) (Link m) C K n m)
    (Fell:FlatSymbol HistTwo HistTwo)(R:ℕ)(U V:Config n)(Q Q':Config m):
    ActualOldNativeHeldFixedSixRows432
      (actualOldNativeHeldRegisteredInputWithQ432 X Fell R U Q).eval
      (actualOldNativeHeldRegisteredInputWithQ432 X Fell R V Q').eval:=
  actualOldNativeInputRawReplacementFixedRows432 X U V Q Q' Prod.fst
    (fun p:RegisteredFace n=>orderedFaceAxis p.2 0)
    (fun p:RegisteredFace n=>orderedFaceAxis p.2 1) id registeredFaceDistance
    (actualOldNativeRegisteredFineEll432 Fell U R) (actualOldNativeRegisteredFineEll432 Fell V R)

variable (X:@XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace n) (Link m) C K n m)
variable (Fell:FlatSymbol HistTwo HistTwo)(R:ℕ)(U:Config n)(Q:Config m)
local notation "D" => (actualOldNativeHeldRegisteredInputWithQ432 X Fell R U Q).eval

theorem actualOldNativeRegisteredInputWithQFine432(p:FC (RegisteredFace n)):
    (D).fine p=if p.2.1=0 then Real.sqrt X.cd*
      faceK U p.1.1 (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1) p.2.2
      else ((actualOldNativeRegisteredFineEll432 Fell U R)*ᵥ
        (fun q:RegisteredFace n×Fin 3=>faceK U q.1.1 (orderedFaceAxis q.1.2 0)
          (orderedFaceAxis q.1.2 1) q.2)) (p.1,p.2.2):=
  actualOldNativeInputRawReplacementFine432 X U Q Prod.fst
    (fun p:RegisteredFace n=>orderedFaceAxis p.2 0)
    (fun p:RegisteredFace n=>orderedFaceAxis p.2 1) id registeredFaceDistance
    (actualOldNativeRegisteredFineEll432 Fell U R) p

theorem actualOldNativeRegisteredInputWithQNoise432(b:BC (Link m)):
    (D).noise b=Real.sqrt X.κ*curvature (X.V b.1*(Q b.1)⁻¹) b.2:=
  actualOldNativeInputRawReplacementNoise432 X U Q Prod.fst
    (fun p:RegisteredFace n=>orderedFaceAxis p.2 0)
    (fun p:RegisteredFace n=>orderedFaceAxis p.2 1) id registeredFaceDistance
    (actualOldNativeRegisteredFineEll432 Fell U R) b

theorem actualOldNativeRegisteredInputWithQChord432(p:RegisteredFace n):
    (D).r p=chord (actualOldRegisteredFaceGroup432 U p):=
  actualOldNativeInputRawReplacementChord432 X U Q Prod.fst
    (fun p:RegisteredFace n=>orderedFaceAxis p.2 0)
    (fun p:RegisteredFace n=>orderedFaceAxis p.2 1) id registeredFaceDistance
    (actualOldNativeRegisteredFineEll432 Fell U R) p

theorem actualOldNativeRegisteredInputWithQNoiseChord432(b:Link m):
    (D).n b=chord (X.V b*(Q b)⁻¹):=
  actualOldNativeInputRawReplacementNoiseChord432 X U Q Prod.fst
    (fun p:RegisteredFace n=>orderedFaceAxis p.2 0)
    (fun p:RegisteredFace n=>orderedFaceAxis p.2 1) id registeredFaceDistance
    (actualOldNativeRegisteredFineEll432 Fell U R) b

theorem actualOldNativeRegisteredInputWithQMask432(p:RegisteredFace n):
    (D).mask p=retained X.t X.rsel registeredFaceDistance
      (fun q=>chord (actualOldRegisteredFaceGroup432 U q)) p:=
  actualOldNativeInputRawReplacementMask432 X U Q Prod.fst
    (fun p:RegisteredFace n=>orderedFaceAxis p.2 0)
    (fun p:RegisteredFace n=>orderedFaceAxis p.2 1) id registeredFaceDistance
    (actualOldNativeRegisteredFineEll432 Fell U R) p

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldRegisteredInputWithQ432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFixedRowsWithQ432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredInputWithQFine432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredInputWithQNoise432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredInputWithQChord432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredInputWithQNoiseChord432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredInputWithQMask432
