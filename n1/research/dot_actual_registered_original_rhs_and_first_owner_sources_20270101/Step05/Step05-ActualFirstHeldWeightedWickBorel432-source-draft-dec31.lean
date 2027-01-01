import Step05ActualFirstFixedRecordPayloadBorel432
import Step05ActualFirstHeldThreeListPathBorel432

/-! Original actual coefficient reads of the complete path-assigned
Wick vector are Borel on a fixed selected chart. The physical path
labels, matching and targets are unchanged. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickPhysicalKey851
  XuGap.ActualThreeListCompleteWick851 XuGap.ActualExteriorCoefficientRead851
  XuGap.ActualWickGeneratedBase851 MeasureTheory
open scoped BigOperators
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{K Out:Type*}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:ActualHeldPathFamily Z K Out)(C:ActualHeldPathFamily Z K K)
local instance (i:Fin n):Fintype (OpenOccurrence key O.shape i):=by
  letI:∀out:Out,Fintype (O.shape.Path (key i) out):=O.shape.finite (key i)
  infer_instance
local instance (i j:Fin n):Fintype (C.shape.Path (key i) (key j)):=
  C.shape.finite (key i) (key j)

theorem actualFirstHeldWeightedPathVectorBorel432 (h:ℝ)(out:Finset Out)
    (ho:actualHeldPathBorel432 O)(hc:actualHeldPathBorel432 C):
    Measurable (fun z=>actualOutputCoefficient out
      (actualWeightedPathVector key (O.at z) (C.at z) h)):=by
  simp only [actualWeightedPathVector,actualGeneratedFullVectorExact,originalActualBaseVector_coeff]
  exact actualFirstOriginalBaseReadMeasurable432
    (fun z i p=>O.coeff z (key i) p.1 p.2)
    (fun z i j p=>C.coeff z (key i) (key j) p)
    (fun _ p=>p.1) h (fun i p=>ho (key i) p.1 p.2) (fun i j p=>hc (key i) (key j) p) out

/-- A prior exact same-label comparison yields the same actual
complete weighted vector. Signed kernels are used only after the
dependent path coefficient equivalences have been established. -/
theorem actualFirstWeightedPathVectorSignedRebind432
    (Op Om:PathMatrix K Out)(Cp Cm:PathMatrix K K)(h:ℝ)
    (hO:signed Op=signed Om)(hC:signed Cp=signed Cm):
    actualWeightedPathVector key Op Cp h=actualWeightedPathVector key Om Cm h:=by
  classical
  unfold actualWeightedPathVector
  rw [actualGeneratedFullVectorExact,actualGeneratedFullVectorExact]
  unfold originalActualBaseVector
  have hop: XuGap.ActualRecordPathAssignments851.trueOpenKernel
      (openCoefficient key Op) (fun _ p=>p.1)=
      XuGap.ActualRecordPathAssignments851.trueOpenKernel (openCoefficient key Om) (fun _ p=>p.1):=by
    funext i
    rw [actualPathOpenKernel_signed,actualPathOpenKernel_signed,hO]
  have hcp: XuGap.ActualRecordPathAssignments851.truePairKernel
      (fun i j=>pairCoefficient key Cp i (key j)) h=
      XuGap.ActualRecordPathAssignments851.truePairKernel (fun i j=>pairCoefficient key Cm i (key j)) h:=by
    funext i j
    rw [actualPathPairKernel_signed,actualPathPairKernel_signed,hC]
  rw [hop,hcp]


end
end Step17Source.Occupied.Marked
