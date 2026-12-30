import Recon.Compose.Fields
import Recon.Compose.FieldOfForm
import Recon.Proof.TubeContinuation
import Recon.Proof.Smeared
import Recon.Proof.FormTaylor
import Recon.Proof.FormOfLabel
import Recon.Proof.DensityBound
import Recon.Proof.FormDer
import Recon.Proof.MatrixOfForm
import Recon.Proof.FieldLimit

/-! # The leaf `RealTimeFields` -/

namespace Recon

theorem fieldOfForm : FieldOfForm := fieldOfForm_of energyMono smeared (formTaylor heatCalculus)

theorem allFormOfLabel : FormOfLabel := formOfLabel (densityBound slab heatCommutator heatCalculus)

theorem allFormAtWords : FormAtWords := formAtWords heatCalculus

/-- Each label has a field at real time, and the fields are determined by the correlation functions. -/
theorem realTimeFields : LatticeDag.FieldNodes.RealTimeFields :=
  realTimeFields_of_nodes heatExists energyPositive coneOfHalf fieldOfForm fieldLinear allFormOfLabel (formLinear wordDensity allFormAtWords)
    (formStar wordDensity allFormAtWords) formDer (formNull allFormAtWords) wordSmooth matrixOfForm starOfForm derOfForm

end Recon
