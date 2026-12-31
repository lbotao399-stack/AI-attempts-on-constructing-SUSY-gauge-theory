import Recon.Compose.FieldOfForm
import Recon.Compose.Fields
import Recon.Proof.DensityBound
import Recon.Proof.FormTaylor
import Recon.Proof.FormOfLabel
import Recon.Proof.MatrixOfForm
import Recon.Proof.Smeared
import Recon.Proof.TubeContinuation

/-! # The leaf `RealTimeFields` -/

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

theorem fieldOfForm : FieldOfForm := fieldOfForm_of energyMono smeared (formTaylor heatCalculus)

theorem allFormOfLabel : FormOfLabel Label := formOfLabel (densityBound slab heatCommutator heatCalculus)

theorem allFormAtWords : FormAtWords Label := formAtWords heatCalculus

/-- Each label has a field at real time, and the fields are determined by the correlation functions. -/
theorem realTimeFields : LatticeDag.FieldNodes.RealTimeFields Label :=
  realTimeFields_of_nodes heatExists energyPositive coneOfHalf fieldOfForm fieldLinear allFormOfLabel (formLinear wordDensity allFormAtWords)
    (formStar wordDensity allFormAtWords) (formNull allFormAtWords) wordSmooth matrixOfForm starOfForm

end Recon
