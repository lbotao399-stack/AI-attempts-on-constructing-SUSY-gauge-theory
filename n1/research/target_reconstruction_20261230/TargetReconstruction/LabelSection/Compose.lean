import TargetReconstruction.LabelSection.Section
import TargetReconstruction.LabelSection.Fields

/-! # Fields with labels in infinite volume, from fields with raw labels -/

namespace TargetReconstruction

/-- One section gives the exact target fields at each cutoff and the operations of `V` at each period. -/
theorem fieldsFromRaw : FieldsFromRaw := fieldsFromRaw_of sectionFixing

end TargetReconstruction
