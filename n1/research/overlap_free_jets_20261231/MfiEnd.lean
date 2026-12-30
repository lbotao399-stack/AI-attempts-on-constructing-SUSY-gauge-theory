import LfiBridge
import RlSymbol

/-!
# Free-field dimension at every weight and its two interval applications
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

theorem dimension : DimensionClaim := fun n => free_lower n (all_jets n)

theorem field_equations : EquationsClaim := by
  intro P E l c e f
  exact equations l c e f

theorem data : DataClaim := data_of_readings separate_readings

theorem trim : JetTrimClaim := pass_trim data

theorem jet_interval : JetIntervalClaim := pass_interval data

theorem massless_interval : JetZeroClaim := pass_zero data

#print axioms LinearJets.dimension
#print axioms LinearJets.field_equations
#print axioms LinearJets.data
#print axioms LinearJets.trim
#print axioms LinearJets.jet_interval
#print axioms LinearJets.massless_interval
end LinearJets
