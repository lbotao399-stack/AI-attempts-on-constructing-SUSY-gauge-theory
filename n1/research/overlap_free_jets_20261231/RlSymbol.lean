import RlExtend
import HaAverage
import JtTransfer

/-!
# The all-weight dimension inequality and actual finite separating readings
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

theorem all_jets (n : ℕ) : JetSurjection n := by
  refine ⟨symbol.toLinearMap.comp (polyDim n).subtype,invariant_symbol n,?_⟩
  intro x hx
  change symbol x.val = 0
  apply symbol_zero
  apply complexify
  intro Φ h
  rw [symbolNull,Submodule.mem_iInf] at hx
  exact hx ⟨Φ,h⟩

theorem separate_labels : FreeIndependent := free_independent all_jets

theorem separate_readings : FreeReadings := finite_readings separate_labels

theorem equations {P : Programme} {E : Euclid P} (l : LatticeFacts P E) (c : Chosen P E)
    (z : P.VacuumEnergyZero) (f : ShortDistanceFrame freeM P) : FieldEquations P E :=
  from_linear_jets all_jets l c z f

#print axioms LinearJets.all_jets
#print axioms LinearJets.separate_labels
#print axioms LinearJets.separate_readings
#print axioms LinearJets.equations
end LinearJets
