import B7ActualOldOriginalPressureFiveFromAux432
import B7ActualOldOriginalScalarShiftToLateFloor432

/-! Original current pressure interface assembled from the old same-law
Gram comparison and original first-period scalar transport. All actual
physical source certificates remain explicit. Not a claimed proof of
PressureFive without these source inputs. Target import not replayed. -/
noncomputable section
open Filter Topology Set MeasureTheory LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection RealSlopes FirstPeriod TrialShift VacuumShare Recon
namespace B7ActualOldWinding
variable {F:CouplingFamily}(S:Disk F)
theorem actual_original_PressureFive_from_first_and_aux
    {j l K:ℕ}{C:ℝ}(lat:Lattices F j l)(hK:0<K)(hc:0<C)
    (width:F.lo+4*C≤F.hi)
    (size:PartitionSize S)(small:SmallBoxes S (l*K))(shift:CouplingShift F l K C)
    (scalar:ScalarShift S l K C)(sign:EnergyNonneg S)
    (NAux PAux uAux:ℝ→ℕ→ℕ→ℂ)
    (hGram:∀i δ,δ∈F.I→∀N,‖PAux δ i N‖≤‖NAux δ i N‖)
    (hA:∀i δ,δ∈F.I→
      Tendsto (fun N=>‖(normalizedA S δ i N:ℂ)-AuxiliaryRead NAux uAux δ i N‖) atTop (𝓝 0))
    (hP:∀i δ,δ∈F.I→
      Tendsto (fun N=>‖(normalizedP S δ i N:ℂ)-AuxiliaryRead PAux uAux δ i N‖) atTop (𝓝 0)):
    PressureRatio.PressureFive S l K C:=
  actual_original_PressureFive_from_aux S lat hK hc width size
    (B7ActualOldVacuumShift.actual_original_lateFloor lat hK hc width size small shift scalar)
    (TrialShift.of_full shift width) sign NAux PAux uAux hGram hA hP

end B7ActualOldWinding
