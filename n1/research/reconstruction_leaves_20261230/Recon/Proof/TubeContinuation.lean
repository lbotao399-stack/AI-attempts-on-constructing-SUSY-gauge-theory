import Recon.Proof.PointKernels
import Recon.Proof.PointVectors
import Recon.Proof.Boundary
import Recon.Proof.VacuumFixed
import Recon.Proof.WordBounded
import Recon.Proof.ConeOfHalf
import Recon.Proof.NearReal
import Recon.Proof.NearContinue
import Recon.Proof.OneField

/-! # The leaf `TubeContinuation` -/

namespace Recon

theorem heatExists : ∃ κ, IsHeat κ := by
  obtain ⟨κ, h, _⟩ := pointKernels
  exact ⟨κ, h⟩

theorem energyPositive : EnergyPositive := energyPositive_of_parts wordBounded halfSpectrum

theorem allPointVectors : PointVectors := pointVectors tower pointKernels

theorem allOneField : OneField := One.oneField (oneFieldNear_of_parts nearShift (nearReal wordHeat) nearContinue)

/-- In the theory of the correlation functions `G`, the function in the tube has the values `G` at Euclidean points in time order. -/
theorem tubeContinuation : LatticeDag.FieldNodes.TubeContinuation :=
  tubeContinuation_of_nodes heatExists allPointVectors boundary vacuumFixed energyPositive coneOfHalf allOneField

end Recon
