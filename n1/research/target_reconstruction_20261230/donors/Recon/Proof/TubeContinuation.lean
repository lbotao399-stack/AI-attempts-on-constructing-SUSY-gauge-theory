import Recon.Proof.Boundary
import Recon.Proof.ConeOfHalf
import Recon.Proof.NearReal
import Recon.Proof.OneField
import Recon.Proof.PointKernels
import Recon.Proof.PointVectors
import Recon.Proof.VacuumFixed
import Recon.Proof.WordBounded

/-! # The leaf `TubeContinuation` -/

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

theorem heatExists : ∃ κ, IsHeat κ := by
  obtain ⟨κ, h, _⟩ := pointKernels
  exact ⟨κ, h⟩

theorem energyPositive : EnergyPositive Label := energyPositive_of_parts wordBounded halfSpectrum

theorem allPointVectors : PointVectors := pointVectors tower pointKernels

theorem allOneField : OneField Label := One.oneField (oneFieldNear_of_parts nearShift (nearReal wordHeat) nearContinue)

/-- In the theory of the correlation functions `G`, the function in the tube has the values `G` at Euclidean points in time order. -/
theorem tubeContinuation : LatticeDag.FieldNodes.TubeContinuation Label :=
  tubeContinuation_of_nodes heatExists allPointVectors boundary vacuumFixed energyPositive coneOfHalf allOneField

end Recon
