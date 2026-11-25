-- SPDX-License-Identifier: Apache-2.0
import OctoberRadialCore

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.Stationary MeasureTheory Metric Set

/-- Lebesgue volume of the part of the October half-open Brillouin cube
    lying outside the unit four-ball. -/
theorem outer_cube_volume :
    volume.real (boundsEarth \ closedBall (0:Gaia) 1) = (2*Real.pi)^4-Real.pi^2/2 := by
  have inside : closedBall (0:Gaia) 1 ⊆ boundsEarth :=
    fun _ hx => orbs (by simpa using hx)
  rw [measureReal_sdiff inside measurableSet_closedBall earth_oaks,solidGaia zero_le_one]
  have product : cradle = univ.pi (fun _ : Axis => Ioc (-Real.pi) Real.pi) := by
    ext x
    simp [cradle,Set.mem_pi]
  have push := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp Axis
  rw [Measure.real,boundsEarth,push.measure_preimage cradle_meas.nullMeasurableSet,product,
    Real.volume_pi_Ioc_toReal (fun _ => neg_le_self Real.pi_pos.le)]
  simp
  ring

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.outer_cube_volume
