-- SPDX-License-Identifier: Apache-2.0
import YM.Source.Construction

set_option autoImplicit false

namespace OctoberRecovery.Sharp
open YM Filter

/-- At a fixed cutoff every degree whose required order exceeds the clock
    label is still below its reference level. -/
theorem reference_above_cutoff {G : Gauge} (C : Family G) (h : C.Makes) {N d : ℕ}
    (late : C.path.levels.clock.J N < d+3) : N < C.ref d := by
  apply Nat.lt_of_not_ge
  intro fits
  exact (not_lt_of_ge ((h.stages d).1.trans (C.path.levels.fits.mono fits))) late

/-- Every admitted reference schedule tends to infinity with field degree,
    including schedules that were never assumed monotone. -/
theorem references_tend_to_infinity {G : Gauge} (C : Family G) (h : C.Makes) :
    Tendsto C.ref atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop (C.path.levels.clock.J N)] with d hd
  exact (reference_above_cutoff C h (hd.trans_lt (by omega : d < d+3))).le

/-- The reference at the degree equal to the initial clock label must be
    positive: at level zero its required order would exceed that same label. -/
theorem positive_reference {G : Gauge} (C : Family G) (h : C.Makes) :
    0 < C.ref (C.path.levels.clock.J 0) := by
  exact reference_above_cutoff C h (by omega)

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.positive_reference
#print axioms OctoberRecovery.Sharp.reference_above_cutoff
#print axioms OctoberRecovery.Sharp.references_tend_to_infinity
