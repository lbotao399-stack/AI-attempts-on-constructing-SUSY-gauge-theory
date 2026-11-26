-- SPDX-License-Identifier: Apache-2.0
import OctoberKernelReplacement
import OctoberHaarLaplace
import OctoberTerminalHaar
import OctoberAxialHaar
import OctoberTreeHaarInputs

namespace OctoberRecovery.HaarReplay

def pairs : List (Lean.Name × Lean.Name) := [
  (``Rank.integral_budget, ``YM.Next.Rank.integral_budget),
  (``Axial.charged_integral, ``YM.Next.Rank.Axial.charged_integral),
  (``Axial.elimination, ``YM.Next.Rank.Axial.elimination),
  (``Rank.numerator, ``YM.Next.Rank.numerator),
  (``Rank.vacuum_bound, ``YM.Next.Rank.vacuum_bound),
  (``Rank.determinant, ``YM.Next.Rank.determinant)]

run_cmd KernelReplacement.replay pairs

end OctoberRecovery.HaarReplay
