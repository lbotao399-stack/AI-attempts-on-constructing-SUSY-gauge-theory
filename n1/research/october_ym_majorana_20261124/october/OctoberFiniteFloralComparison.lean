-- SPDX-License-Identifier: Apache-2.0
import OctoberFloralPadding
import OctoberTransferPadding

set_option autoImplicit false
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.UVExtension YM.Extraction

/-- With a positive reference level the modified family has the original
    history and cylindrical observables, and cannot have the literal Floral
    property. All finite Wilson smear equalities hold at every cutoff.
    This statement concerns a family and its Makes receipt. -/
theorem observational_nonfloral {G : Gauge} (hG : G.Simple) (C : Family G)
    {d : ℕ} (early : 0 < C.ref d) : ¬ Oasis.Floral (hG := hG) (TransferPadding.family C) :=
  fun H => TransferPadding.early C d 0 0 early (floral_padding H d 0 0 early)

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.observational_nonfloral
