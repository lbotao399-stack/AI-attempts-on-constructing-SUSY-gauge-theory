-- SPDX-License-Identifier: Apache-2.0
import OctoberFiniteFloralComparison
import OctoberPositiveReference
import YM.Spec.Closed

set_option autoImplicit false
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.UVExtension YM.Extraction

/-- Any given calibrated Floral construction has a companion with precisely
    the same bare penalty, Wilson data, all admitted transfers, and all finite
    smears. The companion is calibrated and violates strict Floral. -/
theorem calibrated_companion {G : Gauge} (hG : G.Simple) {b : ℝ} (C : Family G)
    (penalty : C.path.levels.clock.kernel.penalty = b) (makes : C.Makes)
    (calibrated : Spec.Calibrated C) (floral : Oasis.Floral (hG := hG) C) :
    C.path.levels.clock.kernel.penalty = b ∧ C.Makes ∧
      (TransferPadding.family C).Makes ∧ Spec.Calibrated C ∧ Spec.Calibrated (TransferPadding.family C) ∧
      (TransferPadding.family C).path = C.path ∧
      (∀ d N p, C.ref d ≤ N → (TransferPadding.family C).factory d N p = C.factory d N p) ∧
      (∀ d N p, @Family.O G (TransferPadding.family C) N p d = @Family.O G C N p d) ∧
      (∀ N p n (v : Fin n → C.book.Token) (t : Test n),
        Order.smears (TransferPadding.family C) N p v t = Order.smears C N p v t) ∧
      Oasis.Floral (hG := hG) C ∧ ¬ Oasis.Floral (hG := hG) (TransferPadding.family C) := by
  refine ⟨penalty,makes,TransferPadding.makes C makes,calibrated,calibrated,rfl,?_,
    TransferPadding.cylinders C,TransferPadding.smears C,floral,
    observational_nonfloral hG C (positive_reference C makes)⟩
  intro d N p fit
  change TransferPadding.atCutoff C d N p = C.factory d N p
  exact if_pos fit

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.calibrated_companion
