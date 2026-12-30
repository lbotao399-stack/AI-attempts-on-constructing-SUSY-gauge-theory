import LoCriterion
import LoRawEnd

/-!
# From scalar tests at zero to the one-plane and full symmetry conclusions
-/
noncomputable section
open GoT GoT.Theory
namespace LorentzScalar

theorem extension : ScalarClaim := by
  intro T W K P D m f d
  exact LorentzRaw.origin m f (small m f d).2

theorem group : ScalarGroup := by
  intro T W K P D m f d k
  have h := (small m f d).2
  exact ⟨LorentzRaw.odd m f h k,LorentzRaw.group m f h k⟩

#print axioms LorentzScalar.extension
#print axioms LorentzScalar.group
end LorentzScalar
