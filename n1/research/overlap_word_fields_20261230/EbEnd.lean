import EbLimit
import EbField

/-! The zero-output-order bound needed to construct the field. -/
noncomputable section
namespace InsertionEstimate

theorem scalar : ScalarClaim := by
  intro T B s q a V
  obtain ⟨N,m,h⟩ := a V
  exact ⟨N+m,order s q V N m h 0⟩

#print axioms InsertionEstimate.scalar
end InsertionEstimate
