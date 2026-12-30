import Step28ChargeUniqueness
import Step28ChargeSequence

namespace Paper
noncomputable section

/-- The literal current coefficients uniquely determine the charges on
the full actual common domain. The admissible test sequence is
constructed, not assumed. -/
theorem actual_current_determines_charge {T : QuantumTheory} (h : IsWightman T)
    (S R : Supersymmetry T) (z : S.z = R.z) (y : S.y = R.y) :
    S.Q = R.Q ∧ S.Qstar = R.Qstar := by
  obtain ⟨a,ha⟩ := actual_charge_sequence_exists
  exact actual_current_charge_unique h S R z y a ha

end
end Paper
#print axioms Paper.actual_current_determines_charge
