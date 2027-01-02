import TargetThinAnnihilator.TotalMass
import TargetThinAnnihilator.Couples

/-! Deleting a letter costs at most the maximum absolute integral over ordered subwords of the indicated length. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
theorem scaled_cut (P : List (Component N)) (Y : Joint N)
    {z : ℂ} (hz : ‖z‖ = 1) :
    mass β c (preRaw P (z • Y)) = mass β c (preRaw P Y) := by
  simp only [mass, preRaw, mul_smul_comm, map_smul, smul_eq_mul, norm_mul, hz, one_mul]

theorem deletion_le {b : ℝ} (hb : 0 ≤ b) (P w : List (Component N)) (r : Component N)
    (h : ∀ v : List (Component N), v.Sublist w → v.length + 1 = w.length →
        (∀ j ∈ w, j ≠ r → j ∈ v) → mixed β c P v ≤ b) :
    mass β c (preRaw P (deriv (Sum.inl r) (centers w))) ≤ b := by
  rcases single_cut r w with he | ⟨v,z,hv,hl,hm,hz,he⟩
  · simpa [he, mass, preRaw] using hb
  · rw [he, scaled_cut _ _ hz]
    exact h v hv hl hm

theorem no_pairs {P w : List (Component N)} (h : countCuts P w = 0) :
    mixed β c P w = mixed β c [] (P ++ w) := by
  induction P using List.reverseRecOn generalizing w with
  | nil => simp
  | append_singleton P i ih =>
    rw [count_snoc] at h
    have hi : partner i ∉ w := by
      intro he; rw [if_pos he] at h; omega
    rw [no_cost P w i hi, ih (by omega), List.append_assoc, List.singleton_append]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.scaled_cut
#print axioms TargetThinAnnihilator.deletion_le
#print axioms TargetThinAnnihilator.no_pairs
