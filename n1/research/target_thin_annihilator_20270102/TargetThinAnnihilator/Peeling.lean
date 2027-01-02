import TargetThinAnnihilator.Fused
import TargetThinAnnihilator.UniqueCut

/-! Peel the last bare coordinate. Only its own charge partner may be deleted from the centered suffix. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
def edgePhase (i : Component N) (w : List (Component N)) :=
  (-1:ℂ)^w.length * charge N i (partner i)

theorem edgePhase_norm (i : Component N) (w : List (Component N)) :
    ‖edgePhase i w‖ = 1 := by
  unfold edgePhase
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, skew_charge i,
    norm_neg, charge_norm]

theorem next_letter (P w : List (Component N)) (i : Component N) :
    preRaw (P ++ [i]) (centers w) = preRaw P (centers (i::w)) -
      preRaw P (left i * centers w) := by
  rw [preRaw, word_append, word_single, map_mul, second_gen, mul_assoc, centers_cons]
  unfold preRaw center raw
  rw [add_mul, mul_add, add_sub_cancel_left]

theorem peel_end (P w : List (Component N)) (i : Component N) (U : Links N) :
    fused β c U (preRaw (P ++ [i]) (centers w)) =
      fused β c U (preRaw P (centers (i::w))) -
      edgePhase i w * fused β c U
        (preRaw P (deriv (Sum.inl (partner i)) (centers w))) := by
  rw [next_letter, map_sub]
  apply congrArg (fun z => fused β c U (preRaw P (centers (i :: w))) - z)
  change ((wilsonWeight β c U : ℂ) * (auxMass (charge N))⁻¹) *
      read (charge N) (charge N * dirac U) (subst second (word P) * (left i * centers w)) =
    edgePhase i w * (((wilsonWeight β c U : ℂ) * (auxMass (charge N))⁻¹) *
      read (charge N) (charge N * dirac U) (subst second (word P) *
        deriv (Sum.inl (partner i)) (centers w)))
  rw [aux_right, edgePhase, mul_left_comm]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.edgePhase
#print axioms TargetThinAnnihilator.edgePhase_norm
#print axioms TargetThinAnnihilator.next_letter
#print axioms TargetThinAnnihilator.peel_end
