import TargetThinAnnihilator.BareKernel

/-! Count only those raw slots whose partner could be reached in the ordered suffix. This includes repeated labels. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
theorem partner_partner (i : Component N) : partner (partner i) = i := by
  have he (a : Fin 4) : mate (mate a) = a := by fin_cases a <;> rfl
  simp only [partner, he]

theorem partner_ne (i : Component N) : partner i ≠ i := by
  intro h
  have he (a : Fin 4) : mate a ≠ a := by fin_cases a <;> decide
  exact he i.2.1 (congrArg (fun j : Component N => j.2.1) h)

def countCuts : List (Component N) → List (Component N) → ℕ
  | [], _ => 0
  | i :: P, w => countCuts P w + if partner i ∈ P ++ w then 1 else 0

theorem count_snoc (P w : List (Component N)) (i : Component N) :
    countCuts (P ++ [i]) w = countCuts P (i::w) + if partner i ∈ w then 1 else 0 := by
  induction P with
  | nil => simp [countCuts]
  | cons j P ih =>
    rw [List.cons_append, countCuts, ih, countCuts, List.append_assoc, List.singleton_append]
    omega

theorem count_mono (P : List (Component N)) {v w : List (Component N)}
    (h : v.Sublist w) : countCuts P v ≤ countCuts P w := by
  induction P with
  | nil => exact le_rfl
  | cons i P ih =>
    rw [countCuts, countCuts]
    apply Nat.add_le_add ih
    split
    next he => rw [if_pos ((h.append_left P).subset he)]
    next => omega

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.partner_partner
#print axioms TargetThinAnnihilator.partner_ne
#print axioms TargetThinAnnihilator.countCuts
#print axioms TargetThinAnnihilator.count_snoc
#print axioms TargetThinAnnihilator.count_mono
