import TargetReconstruction.Bare.Angle

/-! Balanced ternary addresses for signed steps. Every nonempty digit is nonzero. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

abbrev Axis := Fin 4 × Bool
abbrev Path := List Axis

def disp (a : Axis) : Point := Pi.single a.1 (if a.2 then -1 else 1)

def address : Path → Point
  | [] => 0
  | a :: w => disp a + (3 : ℤ) • address w

theorem head_digit (a : Axis) : disp a a.1 = if a.2 then -1 else 1 := by
  simp [disp]

theorem not_base (a : Axis) (w : Path) : address (a :: w) ≠ 0 := by
  intro h
  have e := congrFun h a.1
  simp only [address, Pi.add_apply, head_digit, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at e
  split at e <;> omega

theorem decode_head {a b : Axis} {u v : Path}
    (h : address (a :: u) = address (b :: v)) : a = b := by
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  have e := congrFun h i
  simp only [address, Pi.add_apply, disp, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply] at e
  by_cases eij : i = j
  · subst j
    cases p <;> cases q <;> simp at e ⊢ <;> omega
  · simp [eij] at e
    split at e <;> omega

theorem address_injective : Function.Injective address := by
  intro u
  induction u with
  | nil =>
    rintro (_ | ⟨b,v⟩) h
    · rfl
    · exact (not_base b v h.symm).elim
  | cons a u ih =>
    rintro (_ | ⟨b,v⟩) h
    · exact (not_base a u h).elim
    · obtain rfl := decode_head h
      congr 1
      apply ih
      funext i
      have e := congrFun h i
      simp only [address, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
      omega

end
end TargetBareDifferences

#print axioms TargetBareDifferences.Axis
#print axioms TargetBareDifferences.Path
#print axioms TargetBareDifferences.disp
#print axioms TargetBareDifferences.address
#print axioms TargetBareDifferences.head_digit
#print axioms TargetBareDifferences.not_base
#print axioms TargetBareDifferences.decode_head
#print axioms TargetBareDifferences.address_injective
