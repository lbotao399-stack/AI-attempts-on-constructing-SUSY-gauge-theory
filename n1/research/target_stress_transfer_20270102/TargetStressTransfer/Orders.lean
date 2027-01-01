import TargetStressTransfer.Blocks

/-! Arbitrary fixed order for separated windows. The cost depends on the true distance between the two bands. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
def rise (A : Op) (n : ℕ) (X : Op) := (changeBy A)^[n] X

omit [CompleteSpace H] in
theorem rise_succ (A : Op) (n : ℕ) (X : Op) :
    rise A (n+1) X = rise A n (changeBy A X) := Function.iterate_succ_apply _ n _

theorem separated (sp : U.SpectrumIn forwardCone)
    {u v F : ℝ} (p : 0 < u) (q : u < v) (r : v ≤ F) (n : ℕ)
    {X : Op} (l : band U F * X = X) (s : X * band U F = X) :
    (v-u)^n * ‖band U u * X * (1 - band U v)‖ ≤ ‖rise (momentum U F 0) n X‖ ∧
    (v-u)^n * ‖(1 - band U v) * X * band U u‖ ≤ ‖rise (momentum U F 0) n X‖ := by
  induction n generalizing X with
  | zero =>
    rw [pow_zero,one_mul,one_mul]
    exact ⟨(norm_cut_right (outside U v)).trans (norm_cut_left ((windows U).bound u p)),
      (norm_cut_right ((windows U).bound u p)).trans (norm_cut_left (outside U v))⟩
  | succ n ih =>
    let A := momentum U F 0
    have c : band U F * A = A * band U F := band_momentum U _ _ _
    have l' : band U F * changeBy A X = changeBy A X := by
      rw [changeBy,mul_sub,← mul_assoc, c,mul_assoc, l,← mul_assoc,l]
    have s' : changeBy A X * band U F = changeBy A X := by
      rw [changeBy,sub_mul,mul_assoc, s,mul_assoc, ← c,← mul_assoc,s]
    obtain ⟨h,k⟩ := ih l' s'
    rw [pow_succ,mul_assoc,mul_assoc _ (v-u), rise_succ]
    have b := pow_nonneg (sub_nonneg.mpr q.le) n
    exact ⟨(mul_le_mul_of_nonneg_left (inner_step U sp p q r s) b).trans h,
      (mul_le_mul_of_nonneg_left (outer_step U sp p q r l) b).trans k⟩

omit [CompleteSpace H] in
theorem both {P A : Op} (h : P * A * P = A) (i : P * P = P) :
    P * A = A ∧ A * P = A := by
  constructor
  · calc
      _ = P * (P * A * P) := by rw [h]
      _ = A := by rw [← mul_assoc,← mul_assoc,i,h]
  · calc
      _ = P * A * P * P := by rw [h]
      _ = A := by rw [mul_assoc,i,h]

end
end TargetStressTransfer

#print axioms TargetStressTransfer.rise
#print axioms TargetStressTransfer.rise_succ
#print axioms TargetStressTransfer.separated
#print axioms TargetStressTransfer.both
