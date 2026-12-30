import TwistedVacuum.Occupation
import TwistedVacuum.EmptyProduct

/-! Basic CAR identities for unpacking the microscopic pair orientation. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem square_zero (p : Bool) (i : Q) : act p i * act p i = 0 := by
  have h := act_same p p i
  rw [if_neg (not_not_intro rfl)] at h
  ext r s
  have hv := congrArg (fun M => M r s) h
  simp only [Matrix.add_apply,Matrix.zero_apply] at hv ⊢
  linear_combination (1 / 2 : ℂ) * hv

theorem anti (p q : Bool) (i j : Q) (h : p = q ∨ i ≠ j) :
    act p i * act q j = -(act q j * act p i) := by
  apply eq_neg_of_add_eq_zero_left
  by_cases hij : i = j
  · subst j
    rw [act_same,if_neg (not_not_intro (h.resolve_right (not_not_intro rfl)))]
  exact act_other _ _ hij

def twoActs (p : Bool) (i j : Q) := act p i * act p j

theorem commutes_two (p q : Bool) (i j k : Q) (h₁ : p = q ∨ i ≠ j)
    (h₂ : p = q ∨ i ≠ k) : Commute (act p i) (twoActs q j k) := by
  show act p i * (act q j * act q k) = act q j * act q k * act p i
  rw [← mul_assoc,anti p q i j h₁,neg_mul,mul_assoc,anti p q i k h₂,mul_neg,neg_neg,
    mul_assoc]

theorem two_same (p : Bool) (i j k l : Q) :
    Commute (twoActs p i j) (twoActs p k l) :=
  (commutes_two p p i k l (.inl rfl) (.inl rfl)).mul_left
    (commutes_two p p j k l (.inl rfl) (.inl rfl))

theorem two_nil (p : Bool) (i j : Q) : twoActs p i j * twoActs p i j = 0 := by
  unfold twoActs
  rw [← mul_assoc,mul_assoc _ (act p j),anti p p j i (.inl rfl),
    mul_neg,← mul_assoc,square_zero,zero_mul,neg_zero,zero_mul]

theorem two_star (p : Bool) {i j : Q} :
    (twoActs p i j)ᴴ = -twoActs (!p) i j := by
  rw [twoActs,Matrix.conjTranspose_mul,act_star,act_star]
  exact anti _ _ _ _ (.inl rfl)

#print axioms TwistedVacuum.square_zero
#print axioms TwistedVacuum.anti
#print axioms TwistedVacuum.twoActs
#print axioms TwistedVacuum.commutes_two
#print axioms TwistedVacuum.two_same
#print axioms TwistedVacuum.two_nil
#print axioms TwistedVacuum.two_star

end TwistedVacuum
end
