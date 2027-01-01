import ActualOldColumnLowerResidualOrderedInverse432
import ActualOldPhysicalPolynomialBranchCharge432

/-! Original Columns (6): actual field/profile coefficient roster
and original matrix blocks M_s^{(w;w',π(α−γ))}. This defines the
matrix by its literal ordered profile term formula. The diagonal
phase keeps the field charge and does not act on the profile.
All derivative/profile coefficients are scalar. -/
noncomputable section
open scoped BigOperators
namespace WeightTurn
variable {K T:Type*}[Fintype K][Fintype T]
variable (charge:K→ZMod 4)

/-- Each actual numerical summand of (6) retains its original
input/output profile pair and its original M block coordinate.
Terms not permitted by the true profile order are zero. -/
def actualOldColumnProfileEntry432
    (permitted:K→K→T→Prop)[∀j i t,Decidable (permitted j i t)]
    (scale:K→K→T→ℂ)(M:K→K→T→ℂ)(j i:K):ℂ:=
  ∑t:T,if permitted j i t then scale j i t*M j i t else 0

theorem actualOldColumnProfileEntryCharge432
    (permitted:K→K→T→Prop)[∀j i t,Decidable (permitted j i t)]
    (scale:K→K→T→ℂ)(M:K→K→T→ℂ)
    (hM:∀j i t,permitted j i t→M j i t≠0→charge j=charge i)
    (j i:K)(h:actualOldColumnProfileEntry432 permitted scale M j i≠0):
    charge j=charge i:=by
  by_contra hn
  apply h
  unfold actualOldColumnProfileEntry432
  apply Finset.sum_eq_zero
  intro t _
  split
  · next ht=>
    have hz:M j i t=0:=by
      by_contra hm;exact hn (hM j i t ht hm)
    simp [hz]
  · rfl

theorem actualOldColumnFullProfileQuarter432
    (permitted:K→K→T→Prop)[∀j i t,Decidable (permitted j i t)]
    (scale:K→K→T→ℂ)(M:K→K→T→ℂ)
    (hM:∀j i t,permitted j i t→M j i t≠0→charge j=charge i)
    (B:(K→ℂ)≃ₗ[ℂ](K→ℂ))
    (hB:∀v j,B v j=∑i,actualOldColumnProfileEntry432 permitted scale M j i*v i)
    (v:K→ℂ):
    B (fun i=>OrderedIndex.actualOldQuarterCharacter432 (charge i)*v i)=
      fun j=>OrderedIndex.actualOldQuarterCharacter432 (charge j)*B v j:=by
  classical
  funext j
  rw [hB,hB,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:actualOldColumnProfileEntry432 permitted scale M j i=0
  · simp [h]
  · rw [actualOldColumnProfileEntryCharge432 charge permitted scale M hM j i h]
    ring

end WeightTurn
