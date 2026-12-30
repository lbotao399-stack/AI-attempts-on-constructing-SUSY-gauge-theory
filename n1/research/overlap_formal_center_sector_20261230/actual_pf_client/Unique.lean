import Action

/-! Uniqueness on the complete powerset, including odd subsets. -/
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Finset
namespace Actual1655
variable {I : Type} [LinearOrder I]

theorem spread_unique {M : Matrix I I ℂ} {p q : Column I}
    (vac : p ∅ = q ∅) (hp : ChargeSpread M p) (hq : ChargeSpread M q) :
    p = q := by
  funext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty : s = ∅
    · exact empty.symm ▸ vac
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
    have e : rankSign i s * p s = rankSign i s * q s := by
      rw [hp s i hi,hq s i hi]
      refine sum_congr rfl fun j _ => ?_
      rw [ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset j _) (erase_ssubset hi))]
    have h := congrArg (rankSign i s * ·) e
    rwa [← mul_assoc,← mul_assoc,sign_square,one_mul,one_mul] at h

variable [Fintype I]

theorem wave_eq {M : Matrix I I ℂ} {p : Column I}
    (sk : Mᵀ = -M) (vac : p ∅ = 1) (spread : ChargeSpread M p) :
    p = exponential M :=
  spread_unique (vac.trans (exp_vac M).symm) spread (exp_spread M sk)

theorem odd_zeros {M : Matrix I I ℂ} {p : Column I}
    (sk : Mᵀ = -M) (vac : p ∅ = 1) (spread : ChargeSpread M p)
    (s : Finset I) (odd : s.card % 2 = 1) : p s = 0 := by
  rw [wave_eq sk vac spread,exponential,Finset.sum_apply]
  exact sum_eq_zero fun k _ => by rw [part,Pi.smul_apply,homogeneous M _ _ (by omega),smul_zero]

theorem odd_rows {M : Matrix I I ℂ} {p : Column I}
    (sk : Mᵀ = -M) (vac : p ∅ = 1) (spread : ChargeSpread M p)
    (left : Bool) (rs : List (I → ℂ)) (s : Finset I)
    (bad : s.card % 2 ≠ rs.length % 2 ∨ s.card < rs.length) :
    cofactor left p rs s = 0 := by
  induction rs generalizing s with
  | nil => exact odd_zeros sk vac spread s (by simp only [List.length_nil] at bad; omega)
  | cons r rs ih =>
    have e (j : I) (hj : j ∈ s) : cofactor left p rs (s.erase j) = 0 := by
      apply ih
      rw [card_erase_of_mem hj]
      rw [List.length_cons] at bad
      have := Finset.card_pos.mpr ⟨j,hj⟩
      omega
    rw [cofactor,Finset.sum_eq_zero fun j hj => by rw [e j hj,mul_zero,mul_zero]]
    simp [Majorana1655.signed]
#print axioms spread_unique
#print axioms wave_eq
#print axioms odd_zeros
#print axioms odd_rows
end Actual1655
