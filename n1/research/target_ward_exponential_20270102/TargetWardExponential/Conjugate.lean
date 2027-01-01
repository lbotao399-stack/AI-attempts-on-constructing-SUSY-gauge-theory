import TargetWardExponential.Reversal

/-! The reversed shuffle is equal to the original on contributing even blocks. This transports conjugation from the two halves of the local number to the exponential. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {R D s t a b : Finset J} {θ : J ↪ J} {u F Z : Table J}
omit [LinearOrder J] in
theorem mirror_negative (h : Reflected θ R u) : Reflected θ R (-u) :=
  fun s z => by simp [h s z]

theorem mirror_unit (θ : J ↪ J) (R : Finset J) : Reflected θ R unitTable := by
  intro s _
  simp [unitTable,apply_ite (starRingEnd ℂ)]

theorem mirror_factor (w : Mirror p θ R) (e : Pure p u) (r : Reflected θ R u)
    (h : a ⊆ R) (k : b ⊆ R) (z : Disjoint a b) :
    shuffle p (a.map θ) (b.map θ) * u (a.map θ) = conj (shuffle p a b * u a) := by
  rw [map_mul,real_shuffle,reflected_shuffle p w h k,r a h]
  by_cases l : u a = 0
  · simp [l]
  rw [even_commutes p z.symm (e a l)]

theorem mirror_power (w : Mirror p θ R) (e : Pure p u) (r : Reflected θ R u)
    (k : ℕ) : Reflected θ R (power p u k) := by
  induction k with
  | zero => exact mirror_unit _ _
  | succ k ih =>
    intro s h
    rw [power,conv,map_sum_words,conv,map_sum]
    refine sum_congr rfl fun a v => ?_
    have t : s \ a ⊆ R := sdiff_subset.trans h
    rw [← Finset.map_sdiff,mirror_factor p w e r ((mem_powerset.mp v).trans h) t disjoint_sdiff,
      ih _ t,← map_mul]

theorem mirror_poly (w : Mirror p θ R) (e : Pure p u) (r : Reflected θ R u)
    (k : ℕ) : Reflected θ R (poly p u k) := by
  induction k with
  | zero => exact mirror_unit _ _
  | succ k ih =>
    intro s h
    simp only [poly,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ih s h,
      mirror_power p w e r (k+1) s h,map_add,map_mul,invFac,map_inv₀,Complex.conj_natCast]

theorem mirror_exp [Fintype J] (w : Mirror p θ R) (e : Pure p u)
    (r : Reflected θ R u) : Reflected θ R (expTable p (-u)) :=
  mirror_poly p w (even_neg p e) (mirror_negative r) _

end
end TargetWardExponential

#print axioms TargetWardExponential.mirror_negative
#print axioms TargetWardExponential.mirror_unit
#print axioms TargetWardExponential.mirror_factor
#print axioms TargetWardExponential.mirror_power
#print axioms TargetWardExponential.mirror_poly
#print axioms TargetWardExponential.mirror_exp
