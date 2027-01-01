import TargetWardExponential.Leibniz

/-! A coefficient multiplying an insertion has the parity of its marked slot. This restores the ordinary product rule for the complete marked operation even on an inhomogeneous argument. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
omit [LinearOrder J] in
def grade (i : J) (t : Finset J) : ℂ := if p i then parity p t else 1

omit [LinearOrder J] in
def signed (i : J) (F : Table J) : Table J := fun s => grade p i s * F s

omit [LinearOrder J] in
def Matches (i : J) (F : Table J) := ∀ s, F s ≠ 0 → parity p s = phase p i

theorem crossing {s t : Finset J} (d : Disjoint s t) {i : J} (e : parity p s = phase p i) :
    shuffle p s t * shuffle p t s = grade p i t := by
  rw [mul_comm]
  unfold shuffle
  conv_lhs => rhs; rw [prod_comm]
  rw [← prod_mul_distrib]
  calc
    _ = ∏ j ∈ t, (if p j then parity p s else 1) := by
      apply prod_congr rfl
      intro j h
      rw [← prod_mul_distrib]
      calc
        _ = ∏ k ∈ s, (if p j then phase p k else 1) :=
          prod_congr rfl fun k g => pair p j k (disjoint_iff_ne.mp d.symm j h k g)
        _ = _ := by cases a : p j <;> simp [parity]
    _ = _ := by
      rw [grade]
      cases a : p i
      · simp [e,phase,a]
      · simp only [e,phase,a,↓reduceIte]
        rfl

theorem crossing_single {i : J} {s : Finset J} (e : i ∉ s) :
    shuffle p {i} s * shuffle p s {i} = grade p i s :=
  crossing p (disjoint_singleton_left.mpr e) (by simp [parity])

theorem shift_across {i : J} (F : Table J) {A : Table J} (h : Matches p i A) :
    conv p A (signed p i F) = conv p F A := by
  funext s
  unfold conv
  apply sum_nbij' (s \ ·) (s \ ·)
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ b => Finset.sdiff_sdiff_eq_self (mem_powerset.mp b)
  · exact fun _ b => Finset.sdiff_sdiff_eq_self (mem_powerset.mp b)
  intro a b
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp b)]
  by_cases e : A a = 0
  · simp [e]
  have g := crossing p (disjoint_sdiff (t:=s)) (h a e)
  rw [signed,← g]
  calc
    _ = (shuffle p a (s \ a) * shuffle p a (s \ a)) *
        (shuffle p (s \ a) a * F (s \ a) * A a) := by ring
    _ = _ := by rw [invert,one_mul]

end
end TargetWardExponential

#print axioms TargetWardExponential.grade
#print axioms TargetWardExponential.signed
#print axioms TargetWardExponential.Matches
#print axioms TargetWardExponential.crossing
#print axioms TargetWardExponential.crossing_single
#print axioms TargetWardExponential.shift_across
