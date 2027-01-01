import TargetWardExponential.Deletion

/-! The complete reflected Gram matrix changes by a congruence. Applying the reverse substitution proves equivalence of reflection positivity. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {R D s t a b : Finset J} {θ : J ↪ J} {u F Z : Table J}
open scoped ComplexOrder
abbrev Family (R : Finset J) := ↥(R.powerset)
def kernel (θ : J ↪ J) (R : Finset J) (Z : Table J) :
    Matrix (Family R) (Family R) ℂ := fun s t => Z (s.val.map θ ∪ t.val)

def triangular (R : Finset J) (F : Table J) : Matrix (Family R) (Family R) ℂ :=
  fun c s => coefficient p F s.val c.val

theorem quadratic [Fintype J] (w : Mirror p θ R) (hu : Pure p u)
    (z : u ∅ = 0) (q : Separate (R.map θ) u) (r : Reflected θ R u) (Z : Table J) :
    kernel θ R (changeBy p u Z) =
      (triangular p R (expTable p (-u))).conjTranspose * kernel θ R Z *
        triangular p R (expTable p (-u)) := by
  ext s t
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,mul_sum]
  rw [show kernel θ R (changeBy p u Z) s t = _ from
    change_components p w hu z q r (mem_powerset.mp s.property)
      (mem_powerset.mp t.property) Z]
  let F := expTable p (-u)
  rw [← Finset.sum_coe_sort R.powerset (fun c =>
    ∑ e ∈ R.powerset, conj (coefficient p F s.val c) *
      coefficient p F t.val e * Z (c.map θ ∪ e))]
  refine sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_coe_sort R.powerset (fun e =>
    conj (coefficient p F s.val c.val) * coefficient p F t.val e * Z (c.val.map θ ∪ e))]
  refine sum_congr rfl fun e _ => ?_
  simp only [triangular,kernel,F]
  ring

theorem reflection_iff [Fintype J] (w : Mirror p θ R) (hu : Pure p u)
    (z : u ∅ = 0) (q : Separate (R.map θ) u) (r : Reflected θ R u) (Z : Table J) :
    (kernel θ R (changeBy p u Z)).PosSemidef ↔ (kernel θ R Z).PosSemidef := by
  constructor
  · intro h
    have v := quadratic p w (even_neg p hu) (by simp [z])
      (fun s k => by simp [q s k]) (mirror_negative r) (changeBy p u Z)
    rw [restored p Z z hu] at v
    rw [v]
    exact h.conjTranspose_mul_mul_same _
  · intro h
    rw [quadratic p w hu z q r]
    exact h.conjTranspose_mul_mul_same _

end
end TargetWardExponential

#print axioms TargetWardExponential.Family
#print axioms TargetWardExponential.kernel
#print axioms TargetWardExponential.triangular
#print axioms TargetWardExponential.quadratic
#print axioms TargetWardExponential.reflection_iff
