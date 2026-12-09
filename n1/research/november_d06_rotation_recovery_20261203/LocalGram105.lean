import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing

/-! Exact noncommutative algebra used by the retained-score box.
No formal claim on the analytic gap, mixing or field correlation. -/
namespace LocalGram105

theorem squareVsGram {A : Type*} [Ring A] [StarRing A] (p d : A)
    (hs : star p = p) (hp : p*p=p) :
    star (d*p)*(d*p) - star (p*d*p)*(p*d*p) =
      p*star d*(1-p)*d*p := by
  simp only [star_mul, hs]
  have h : p * star d * p * p * d * p = p * star d * p * d * p := by
    calc
      _ = p * star d * (p*p) * d * p := by noncomm_ring
      _ = _ := by rw [hp]
  calc
    _ = p * star d * d * p - p * star d * p * p * d * p := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

/-- Both linear terms are required in a source variation of the Gram operator. -/
theorem gramBothTangents {A : Type*} [Ring A] [StarRing A] (d z : A) :
    star (d+z)*(d+z) - star d*d - star z*z = star z*d + star d*z := by
  rw [star_add]; noncomm_ring

/-- A word which never exits the projection has the same compressed powers. -/
theorem compressedPath {A : Type*} [Monoid A] (q p x : A) (n : ℕ)
    (hc : ∀ k ≤ n, p*(q^k*x)=q^k*x) :
    (p*q*p)^n*x=q^n*x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hc' : ∀ j ≤ k, p*(q^j*x)=q^j*x := fun j hj => hc j (Nat.le.step hj)
    calc
      (p*q*p)^(k+1)*x = (p*q*p)*((p*q*p)^k*x) := by rw [pow_succ']; simp [mul_assoc]
      _ = (p*q)*(p*(q^k*x)) := by rw [ih hc']; simp [mul_assoc]
      _ = p*(q^(k+1)*x) := by rw [hc' k le_rfl,pow_succ']; simp [mul_assoc]
      _ = q^(k+1)*x := hc (k+1) le_rfl

#print axioms squareVsGram
#print axioms gramBothTangents
#print axioms compressedPath
end LocalGram105
