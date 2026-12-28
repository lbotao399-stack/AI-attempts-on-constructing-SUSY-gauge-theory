import XuGap.SpinPaths
import XuGap.SpinLadder

/-!
# Only the undotted spin factor contributes to the left generator
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {m n : ℕ} {u d a : WeylPair}

def spinDifferential (m : ℕ) (u a : WeylPair) (i : Fin (m+1)) :=
  (((m:ℂ)-i.val) * u 0 ^ (m-i.val-1) * a 0) * u 1 ^ i.val +
  u 0 ^ (m-i.val) * (i.val * u 1 ^ (i.val-1) * a 1)

theorem SpinPath.left_power (L : SpinPath) (u : WeylPair) (i : Fin (m+1)) :
    LeftSlope (fun z => spinPower m (L.mat z u) i) (spinDifferential m u (L.vel u) i) := by
  have h := ((LeftSlope.of_deriv (L.rate u 0)).pow (m-i.val)).mul
    ((LeftSlope.of_deriv (L.rate u 1)).pow i.val)
  rw [Nat.cast_sub (by omega : i.val ≤ m),L.start] at h
  exact h

theorem SpinPath.right_power (L : SpinPath) (d : WeylPair) (i : Fin (n+1)) :
    LeftSlope (fun z => spinPower n (dottedMap (L.mat z) d) i) 0 := by
  have h := ((L.dotted_rate d 0).pow (n-i.val)).mul ((L.dotted_rate d 1).pow i.val)
  simp only [mul_zero,zero_mul,add_zero] at h
  exact h

theorem SpinPath.paired (L : SpinPath) (u d : WeylPair) (i : Fin (m+1) × Fin (n+1)) :
    LeftSlope (fun z => spinPairPower m n (L.mat z u) (dottedMap (L.mat z) d) i)
      (spinDifferential m u (L.vel u) i.1 * spinPower n d i.2) := by
  have h := (L.left_power u i.1).mul (L.right_power d i.2)
  simp only [L.dotted_zero,mul_zero,add_zero] at h
  exact h

#print axioms XuGap.SpinPath.left_power
#print axioms XuGap.SpinPath.right_power
#print axioms XuGap.SpinPath.paired

end XuGap
