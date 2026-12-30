import TwistedVacuum.Drift
import TwistedVacuum.Scalar
import TwistedVacuum.Sign

/-! Identification of the signed evolution at the comparison time u. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable {J : Type} [Fintype J]
variable {Z : Type}

def localDrift (H : Z → Mat Q) (u : ℝ) (x : Z) : Carrier Q := u • many (H x)

def scatter (v : J → Q → ℂ) (u : ℝ) (l : Bool × J) (_ : Z) : Carrier Q :=
  Real.sqrt u • emit l.1 (v l.2)

def doubledSign (s : J → ℝ) (l : Bool × J) := s l.2

theorem scatter_sum {u : ℝ} (hu : 0 ≤ u) (v : J → Q → ℂ) (s : J → ℝ) (x y : Z)
    (X : Carrier Q) :
    (∑ l, doubledSign s l • both (scatter v u l x) (scatter v u l y) X) =
    u • ((∑ j, s j • both (emit true (v j)) (emit true (v j)) X) +
      ∑ j, s j • both (emit false (v j)) (emit false (v j)) X) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,scatter,doubledSign,both_scale,
    Real.mul_self_sqrt hu,ContinuousLinearMap.smul_apply,smul_add,Finset.smul_sum]
  simp only [smul_comm _ u]

theorem scatter_eq {u : ℝ} (hu : 0 ≤ u) (r : State Q)
    (H : Z → Mat Q) (v : J → Q → ℂ) (s : J → ℝ) (x y : Z)
    (ht : Matrix.trace (H y) = 0) (hh : star (H y) = H y) (X : Carrier Q) :
    (u • quantize (twoSides r) (packed (H x) (H y) s v)) X =
      signed (localDrift H u) (scatter v u) (doubledSign s) x y X := by
  simp only [signed,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply]
  rw [decompose r _ _ _ _ ht,scatter_sum hu]
  simp only [localDrift,both_apply,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,
    star_trivial,many_star (H y) hh,smul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm]

theorem scatter_heat {u : ℝ} (hu : 0 ≤ u) (r : State Q)
    (H : Z → Mat Q) (v : J → Q → ℂ) (s : J → ℝ) (x y : Z)
    (ht : Matrix.trace (H y) = 0) (hh : star (H y) = H y) (X : Carrier Q) :
    exponential (u • quantize (twoSides r) (packed (H x) (H y) s v)) X =
      exponential (signed (localDrift H u) (scatter v u) (doubledSign s) x y) X :=
  compare_exp _ _ (scatter_eq hu r H v s x y ht hh) X

#print axioms TwistedVacuum.localDrift
#print axioms TwistedVacuum.scatter
#print axioms TwistedVacuum.doubledSign
#print axioms TwistedVacuum.scatter_sum
#print axioms TwistedVacuum.scatter_eq
#print axioms TwistedVacuum.scatter_heat

end TwistedVacuum
end
