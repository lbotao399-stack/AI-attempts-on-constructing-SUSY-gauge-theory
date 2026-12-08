import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace StarGramAlgebra

/-- K_{2,2,2,2}: the Laplacian action is 7v+opposite(v)-sum v. -/
theorem opposite_star_constant (x : ℝ) : 7*x+x-8*x=0 := by ring

theorem opposite_star_antisym (x y s : ℝ) (hy : y = -x) (hs : s = 0) :
    7*x+y-s=6*x := by rw [hy,hs]; ring

theorem opposite_star_pair_even (x y s : ℝ) (hy : y=x) (hs : s=0) :
    7*x+y-s=8*x := by rw [hy,hs]; ring

-- Pair-even and pair-odd decomposition, with mutually orthogonal pair pieces.
theorem pair_decomp (u v : ℝ) :
    u=(u+v)/2+(u-v)/2 ∧ v=(u+v)/2-(u-v)/2 ∧
    u^2+v^2=2*((u+v)/2)^2+2*((u-v)/2)^2 := by
  constructor
  · ring
  constructor <;> ring

-- Weighted real-coordinate Cauchy; concatenate real/imaginary parts for
-- complex trace pairing. The squared weights are the actual finite inputs.
theorem weighted_pairing {ι : Type*} (s : Finset ι) (w f g : ι → ℝ) :
    (∑ i ∈ s, (w i*f i)*(w i*g i))^2 ≤
      (∑ i ∈ s, (w i*f i)^2)*(∑ i ∈ s, (w i*g i)^2) := by
  exact Finset.sum_mul_sq_le_sq_mul_sq s (fun i => w i*f i) (fun i => w i*g i)

theorem weighted_two_ab {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i*(2*a i*b i) ≤ ∑ i ∈ s, w i*((a i)^2+(b i)^2) := by
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  nlinarith [sq_nonneg (a i-b i)]

-- Works over any commutative coefficient field. This cyclic trace identity
-- is the HS² expression after inserting adjoint matrices Gd and Fd.
theorem hs_trace_cyclic {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝕜]
    (G F Gd Fd : Matrix ι ι 𝕜) :
    Matrix.trace (Gd * Fd * Gd * G * F * G) =
      Matrix.trace (Fd * Gd * G * F * G * Gd) := by
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Gd]
  simp only [Matrix.mul_assoc]

-- Generator T²=-I/4. Mixed derivatives have one inverse-oriented endpoint;
-- the two same-direction derivatives have no such minus sign.
theorem generator_cyclic {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    (T P : Matrix ι ι 𝕜) (hT : T*T = (-1/4 : 𝕜) • (1 : Matrix ι ι 𝕜)) :
    Matrix.trace (T*P*T)=(-1/4 : 𝕜)*Matrix.trace P := by
  rw [Matrix.trace_mul_comm (T*P) T, ← Matrix.mul_assoc, hT,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

theorem generator_mixed {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    (T P : Matrix ι ι 𝕜) (hT : T*T = (-1/4 : 𝕜) • (1 : Matrix ι ι 𝕜)) :
    Matrix.trace (-(T*P*T))=(1/4 : 𝕜)*Matrix.trace P := by
  rw [Matrix.trace_neg, generator_cyclic T P hT]
  ring

#print axioms opposite_star_constant
#print axioms opposite_star_antisym
#print axioms opposite_star_pair_even
#print axioms pair_decomp
#print axioms weighted_pairing
#print axioms weighted_two_ab
#print axioms hs_trace_cyclic
#print axioms generator_cyclic
#print axioms generator_mixed

end StarGramAlgebra
