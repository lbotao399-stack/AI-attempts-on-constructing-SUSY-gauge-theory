Exact strict v4.32 trust-zero warningsAsError exit0, two standard-axiom reports. Rectangular real Q plus coarse/fine skew charge and actual spin intertwiner imply symmetric Q†Q, commutation with fine C, skew C(D+Q†Q) from actual CD skew. Actual author blockGluino_spin, adjoint_real, charge_overlap/charge_transpose supply mathematical exact premises; native binding to actual Transport still separate. Source and log:
78ff8b7c59a0347258d1b720d6d79bccdd8b3f2075e692b08feff87abc096964  t06-uv20/donor/Step08RectangularMajoranaSkew.lean
9edda0b9c36de5522b894045b2b291ffdbb2976f683e465b4bb8dd9fcebdccd7  t06-uv20/donor/Step08RectangularMajoranaSkew.olean
e39fc3d2ca9113e4b033a6eae33c1d6173cd17e405d81dbca406b7e8e168e19e  t06-uv20/donor/step08-rectangular-majorana-skew-replay.log
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic
namespace Paper
open Matrix
noncomputable section
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Actual real rectangular spin-preserving block: its Gram commutes with
the fine charge-conjugation matrix and contributes a skew Majorana term. -/
theorem real_rectangular_majorana_gram
    (Q : Matrix m n ℂ) (Cf : Matrix n n ℂ) (Cc : Matrix m m ℂ)
    (hf : Cfᵀ = -Cf) (hc : Ccᵀ = -Cc)
    (hQ : ∀ i j, star (Q i j)=Q i j)
    (hspin : Cc*Q=Q*Cf) :
    (Qᴴ*Q)ᵀ=Qᴴ*Q ∧ Cf*(Qᴴ*Q)=(Qᴴ*Q)*Cf ∧
      (Cf*(Qᴴ*Q))ᵀ=-(Cf*(Qᴴ*Q)) := by
  have hreal : Qᴴ=Qᵀ := by ext i j; exact hQ j i
  have htrans : Qᵀ*Cc=Cf*Qᵀ := by
    have ht := congrArg Matrix.transpose hspin
    rw [transpose_mul, transpose_mul, hf,hc, Matrix.mul_neg,Matrix.neg_mul] at ht
    exact neg_injective ht
  have hs : (Qᴴ*Q)ᵀ=Qᴴ*Q := by rw [hreal,transpose_mul,transpose_transpose]
  have hcomm : Cf*(Qᴴ*Q)=(Qᴴ*Q)*Cf := by
    rw [hreal,← Matrix.mul_assoc,← htrans,Matrix.mul_assoc,hspin,← Matrix.mul_assoc]
  refine ⟨hs,hcomm,?_⟩
  rw [transpose_mul,hs,hf,mul_neg,← hcomm]

/-- Adding the true real Gram preserves the genuine Majorana skew relation. -/
theorem real_rectangular_majorana_fluctuation
    (D : Matrix n n ℂ) (Q : Matrix m n ℂ) (Cf : Matrix n n ℂ) (Cc : Matrix m m ℂ)
    (hf : Cfᵀ = -Cf) (hc : Ccᵀ = -Cc)
    (hQ : ∀ i j, star (Q i j)=Q i j)
    (hspin : Cc*Q=Q*Cf) (hD : (Cf*D)ᵀ=-(Cf*D)) :
    (Cf*(D+Qᴴ*Q))ᵀ=-(Cf*(D+Qᴴ*Q)) := by
  have h := (real_rectangular_majorana_gram Q Cf Cc hf hc hQ hspin).2.2
  rw [mul_add,transpose_add,hD,h,neg_add]

#print axioms real_rectangular_majorana_gram
#print axioms real_rectangular_majorana_fluctuation
end
end Paper
'Paper.real_rectangular_majorana_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.real_rectangular_majorana_fluctuation' depends on axioms: [propext, Classical.choice, Quot.sound]
