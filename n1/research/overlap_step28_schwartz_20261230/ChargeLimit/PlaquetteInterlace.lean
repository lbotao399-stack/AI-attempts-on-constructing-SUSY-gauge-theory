import ChargeLimit.PlaquetteCongruence

/-! Two arbitrary complex six-component rows parametrize a chiral
row. A sign on the second spin cancels the sign of the Weyl block. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}


variable {ι : Type}

def interlace (s : Bool) (U V : Matrix ι Face ℂ) : Matrix ι Mode ℂ :=
  Matrix.of fun i m => if m.2 = 0 then U i m.1 else if s then V i m.1 else -V i m.1

def overlapBlock (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) :=
  Complex.ofRealHom.mapMatrix (block N β c)

lemma interlace_inner (s : Bool) (U V : Matrix ι Face ℂ) (i j : ι)
    (G : Matrix Face Face ℝ) (p q : Face) :
    (∑ a : Fin 2, ∑ b : Fin 2,
      interlace s U V i (p,a) * interlace s U V j (q,b) *
        chiralize s G (p,a) (q,b)) =
      U i p * (G p q : ℂ) * V j q - V i p * (G p q : ℂ) * U j q := by
  cases s <;> simp [Fin.sum_univ_two,interlace,chiralize_apply,omega,spin,chargeConj] <;> ring

lemma interlace_sum (s : Bool) (U V : Matrix ι Face ℂ) (i j : ι)
    (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) :
    transported N β c s (interlace s U V) i j =
      ∑ p, ∑ q, (U i p * overlapBlock N β c p q * V j q -
        V i p * overlapBlock N β c p q * U j q) := by
  rw [transported_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => interlace_inner s U V i j _ p q

lemma sandwich (U V : Matrix ι Face ℂ) (G : Matrix Face Face ℂ) (i j : ι) :
    (U * G * Vᵀ) i j = ∑ p, ∑ q, U i p * G p q * V j q := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem interlace_form (s : Bool) (U V : Matrix ι Face ℂ)
    (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) :
    transported N β c s (interlace s U V) =
      U * overlapBlock N β c * Vᵀ - (U * overlapBlock N β c * Vᵀ)ᵀ := by
  have ht : (overlapBlock N β c)ᵀ = overlapBlock N β c := by
    ext i j : 1
    exact congrArg Complex.ofReal (gram_symm β c (0,i) (0,j)).symm
  rw [Matrix.transpose_mul,Matrix.transpose_mul,transpose_transpose,ht,← Matrix.mul_assoc]
  ext i j : 1
  rw [interlace_sum,Matrix.sub_apply,sandwich,sandwich]
  simp only [Finset.sum_sub_distrib]

end ChargeLimit.Plaquette
