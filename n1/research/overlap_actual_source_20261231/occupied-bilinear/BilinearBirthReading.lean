import ActualPairContact

/-! The explicit two-dimensional bare charged coefficient block, with color
contraction already fixed by the actual target. This is NOT the multiscale
physical reading P_w: it proves the exact algebraic rank/quarter degree at
birth, without inventing an analytic inverse estimate. -/
namespace Step17Source.Occupied
open Paper Matrix Complex Step17Source.Bilinear
noncomputable section

abbrev SpinMatrix := Matrix (Fin 4) (Fin 4) ℂ

def chiralCoeff (u : Bool) : SpinMatrix := originalCharge * chiralProjector u

/-- The actual original charge matrix on each chiral spin block. -/
theorem chiralCoeff_entries (u : Bool) : chiralCoeff u =
    !![0,(if u then -1 else 0 : ℂ),0,0;
       (if u then 1 else 0 : ℂ),0,0,0;
       0,0,0,(if u then 0 else 1 : ℂ);
       0,0,(if u then 0 else -1 : ℂ),0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases u <;>
    simp [chiralCoeff, originalCharge, chiralProjector, Paper.gammaFive,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num

/-- An exact two-direction coefficient reading, not a claim about interacting
band/scale readout. The signs are fixed by the C_o convention. -/
def chiralBirthReading (A : SpinMatrix) : Bool → ℂ :=
  fun u => if u then -(A 0 1) else A 2 3

def chiralCombination (b : Bool → ℂ) : SpinMatrix := ∑ u : Bool, b u • chiralCoeff u

theorem chiralBirth_leftInverse (b : Bool → ℂ) : chiralBirthReading (chiralCombination b) = b := by
  funext u
  have h : chiralCombination b = b false • chiralCoeff false + b true • chiralCoeff true := by
    rw [chiralCombination, Fintype.sum_bool, add_comm]
  rw [h]
  cases u <;> simp [chiralBirthReading, chiralCoeff_entries]

/-- Both actual chiral directions are independent. No one-dimensional
normalization or scalar subtraction can collapse this bare pair. -/
theorem chiralCombination_injective : Function.Injective chiralCombination :=
  Function.LeftInverse.injective chiralBirth_leftInverse

/-- Literal spin-only quarter rotation exp(iπΓ/2). -/
def spinQuarter : SpinMatrix := Matrix.diagonal fun α => if α.val < 2 then I else -I

/-- Corrected source has the charged underlying two-spinor coefficient, with
quarter phase −1 on both chiral singlets. This is a statement about the
centered source coefficient; the raw λ polynomial including -6 alone is
not an eigenvector of the naive raw-λ quarter substitution. -/
theorem chiralCoeff_quarter (u : Bool) :
    spinQuarterᵀ * chiralCoeff u * spinQuarter = -chiralCoeff u := by
  ext i j
  unfold spinQuarter
  rw [diagonal_transpose, mul_diagonal, diagonal_mul, chiralCoeff_entries]
  fin_cases i <;> fin_cases j <;> cases u <;> simp [I_mul_I]

#print axioms chiralCoeff_entries
#print axioms chiralBirth_leftInverse
#print axioms chiralCombination_injective
#print axioms chiralCoeff_quarter
end
end Step17Source.Occupied
