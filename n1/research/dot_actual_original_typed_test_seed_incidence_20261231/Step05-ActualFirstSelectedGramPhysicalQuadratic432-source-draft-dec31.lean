import Step05ActualSelectedWeightedGramFromMixedRows432

/-! Exact selected physical mixed-row Gram Taylor coefficients.
The true structural active mask and inactive completion are fixed;
A2 is the second derivative, not the Taylor coefficient. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
open scoped BigOperators Matrix
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]

def actualFirstSelectedPhysicalL432 (w:Windows I G)(A:Rows G R):Matrix R G ℝ:=
  fun r q=>w.coeff A r q

def actualFirstGramInactive432 (w:Windows I G):Matrix G G ℝ:=
  fun i j=>if i∉w.active ∧ i=j then 1 else 0

theorem actualFirstSelectedGramPhysicalL432 (w:Windows I G)(A:Rows G R):
    fullSelectedGram w A=(actualFirstSelectedPhysicalL432 w A)ᵀ*
      actualFirstSelectedPhysicalL432 w A+actualFirstGramInactive432 w:=by
  ext i j
  simp [fullSelectedGram,actualFirstSelectedPhysicalL432,
    actualFirstGramInactive432,Matrix.mul_apply,Matrix.transpose_apply]

def actualFirstSelectedGramLinear432 (w:Windows I G)(A0 A1:Rows G R):Matrix G G ℝ:=
  let L0:=actualFirstSelectedPhysicalL432 w A0
  let L1:=actualFirstSelectedPhysicalL432 w A1
  L0ᵀ*L1+L1ᵀ*L0

def actualFirstSelectedGramSecondDerivative432
    (w:Windows I G)(A0 A1 A2:Rows G R):Matrix G G ℝ:=
  let L0:=actualFirstSelectedPhysicalL432 w A0
  let L1:=actualFirstSelectedPhysicalL432 w A1
  let L2:=actualFirstSelectedPhysicalL432 w A2
  L0ᵀ*L2+L2ᵀ*L0+2 • (L1ᵀ*L1)

/-- Exact physical entry coefficient, including both mixed rows
and two identical first derivative row insertions. -/
theorem actualFirstSelectedGramSecondDerivativeEntry432
    (w:Windows I G)(A0 A1 A2:Rows G R)(i j:G):
    actualFirstSelectedGramSecondDerivative432 w A0 A1 A2 i j=
      ∑r:R,(w.coeff A0 r i*w.coeff A2 r j+
        w.coeff A2 r i*w.coeff A0 r j+2*w.coeff A1 r i*w.coeff A1 r j):=by
  unfold actualFirstSelectedGramSecondDerivative432 actualFirstSelectedPhysicalL432
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.nsmul_apply]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp_rw [mul_assoc,←Finset.mul_sum]
  ring

/-- The physical inactive completion does not appear in either
derivative. The coefficients below are literal in the original
physical selected row inputs, not a new fitted Gram. -/
theorem actualFirstSelectedGramLinearEntry432
    (w:Windows I G)(A0 A1:Rows G R)(i j:G):
    actualFirstSelectedGramLinear432 w A0 A1 i j=
      ∑r:R,(w.coeff A0 r i*w.coeff A1 r j+
        w.coeff A1 r i*w.coeff A0 r j):=by
  simp [actualFirstSelectedGramLinear432,actualFirstSelectedPhysicalL432,
    Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_add_distrib]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSelectedGramSecondDerivativeEntry432
