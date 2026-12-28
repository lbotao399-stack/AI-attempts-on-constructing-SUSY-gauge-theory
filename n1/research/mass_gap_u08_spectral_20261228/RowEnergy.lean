import XuGap.RowMetric

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The unscaled finite row energy

A dimension-free bound on the complex bilinear pairing, with the
adjoint on the correct side for the Hermitian pairing.
-/

variable {I : Type} [Fintype I]

def rowPower (x : Test I) := ∑ i, Complex.normSq (x i)

def rowLength (x : Test I) := Real.sqrt (rowPower x)

theorem rowPower_nn (x : Test I) : 0 ≤ rowPower x :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem rowLength_nn (x : Test I) : 0 ≤ rowLength x := Real.sqrt_nonneg _

theorem rowLength_sq (x : Test I) : rowLength x ^ 2 = rowPower x :=
  Real.sq_sqrt (rowPower_nn x)

theorem rowPower_zero : rowPower (0 : Test I) = 0 := by
  simp [rowPower]

theorem rowPower_conj (x : Test I) : rowPower (conjugated x) = rowPower x := by
  simp [rowPower,conjugated]

theorem rowLength_conj (x : Test I) : rowLength (conjugated x) = rowLength x := by
  rw [rowLength,rowPower_conj,rowLength]

theorem rowPower_inner (x : Test I) : (rowPower x : ℂ) = rowMetric x x :=
  (rowMetric_sq x).symm

theorem row_pair_bound (x y : Test I) : ‖x ⬝ᵥ y‖ ≤ rowLength x * rowLength y := by
  rw [dotProduct]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,rowLength,rowPower,Complex.normSq_eq_norm_sq]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem row_inner_bound (x y : Test I) : ‖rowMetric x y‖ ≤ rowLength x * rowLength y := by
  simpa only [rowLength_conj] using row_pair_bound x (conjugated y)

theorem conjugate_row_mul (A : Matrix I I ℂ) (x : Test I) :
    conjugated (x ᵥ* A) = star A *ᵥ conjugated x := by
  rw [← Matrix.vecMul_transpose]
  exact funext fun i => RingHom.map_vecMul conj A x i

theorem row_transport (x y : Test I) (A : Matrix I I ℂ) :
    rowMetric x (y ᵥ* A) = rowMetric (x ᵥ* star A) y := by
  rw [rowMetric,conjugate_row_mul,Matrix.dotProduct_mulVec,rowMetric]

theorem row_gram (x : Test I) (A : Matrix I I ℂ) :
    (rowPower (x ᵥ* A) : ℂ) = rowMetric (x ᵥ* (A * star A)) x := by
  rw [rowPower_inner,row_transport,Matrix.vecMul_vecMul]

theorem row_sum_metric {J : Type} (S : Finset J) (x : J → Test I) (y : Test I) :
    rowMetric (∑ i ∈ S, x i) y = ∑ i ∈ S, rowMetric (x i) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rowMetric]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    exact add_dotProduct _ _ _

theorem row_mul_sum {J : Type} (S : Finset J) (A : J → Matrix I I ℂ) (x : Test I) :
    x ᵥ* (∑ i ∈ S, A i) = ∑ i ∈ S, x ᵥ* A i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,Matrix.vecMul_add,ih]

#print axioms XuGap.OriginalMeasure.Occupied.rowPower_nn
#print axioms XuGap.OriginalMeasure.Occupied.rowLength_nn
#print axioms XuGap.OriginalMeasure.Occupied.rowLength_sq
#print axioms XuGap.OriginalMeasure.Occupied.rowPower_zero
#print axioms XuGap.OriginalMeasure.Occupied.rowPower_conj
#print axioms XuGap.OriginalMeasure.Occupied.rowLength_conj
#print axioms XuGap.OriginalMeasure.Occupied.rowPower_inner
#print axioms XuGap.OriginalMeasure.Occupied.row_pair_bound
#print axioms XuGap.OriginalMeasure.Occupied.row_inner_bound
#print axioms XuGap.OriginalMeasure.Occupied.conjugate_row_mul
#print axioms XuGap.OriginalMeasure.Occupied.row_transport
#print axioms XuGap.OriginalMeasure.Occupied.row_gram
#print axioms XuGap.OriginalMeasure.Occupied.row_sum_metric
#print axioms XuGap.OriginalMeasure.Occupied.row_mul_sum

end XuGap.OriginalMeasure.Occupied
