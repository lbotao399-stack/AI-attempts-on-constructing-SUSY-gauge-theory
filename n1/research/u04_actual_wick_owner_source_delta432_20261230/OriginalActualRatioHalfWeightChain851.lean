import OriginalActualPrincipalPathPower851
import OriginalActualRowColQuadratic851
import OriginalActualNativeInverseShell851
import Mathlib.Tactic

/-! Primary (10.25) actual ordered *absolute* half-coefficient price.
A true exponentially small weighted E row is turned into a square-root
row by the actual physical shell sum, before forming any ordered chain.
The terminal A factors and repeated indices remain in the positive
record, not a square root of the signed matrix product. -/
namespace XuGap.ActualRatioHalfWeightChain851
open Matrix ActualPrincipalPathPower851 ActualRowColQuadratic851
open scoped BigOperators
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]

def halfWeight (d:G→G→ℝ)(ρ:ℝ)(A:Matrix G G ℝ):Matrix G G ℝ:=
  fun i j=>Real.sqrt |A i j| * Real.exp (ρ*d i j)

omit [Fintype G] [DecidableEq G] in
theorem halfWeight_nonneg (d:G→G→ℝ)(ρ:ℝ)(A:Matrix G G ℝ)(i j:G):0≤halfWeight d ρ A i j:=by
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)

omit [DecidableEq G] in
theorem actualHalfWeightEntry (d:G→G→ℝ)(ρ ε:ℝ)(A:Matrix G G ℝ)
    (hε:0≤ε)(hr:∀ i,∑ j:G,weightAbs d (4*ρ) A i j≤ε)(i j:G):
    halfWeight d ρ A i j≤Real.sqrt ε*Real.exp (-ρ*d i j):=by
  have hsingle:weightAbs d (4*ρ) A i j≤ε:=
    (Finset.single_le_sum (fun q _=>weightAbsNonneg d (4*ρ) A i q) (Finset.mem_univ j)).trans (hr i)
  have hprod: |A i j| *(Real.exp ((2*ρ)*d i j))^2≤ε:=by
    convert hsingle using 1
    unfold weightAbs
    rw [pow_two,←Real.exp_add]
    congr 2
    ring
  have hp:0≤Real.sqrt |A i j| * Real.exp ((2*ρ)*d i j):=by positivity
  have hs:Real.sqrt |A i j| * Real.exp ((2*ρ)*d i j)≤Real.sqrt ε:=by
    have hsq:(Real.sqrt |A i j| * Real.exp ((2*ρ)*d i j))^2≤(Real.sqrt ε)^2:=by
      rw [mul_pow,Real.sq_sqrt (abs_nonneg _),Real.sq_sqrt hε]
      exact hprod
    nlinarith only [hsq,hp,Real.sqrt_nonneg ε]
  have hh:=mul_le_mul_of_nonneg_right hs (Real.exp_nonneg (-ρ*d i j))
  calc
    halfWeight d ρ A i j=(Real.sqrt |A i j| *Real.exp ((2*ρ)*d i j))*Real.exp (-ρ*d i j):=by
      unfold halfWeight
      rw [mul_assoc,←Real.exp_add]
      congr 2
      ring
    _≤_:=hh

omit [DecidableEq G] in
theorem actualHalfWeightRows (d:G→G→ℝ)(ρ ε S:ℝ)(A:Matrix G G ℝ)
    (hε:0≤ε)(hr:∀ i,∑ j:G,weightAbs d (4*ρ) A i j≤ε)
    (hS:∀ i,∑ j:G,Real.exp (-ρ*d i j)≤S):
    rowCap (halfWeight d ρ A) (Real.sqrt ε*S):=by
  intro i
  calc
    _=∑ j:G,halfWeight d ρ A i j:=by
      apply Finset.sum_congr rfl
      intro j _
      exact abs_of_nonneg (halfWeight_nonneg d ρ A i j)
    _≤∑ j:G,Real.sqrt ε*Real.exp (-ρ*d i j):=
      Finset.sum_le_sum (fun j _=>actualHalfWeightEntry d ρ ε A hε hr i j)
    _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hS i) (Real.sqrt_nonneg _)

def actualHalfChainRows (E A:Matrix G G ℝ):ℕ→G→ℝ
  | 0,i => ∑ j:G,A i j
  | k+1,i => ∑ j:G,E i j*actualHalfChainRows E A k j

omit [DecidableEq G] in
theorem actualHalfChainRowsBound (E A:Matrix G G ℝ)(e a:ℝ)(he:0≤e)(ha:0≤a)
    (hE0:∀ i j,0≤E i j)(hA0:∀ i j,0≤A i j)
    (hEr:rowCap E e)(hAr:rowCap A a):
    ∀ k i,actualHalfChainRows E A k i≤e^k*a:=by
  intro k
  induction k with
  | zero =>
      intro i
      simpa [actualHalfChainRows,show ∀ j:G,|A i j|=A i j from fun j=>abs_of_nonneg (hA0 i j)] using hAr i
  | succ k ih =>
      intro i
      unfold actualHalfChainRows
      calc
        _≤∑ j:G,E i j*(e^k*a):=Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (ih j) (hE0 i j))
        _=(∑ j:G,E i j)*(e^k*a):=by rw [Finset.sum_mul]
        _≤e*(e^k*a):=mul_le_mul_of_nonneg_right
          (by simpa [show ∀ j:G,|E i j|=E i j from fun j=>abs_of_nonneg (hE0 i j)] using hEr i) (by positivity)
        _=e^(k+1)*a:=by rw [pow_succ]; ring
end
end XuGap.ActualRatioHalfWeightChain851
#print axioms XuGap.ActualRatioHalfWeightChain851.halfWeight_nonneg
#print axioms XuGap.ActualRatioHalfWeightChain851.actualHalfWeightEntry
#print axioms XuGap.ActualRatioHalfWeightChain851.actualHalfWeightRows
#print axioms XuGap.ActualRatioHalfWeightChain851.actualHalfChainRowsBound
