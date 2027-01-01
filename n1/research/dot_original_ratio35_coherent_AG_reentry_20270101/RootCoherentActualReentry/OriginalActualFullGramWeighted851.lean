import OriginalActualFullGramEnergy851
import ActualOldNativePhysicalWindowDecayUnified432
import Mathlib.Tactic

/-! The ACTUAL full selected Gram inherits its weighted A row/column
from the literal retained physical l_r row anchored path prices.
The complete path supplier is named; no independent A norm. -/
namespace XuGap.ActualFullGramWeighted851
open Matrix XuGap.Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851
 ActualPrincipalPathPower851 ActualRowColQuadratic851 ActualPhysicalWindowDecay851
open scoped BigOperators
noncomputable section
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]
def nativeRowPath (w:Windows I G)(A:Rows G R)(a:R→G)(d:G→G→ℝ)(ρ:ℝ)(r:R)(x:G):ℝ:=
  |w.coeff A r x| * Real.exp (ρ*d (a r) x)

omit [Fintype G] [Fintype R] in
theorem nativeRowPathNonneg (w:Windows I G)(A:Rows G R)(a:R→G)(d:G→G→ℝ)(ρ:ℝ)(r:R)(x:G):
    0≤nativeRowPath w A a d ρ r x:=mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)

omit [Fintype G] in
theorem actualFullGramWeightedEntry (w:Windows I G)(A:Rows G R)(a:R→G)(d:G→G→ℝ)(ρ:ℝ)
    (hρ:0≤ρ)(hzero:∀ x,d x x=0)(htri:∀ x y r,d x y≤d (a r) x+d (a r) y)(x y:G):
    weightAbs d ρ (fullSelectedGram w A) x y≤
      (∑ r:R,nativeRowPath w A a d ρ r x*nativeRowPath w A a d ρ r y)+(if x=y then 1 else 0):=by
  let C:=∑ r:R,w.coeff A r x*w.coeff A r y
  let I0:ℝ:=if x∉w.active ∧ x=y then 1 else 0
  have hI:|I0| *Real.exp (ρ*d x y)≤(if x=y then 1 else 0):=by
    by_cases h:x=y
    · subst y
      simp [I0,hzero]
      split <;> norm_num
    · simp [I0,h]
  have hC:|C| *Real.exp (ρ*d x y)≤∑ r:R,nativeRowPath w A a d ρ r x*nativeRowPath w A a d ρ r y:=by
    calc
      _≤(∑ r:R,|w.coeff A r x*w.coeff A r y|)*Real.exp (ρ*d x y):=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_nonneg _)
      _≤_:=by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro r _
        unfold nativeRowPath
        rw [abs_mul]
        have hE:Real.exp (ρ*d x y)≤Real.exp (ρ*d (a r) x)*Real.exp (ρ*d (a r) y):=by
          rw [←Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith only [mul_le_mul_of_nonneg_left (htri x y r) hρ]
        calc
          _≤(|w.coeff A r x| * |w.coeff A r y|)*(Real.exp (ρ*d (a r) x)*Real.exp (ρ*d (a r) y)):=
            mul_le_mul_of_nonneg_left hE (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _=_:=by ring
  calc
    _=|C+I0| *Real.exp (ρ*d x y):=rfl
    _≤(|C|+|I0|)*Real.exp (ρ*d x y):=mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_nonneg _)
    _=|C| *Real.exp (ρ*d x y)+|I0| *Real.exp (ρ*d x y):=by ring
    _≤_:=add_le_add hC hI

theorem actualFullGramWeightedRows (w:Windows I G)(A:Rows G R)(a:R→G)(d:G→G→ℝ)(ρ Br Bc:ℝ)
    (hρ:0≤ρ)(hzero:∀ x,d x x=0)(htri:∀ x y r,d x y≤d (a r) x+d (a r) y)
    (hBr:0≤Br)(hr:∀ r,∑ x:G,nativeRowPath w A a d ρ r x≤Br)
    (hc:∀ x,∑ r:R,nativeRowPath w A a d ρ r x≤Bc)(x:G):
    ∑ y:G,weightAbs d ρ (fullSelectedGram w A) x y≤1+Bc*Br:=by
  calc
    _≤∑ y:G,((∑ r:R,nativeRowPath w A a d ρ r x*nativeRowPath w A a d ρ r y)+(if x=y then 1 else 0)):=
      Finset.sum_le_sum (fun y _=>actualFullGramWeightedEntry w A a d ρ hρ hzero htri x y)
    _=(∑ r:R,nativeRowPath w A a d ρ r x*(∑ y:G,nativeRowPath w A a d ρ r y))+1:=by
      rw [Finset.sum_add_distrib,Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      simp
    _≤(∑ r:R,nativeRowPath w A a d ρ r x*Br)+1:=by
      have h:(∑ r:R,nativeRowPath w A a d ρ r x*(∑ y:G,nativeRowPath w A a d ρ r y))≤
          ∑ r:R,nativeRowPath w A a d ρ r x*Br:=
        Finset.sum_le_sum (fun r _=>mul_le_mul_of_nonneg_left (hr r) (nativeRowPathNonneg w A a d ρ r x))
      linarith
    _=(∑ r:R,nativeRowPath w A a d ρ r x)*Br+1:=by rw [Finset.sum_mul]
    _≤_:=by linarith [mul_le_mul_of_nonneg_right (hc x) hBr]

theorem actualFullGramWeightedCols (w:Windows I G)(A:Rows G R)(a:R→G)(d:G→G→ℝ)(ρ Br Bc:ℝ)
    (hρ:0≤ρ)(hzero:∀ x,d x x=0)(htri:∀ x y r,d x y≤d (a r) x+d (a r) y)
    (hsymm:∀ x y,d x y=d y x)(hBr:0≤Br)
    (hr:∀ r,∑ x:G,nativeRowPath w A a d ρ r x≤Br)
    (hc:∀ x,∑ r:R,nativeRowPath w A a d ρ r x≤Bc)(y:G):
    ∑ x:G,weightAbs d ρ (fullSelectedGram w A) x y≤1+Bc*Br:=by
  have hA:=fullGramHermitian w A
  have hs:∀ x y:G,weightAbs d ρ (fullSelectedGram w A) x y=
      weightAbs d ρ (fullSelectedGram w A) y x:=by
    intro x y
    have he:=congrArg (fun M:Matrix G G ℝ=>M x y) hA
    have he':fullSelectedGram w A y x=fullSelectedGram w A x y:=by simpa [Matrix.conjTranspose_apply] using he
    unfold weightAbs
    rw [he',hsymm x y]
  simp_rw [hs _ y]
  exact actualFullGramWeightedRows w A a d ρ Br Bc hρ hzero htri hBr hr hc y

theorem actualFullGramUpperBound (w:Windows I G)(A:Rows G R)(a:R→G)(d:G→G→ℝ)(ρ Br Bc:ℝ)
    (hρ:0≤ρ)(hzero:∀ x,d x x=0)(hd:∀ x y,0≤d x y)
    (htri:∀ x y r,d x y≤d (a r) x+d (a r) y)(hsymm:∀ x y,d x y=d y x)
    (hBr:0≤Br)(hr:∀ r,∑ x:G,nativeRowPath w A a d ρ r x≤Br)
    (hc:∀ x,∑ r:R,nativeRowPath w A a d ρ r x≤Bc):
    ((1+Bc*Br)•(1:Matrix G G ℝ)-fullSelectedGram w A).PosSemidef:=by
  have hh:=actualWeightedToRowCol (fullSelectedGram w A) d ρ (1+Bc*Br) hρ hd
    (actualFullGramWeightedRows w A a d ρ Br Bc hρ hzero htri hBr hr hc)
    (actualFullGramWeightedCols w A a d ρ Br Bc hρ hzero htri hsymm hBr hr hc)
  exact (actualSymmetricRowColBounds _ _ (fullGramHermitian w A) hh.1 hh.2).1

end
end XuGap.ActualFullGramWeighted851
#print axioms XuGap.ActualFullGramWeighted851.actualFullGramWeightedEntry
#print axioms XuGap.ActualFullGramWeighted851.actualFullGramWeightedRows
#print axioms XuGap.ActualFullGramWeighted851.actualFullGramWeightedCols
#print axioms XuGap.ActualFullGramWeighted851.actualFullGramUpperBound
