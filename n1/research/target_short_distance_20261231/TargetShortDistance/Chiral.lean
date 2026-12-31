import TargetShortDistance.AxisSpace
import Step22AuthorSpinKernelMinimal

/-! Chiral coefficients of Paper.latticeField, including their opposite signs. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

open Matrix

def chiral (a : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  chargeConj * ((1/2:ℂ) • (1 + (if a then 1 else -1 : ℂ) • gammaFive))

def firstSpin (a : Bool) : Fin 4 := if a then 0 else 2
def nextSpin (a : Bool) : Fin 4 := if a then 1 else 3
def chirality (a : Bool) : ℂ := if a then 1 else -1

set_option simprocs false in
theorem chiral_entry (a : Bool) (i j : Fin 4) :
    chiral a i j = chirality a * ((if i = firstSpin a ∧ j = nextSpin a then 1 else 0) -
      (if i = nextSpin a ∧ j = firstSpin a then 1 else 0)) := by
  cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [firstSpin,nextSpin,chirality,chiral,chargeConj,gammaFive,Matrix.mul_apply,
      Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,
      Matrix.vecTail,Function.comp_apply,Matrix.one_apply] <;>
    simp (config := { decide := true }) only [if_pos,if_neg] <;> norm_num

theorem chiral_sum (a : Bool) (M : Fin 4 → Fin 4 → ℂ) :
    ∑ i, ∑ k, chiral a i k * M i k =
      chirality a * (M (firstSpin a) (nextSpin a) - M (nextSpin a) (firstSpin a)) := by
  simp_rw [chiral_entry,mul_assoc,sub_mul,← Finset.mul_sum,Finset.sum_sub_distrib]
  simp [ite_and]

end
end TargetReconstruction.ShortTest
